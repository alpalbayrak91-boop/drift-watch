# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit, CX-A..CX-F Red-Team Regression & CRN-500 Tests for HazardWhittleQuotaRouter.

Strict KURAL-3 compliance: zero ASCII-36 characters anywhere; all monetary figures in USD.
"""

from __future__ import annotations

from pathlib import Path
import unittest

from drift_watch.hazard_whittle_dialect_router import (
    DAY_WINDOW_MS,
    DEFAULT_GROQ_OPENROUTER_WORKER_BUCKETS,
    HazardWhittleQuotaRouter,
    MINUTE_WINDOW_MS,
    compute_groq_billable_tokens,
    inspect_openrouter_sse_chunk,
    openrouter_effective_free_rpd,
    openrouter_ephemeral_key_writes,
    parse_groq_go_duration_ms,
    parse_groq_ratelimit_headers,
    resolve_tri_scale_reset_sec,
    run_live_pg17_24h_7d_replay_crn,
)
from drift_watch.scholarly_hub_tariff_304_guard import resolve_reset_delta_sec


class HazardWhittleDialectRouterTest(unittest.TestCase):
    def test_zero_chr36_in_new_sources(self) -> None:
        repo_root = Path(__file__).resolve().parents[1]
        targets = (
            repo_root / "src" / "drift_watch" / "hazard_whittle_dialect_router.py",
            repo_root / "formal" / "DriftWatchHazardWhittleDialectSoundness.lean",
            Path(__file__).resolve(),
        )
        for path in targets:
            if path.is_file():
                text = path.read_text(encoding="utf-8")
                self.assertEqual(text.count(chr(36)), 0, f"Found forbidden chr(36) in {path}")

    def test_tri_scale_reset_cures_openrouter_epoch_ms_stall(self) -> None:
        now_s = 1_796_334_700
        future_ms = now_s * 1000 + 12_400
        self.assertEqual(resolve_tri_scale_reset_sec(future_ms, now_s, 600), 13)
        self.assertEqual(resolve_reset_delta_sec(future_ms, now_s, 600), 13)

        expired_ms = (now_s - 5) * 1000
        self.assertEqual(resolve_tri_scale_reset_sec(expired_ms, now_s, 600), 0)
        self.assertEqual(resolve_reset_delta_sec(expired_ms, now_s, 600), 0)

        self.assertEqual(resolve_tri_scale_reset_sec(now_s + 42, now_s, 600), 42)
        self.assertEqual(resolve_tri_scale_reset_sec(17, now_s, 600), 17)

    def test_groq_go_duration_and_dual_axis_headers(self) -> None:
        self.assertEqual(parse_groq_go_duration_ms("2m59.56s"), 179_560)
        self.assertEqual(parse_groq_go_duration_ms("7.66s"), 7_660)
        self.assertEqual(parse_groq_go_duration_ms("120ms"), 120)
        self.assertEqual(parse_groq_go_duration_ms("1h2m3.5s"), 3_723_500)
        self.assertIsNone(parse_groq_go_duration_ms(""))
        self.assertIsNone(parse_groq_go_duration_ms("invalid"))

        snap_200 = parse_groq_ratelimit_headers(
            200,
            {
                "retry-after": "45",
                "x-ratelimit-limit-requests": "1000",
                "x-ratelimit-remaining-requests": "946",
                "x-ratelimit-reset-requests": "2m59.56s",
                "x-ratelimit-limit-tokens": "8000",
                "x-ratelimit-remaining-tokens": "3200",
                "x-ratelimit-reset-tokens": "7.66s",
            },
        )
        self.assertEqual(snap_200.retry_after_sec, 0)
        self.assertEqual(snap_200.rpd_limit, 1_000)
        self.assertEqual(snap_200.rpd_remaining, 946)
        self.assertEqual(snap_200.rpd_reset_ms, 179_560)
        self.assertEqual(snap_200.tpm_limit, 8_000)
        self.assertEqual(snap_200.tpm_remaining, 3_200)
        self.assertEqual(snap_200.tpm_reset_ms, 7_660)

        snap_429 = parse_groq_ratelimit_headers(429, {"retry-after": "11"})
        self.assertEqual(snap_429.retry_after_sec, 11)

    def test_groq_cached_tokens_exemption(self) -> None:
        self.assertEqual(compute_groq_billable_tokens(5_000, 4_200, 600), 1_400)
        self.assertEqual(compute_groq_billable_tokens(2_000, 2_500, 500), 500)

    def test_openrouter_9_credit_fee_absorption_and_free_flag_decoupling(self) -> None:
        self.assertEqual(openrouter_effective_free_rpd(5_000_000, is_free_tier_flag=False), 50)
        self.assertEqual(openrouter_effective_free_rpd(8_999_999, is_free_tier_flag=False), 50)
        self.assertEqual(openrouter_effective_free_rpd(9_000_000, is_free_tier_flag=False), 1_000)
        self.assertEqual(openrouter_effective_free_rpd(10_000_000, is_free_tier_flag=True), 1_000)

    def test_openrouter_ephemeral_key_writes_and_midstream_sse_429(self) -> None:
        self.assertEqual(openrouter_ephemeral_key_writes(True, 8_000, failed_404_writes=0), 8_000)
        self.assertEqual(openrouter_ephemeral_key_writes(False, 8_000, failed_404_writes=12), 16_012)

        sse_err = (
            'data: {"id":"cmpl-abc123","object":"chat.completion.chunk","model":"google/gemma-4-31b-it:free",'
            '"provider":"google","error":{"code":429,"message":"Rate limit exceeded"},'
            '"choices":[{"index":0,"delta":{"content":""},"finish_reason":"error"}]}'
        )
        res = inspect_openrouter_sse_chunk(200, sse_err)
        self.assertFalse(res["clean_success"])
        self.assertTrue(res["midstream_rate_limited"])
        self.assertEqual(res["error_code"], 429)

        sse_ok = 'data: {"id":"cmpl-1","choices":[{"index":0,"delta":{"content":"ok"},"finish_reason":null}]}'
        res_ok = inspect_openrouter_sse_chunk(200, sse_ok)
        self.assertTrue(res_ok["clean_success"])
        self.assertFalse(res_ok["midstream_rate_limited"])

    def test_coupled_router_vetoes_sambanova_and_prevents_groq_8k_overflow(self) -> None:
        router = HazardWhittleQuotaRouter(DEFAULT_GROQ_OPENROUTER_WORKER_BUCKETS)
        ok_samba, bps_samba, st_samba = router.score_provider_bps("sambanova", 1_000)
        self.assertFalse(ok_samba)
        self.assertEqual(bps_samba, -100_000)
        self.assertEqual(st_samba, "BETA_POSTERIOR_QUARANTINE")

        l1 = router.reserve("groq", estimated_tokens=6_000)
        self.assertIsNotNone(l1)
        l2 = router.reserve("groq", estimated_tokens=1_000)
        self.assertIsNone(l2)

        l3 = router.reserve("groq", estimated_tokens=6_100, cached_tokens=5_800)
        self.assertIsNotNone(l3)

    def test_cxa_advance_ms_rolls_minute_and_day_windows(self) -> None:
        router = HazardWhittleQuotaRouter(DEFAULT_GROQ_OPENROUTER_WORKER_BUCKETS)
        lease = router.reserve("groq", estimated_tokens=6_000)
        assert lease is not None
        router.settle(lease.lease_id, actual_tokens=6_000, http_status=200)
        b = router.get_bucket("groq")
        assert b is not None
        self.assertEqual(b.rpm_used, 1)
        self.assertEqual(b.tpm_used, 6_000)
        self.assertEqual(b.rpd_used, 1)
        self.assertEqual(b.tpd_used, 6_000)

        router.advance_ms(MINUTE_WINDOW_MS)
        self.assertEqual(b.rpm_used, 0)
        self.assertEqual(b.tpm_used, 0)
        self.assertEqual(b.rpd_used, 1)
        self.assertEqual(b.tpd_used, 6_000)

        router.advance_ms(DAY_WINDOW_MS)
        self.assertEqual(b.rpd_used, 0)
        self.assertEqual(b.tpd_used, 0)

    def test_cxb_cached_tokens_propagated_in_chain_and_settle(self) -> None:
        router = HazardWhittleQuotaRouter(DEFAULT_GROQ_OPENROUTER_WORKER_BUCKETS)
        ranked, _ = router.select_provider_chain(
            {"kodlama": {"zincir": ["groq"]}},
            "kodlama",
            estimated_tokens=7_500,
            cached_tokens=6_500,
        )
        self.assertTrue(ranked[0]["eligible"])
        lease = router.reserve("groq", estimated_tokens=7_500, cached_tokens=6_500)
        assert lease is not None
        router.settle(lease.lease_id, actual_tokens=7_400, http_status=200)
        b = router.get_bucket("groq")
        assert b is not None
        self.assertEqual(b.tpm_used, 900)
        self.assertEqual(b.tpd_used, 900)

    def test_cxc_go_duration_submillisecond_and_fractional_units(self) -> None:
        self.assertEqual(parse_groq_go_duration_ms("850us"), 1)
        self.assertEqual(parse_groq_go_duration_ms("850µs"), 1)
        self.assertEqual(parse_groq_go_duration_ms("850μs"), 1)
        self.assertEqual(parse_groq_go_duration_ms("500ns"), 1)
        self.assertEqual(parse_groq_go_duration_ms("0.9ms"), 1)
        self.assertEqual(parse_groq_go_duration_ms("1.5m"), 90_000)
        self.assertEqual(parse_groq_go_duration_ms("0ms"), 0)

    def test_cxd_groq_header_reconciliation_prevents_2x_double_count(self) -> None:
        router = HazardWhittleQuotaRouter(DEFAULT_GROQ_OPENROUTER_WORKER_BUCKETS)
        lease = router.reserve("groq", estimated_tokens=1_500)
        assert lease is not None
        router.settle(
            lease.lease_id,
            actual_tokens=1_500,
            http_status=200,
            response_headers={
                "x-ratelimit-limit-requests": "1000",
                "x-ratelimit-remaining-requests": "999",
                "x-ratelimit-limit-tokens": "8000",
                "x-ratelimit-remaining-tokens": "6500",
            },
        )
        b = router.get_bucket("groq")
        assert b is not None
        self.assertEqual(b.rpd_used, 1)
        self.assertEqual(b.tpm_used, 1_500)

    def test_cxe_multiline_sse_429_and_5xx_stream_errors(self) -> None:
        multiline_429 = "\n".join(
            (
                ": OPENROUTER PROCESSING",
                'data: {"id":"1","choices":[{"delta":{"content":"hi"}}]}',
                "",
                'data: {"error":{"code":429,"message":"Provider rate-limited"},"choices":[{"finish_reason":"error"}]}',
                "data: [DONE]",
            )
        )
        res_429 = inspect_openrouter_sse_chunk(200, multiline_429)
        self.assertFalse(res_429["clean_success"])
        self.assertTrue(res_429["midstream_rate_limited"])
        self.assertEqual(res_429["error_code"], 429)

        multiline_502 = "\n".join(
            (
                'data: {"id":"1","choices":[{"delta":{"content":"part"}}]}',
                'data: {"error":{"code":502,"message":"Upstream reset"},"choices":[{"finish_reason":"error"}]}',
            )
        )
        router = HazardWhittleQuotaRouter(DEFAULT_GROQ_OPENROUTER_WORKER_BUCKETS)
        lease = router.reserve("openrouter", estimated_tokens=1_000)
        assert lease is not None
        out = router.settle(lease.lease_id, actual_tokens=200, http_status=200, sse_chunk=multiline_502)
        self.assertEqual(out["effective_status"], 502)

    def test_cxf_invalid_token_estimates_fail_closed(self) -> None:
        router = HazardWhittleQuotaRouter(DEFAULT_GROQ_OPENROUTER_WORKER_BUCKETS)
        with self.assertRaises(ValueError):
            router.score_provider_bps("groq", 0)
        with self.assertRaises(ValueError):
            router.reserve("groq", estimated_tokens=-500)
        with self.assertRaises(ValueError):
            router.reserve("groq", estimated_tokens=500, cached_tokens=-1)
        with self.assertRaises(TypeError):
            router.score_provider_bps("groq", True)  # type: ignore[arg-type]

    def test_crn500_live_pg17_replay_strict_dominance(self) -> None:
        summary = run_live_pg17_24h_7d_replay_crn(num_seeds=500)
        self.assertGreater(summary["legacy_429s"], 1_000)
        self.assertEqual(summary["guarded_429s"], 0)
        self.assertGreater(summary["legacy_sambanova_500s"], 0)
        self.assertEqual(summary["guarded_sambanova_500s"], 0)
        self.assertGreater(summary["legacy_openrouter_false_stall_sec"], 250_000)
        self.assertEqual(summary["guarded_openrouter_false_stall_sec"], 0)


if __name__ == "__main__":
    unittest.main()
