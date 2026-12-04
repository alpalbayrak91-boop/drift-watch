# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit & CRN-500 Tests for Multi-Dialect RateLimit Normalizer & HazardWhittleQuotaRouter.

Strict KURAL-3 compliance: zero ASCII-36 characters anywhere; all monetary figures in USD.
"""

from __future__ import annotations

from pathlib import Path
import unittest

from drift_watch.hazard_whittle_dialect_router import (
    DEFAULT_GROQ_OPENROUTER_WORKER_BUCKETS,
    HazardWhittleQuotaRouter,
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
            text = path.read_text(encoding="utf-8")
            self.assertEqual(text.count(chr(36)), 0, f"Found forbidden chr(36) in {path}")

    def test_tri_scale_reset_cures_openrouter_epoch_ms_stall(self) -> None:
        now_s = 1_796_334_700
        # Future OpenRouter X-RateLimit-Reset 12.4s ahead in Unix epoch milliseconds
        future_ms = now_s * 1000 + 12_400
        self.assertEqual(resolve_tri_scale_reset_sec(future_ms, now_s, 600), 13)
        self.assertEqual(resolve_reset_delta_sec(future_ms, now_s, 600), 13)

        # Already-expired OpenRouter X-RateLimit-Reset 5s in the past in Unix epoch ms
        expired_ms = (now_s - 5) * 1000
        self.assertEqual(resolve_tri_scale_reset_sec(expired_ms, now_s, 600), 0)
        self.assertEqual(resolve_reset_delta_sec(expired_ms, now_s, 600), 0)

        # Epoch seconds (GitHub / Zenodo) and relative seconds (HF / OpenAlex) preserved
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
        # Per Groq spec, retry-after is honored strictly on 429/503, never on 200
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
        # 5.00 USD purchased reports is_free_tier=False yet STILL gets 50 RPD (< 9.00 USD)
        self.assertEqual(openrouter_effective_free_rpd(5_000_000, is_free_tier_flag=False), 50)
        self.assertEqual(openrouter_effective_free_rpd(8_999_999, is_free_tier_flag=False), 50)
        # 9.00 USD (fee-absorbed 10-credit purchase) unlocks 1,000 RPD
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

        # Reserve 6,000 tokens on groq (Lock-80 of 8,000 TPM = 6,400); second 1,000-token call must spill to groq_oss120b/openrouter
        l1 = router.reserve("groq", estimated_tokens=6_000)
        self.assertIsNotNone(l1)
        l2 = router.reserve("groq", estimated_tokens=1_000)
        self.assertIsNone(l2)

        # Prompt-cached tokens exempt: 6,000 prompt with 5,800 cached + 100 completion = 300 billable <= 400 remaining Lock-80
        l3 = router.reserve("groq", estimated_tokens=6_100, cached_tokens=5_800)
        self.assertIsNotNone(l3)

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
