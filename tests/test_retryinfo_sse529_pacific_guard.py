# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit & CRN-500 ablation tests for `drift_watch.retryinfo_sse529_pacific_guard`."""

from __future__ import annotations

import ast
from pathlib import Path
import unittest

from drift_watch.retryinfo_sse529_pacific_guard import (
    PDT_UTC_OFFSET_SEC,
    PST_UTC_OFFSET_SEC,
    clamp_monotone_reset_at_ms,
    classify_gemini_429_rpc_error,
    enforce_single_loop_retry_budget,
    evaluate_multidialect_retry_precedence,
    evaluate_openrouter_key_preflight_free_guard,
    evaluate_sse_stream_billing_latch,
    is_us_pacific_dst_utc,
    next_pacific_midnight_epoch_sec,
    retryinfo_sse529_pacific_gate6_bps,
    run_crn500_retryinfo_sse529_pacific_ablation,
    us_pacific_dst_bounds_utc,
)


class TestRetryInfoSse529PacificGuard(unittest.TestCase):
    def test_01_us_pacific_dst_bounds_and_midnight_transitions(self) -> None:
        start_2026, end_2026 = us_pacific_dst_bounds_utc(2026)
        self.assertEqual(start_2026, 1772964000)  # 2026-03-08T10:00:00Z
        self.assertEqual(end_2026, 1793523600)    # 2026-11-01T09:00:00Z
        self.assertFalse(is_us_pacific_dst_utc(start_2026 - 1))
        self.assertTrue(is_us_pacific_dst_utc(start_2026))
        self.assertTrue(is_us_pacific_dst_utc(end_2026 - 1))
        self.assertFalse(is_us_pacific_dst_utc(end_2026))

        # 2026-12-05T01:00:00Z (1796432400) = 2026-12-04 17:00:00 PST -> next midnight 2026-12-05T08:00:00Z (1796457600)
        self.assertEqual(next_pacific_midnight_epoch_sec(1796432400), 1796457600)
        # Summer PDT: 2026-07-15T01:00:00Z (1784077200) = 2026-07-14 18:00:00 PDT -> next midnight 2026-07-15T07:00:00Z (1784098800)
        self.assertEqual(next_pacific_midnight_epoch_sec(1784077200), 1784098800)
        self.assertEqual(PST_UTC_OFFSET_SEC, -28800)
        self.assertEqual(PDT_UTC_OFFSET_SEC, -25200)

    def test_02_gemini_retryinfo_perday_paradox_vs_rpm(self) -> None:
        now_sec = 1796432400  # 2026-12-05T01:00:00Z
        per_day_err = {
            "error": {
                "code": 429,
                "details": [
                    {"@type": "type.googleapis.com/google.rpc.RetryInfo", "retryDelay": "44s"},
                    {
                        "@type": "type.googleapis.com/google.rpc.QuotaFailure",
                        "violations": [{"quotaId": "GenerateRequestsPerDayPerProjectPerModel-FreeTier"}],
                    },
                ],
            }
        }
        dec_day = classify_gemini_429_rpc_error(per_day_err, now_sec)
        self.assertTrue(dec_day.is_daily_quota_exhausted)
        self.assertEqual(dec_day.action, "FREEZE_UNTIL_PACIFIC_MIDNIGHT")
        self.assertEqual(dec_day.unlock_epoch_sec, 1796457600)
        self.assertEqual(dec_day.wait_ms, 25_200_000)

        rpm_err = {
            "error": {
                "code": 429,
                "details": [
                    {"@type": "type.googleapis.com/google.rpc.RetryInfo", "retryDelay": "12.5s"},
                    {
                        "@type": "type.googleapis.com/google.rpc.QuotaFailure",
                        "violations": [{"quotaId": "GenerateRequestsPerMinutePerProjectPerModel-FreeTier"}],
                    },
                ],
            }
        }
        dec_rpm = classify_gemini_429_rpc_error(rpm_err, now_sec)
        self.assertFalse(dec_rpm.is_daily_quota_exhausted)
        self.assertEqual(dec_rpm.wait_ms, 12_500)
        self.assertEqual(dec_rpm.action, "BACKOFF_TRANSIENT_RPM_OR_TPM")

    def test_03_anthropic_sse_529_message_start_billing_latch(self) -> None:
        midstream_529 = [
            {
                "event": "message_start",
                "data": {"message": {"usage": {"input_tokens": 4000, "cache_creation_input_tokens": 1000}}},
            },
            {"event": "content_block_delta", "data": {"text": "partial"}},
            {"event": "error", "data": {"error": {"type": "overloaded_error"}}},
        ]
        d_billed = evaluate_sse_stream_billing_latch(midstream_529, configured_max_retries=2)
        self.assertTrue(d_billed.message_start_committed)
        self.assertEqual(d_billed.billed_input_tokens, 5000)
        self.assertFalse(d_billed.allow_same_tier_retry)
        self.assertEqual(d_billed.prevented_duplicate_input_tokens, 10_000)
        self.assertEqual(d_billed.action, "BLOCK_PAID_RETRY_AFTER_MESSAGE_START")

        pre_start_err = [{"event": "error", "data": {"error": {"type": "overloaded_error"}}}]
        d_pre = evaluate_sse_stream_billing_latch(pre_start_err, configured_max_retries=2)
        self.assertFalse(d_pre.message_start_committed)
        self.assertTrue(d_pre.allow_same_tier_retry)

    def test_04_monotone_reset_clamp_and_single_loop_budget(self) -> None:
        r0 = clamp_monotone_reset_at_ms(0, 1_000, 60_000)
        self.assertEqual(r0, 61_000)
        r1 = clamp_monotone_reset_at_ms(r0, 1_200, 60_000)
        r2 = clamp_monotone_reset_at_ms(r1, 25_000, 60_000)
        self.assertEqual(r1, 61_000)
        self.assertEqual(r2, 61_000)

        sdk_r, rtr_r, saved = enforce_single_loop_retry_budget(2, 3)
        self.assertEqual((sdk_r, rtr_r, saved), (0, 3, 8))

    def test_05_multidialect_headers_423_434_imf_fixdate_and_openrouter_key(self) -> None:
        now_sec = 1796457500  # 100s before Sat, 05 Dec 2026 08:00:00 GMT (1796457600)
        d_no = evaluate_multidialect_retry_precedence(
            429, {"x-should-retry": "false", "retry-after": "10"}, now_sec
        )
        self.assertFalse(d_no.should_retry)
        self.assertEqual(d_no.action, "NO_RETRY_EXPLICIT_HEADER")

        d_423 = evaluate_multidialect_retry_precedence(423, {}, now_sec)
        self.assertFalse(d_423.should_retry)
        self.assertEqual(d_423.action, "FREEZE_CARD_VERIFICATION_GATE")

        d_434 = evaluate_multidialect_retry_precedence(434, {}, now_sec)
        self.assertTrue(d_434.should_retry)
        self.assertEqual(d_434.strip_fields, ("max_age", "max_age_hours"))

        d_ms = evaluate_multidialect_retry_precedence(
            429, {"retry-after-ms": "350", "retry-after": "2"}, now_sec
        )
        self.assertEqual(d_ms.wait_ms, 350)
        self.assertEqual(d_ms.precedence_source, "retry-after-ms")

        d_http_date = evaluate_multidialect_retry_precedence(
            429, {"Retry-After": "Sat, 05 Dec 2026 08:00:00 GMT"}, now_sec
        )
        self.assertTrue(d_http_date.should_retry)
        self.assertEqual(d_http_date.wait_ms, 100_000)

        d_anth = evaluate_multidialect_retry_precedence(
            429, {"anthropic-ratelimit-requests-reset": "2026-12-05T08:00:15Z"}, now_sec
        )
        self.assertEqual(d_anth.wait_ms, 115_000)

        or_ok = evaluate_openrouter_key_preflight_free_guard(
            {"is_free_tier": False, "limit_remaining": 10.0},
            "google/gemma-4-31b-it:free",
            allow_fallbacks=False,
            has_models_array=False,
            all_time_credits_micro_usd=10_000_000,
        )
        self.assertTrue(or_ok.allowed)
        self.assertEqual(or_ok.effective_rpd_cap, 1_000)
        self.assertEqual(or_ok.lock80_rpd_cap, 800)

        or_bad = evaluate_openrouter_key_preflight_free_guard(
            {"is_free_tier": False, "limit_remaining": 10.0},
            "google/gemma-4-31b-it:free",
            allow_fallbacks=False,
            has_models_array=True,
        )
        self.assertFalse(or_bad.allowed)

    def test_06_gate6_pure_ast_supermodularity_crn500_and_kural3(self) -> None:
        self.assertEqual(
            retryinfo_sse529_pacific_gate6_bps(True, True, True, True, True, True),
            10_000,
        )
        synergy = (
            retryinfo_sse529_pacific_gate6_bps(True, True, True, True, True, True)
            + retryinfo_sse529_pacific_gate6_bps(True, True, True, True, False, False)
            - retryinfo_sse529_pacific_gate6_bps(True, True, True, True, True, False)
            - retryinfo_sse529_pacific_gate6_bps(True, True, True, True, False, True)
        )
        self.assertEqual(synergy, 800)
        self.assertEqual(retryinfo_sse529_pacific_gate6_bps.__code__.co_names, ("TypeError",))

        sim = run_crn500_retryinfo_sse529_pacific_ablation(num_seeds=500, steps_per_seed=48)
        self.assertEqual(sim["guarded_perday_429_spins"], 500)
        self.assertGreater(sim["naive_perday_429_spins"], 8_000)
        self.assertEqual(sim["guarded_duplicate_sse_tokens"], 0)
        self.assertGreater(sim["naive_duplicate_sse_tokens"], 3_000_000)
        self.assertEqual(sim["guarded_false_key_blocks"], 0)
        self.assertGreater(sim["naive_false_key_blocks"], 6_000)

        repo_root = Path(__file__).resolve().parents[1]
        for rel in (
            "src/drift_watch/retryinfo_sse529_pacific_guard.py",
            "formal/DriftWatchRetryInfoSse529PacificSoundness.lean",
            "tests/test_retryinfo_sse529_pacific_guard.py",
        ):
            txt = (repo_root / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt)
            ast_check = True if rel.endswith(".lean") else bool(ast.parse(txt))
            self.assertTrue(ast_check)


if __name__ == "__main__":
    unittest.main()
