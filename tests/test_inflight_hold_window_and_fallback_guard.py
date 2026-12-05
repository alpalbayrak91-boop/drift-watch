#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for inflight_hold_window_and_fallback_guard and CI formal completeness."""

from __future__ import annotations

import os
import unittest

try:
    from drift_watch.inflight_hold_window_and_fallback_guard import (
        AnchorPinnedWindowLimiter,
        DisjointInflightHoldLedger,
        attribute_fallback_sampling_usage,
        audit_single_minute_daily_cliff,
        certify_comp_crc_stages,
        classify_provider_quota_event,
        compute_adp_ht_quantile_reserve_micro_usd,
        prepare_attempt_scoped_reasoning_input,
        resolve_positional_continuation,
        run_crn500_inflight_fallback_benchmark,
        stamp_positional_continuation,
    )
except ImportError:
    from konu5.inflight_hold_window_and_fallback_guard import (
        AnchorPinnedWindowLimiter,
        DisjointInflightHoldLedger,
        attribute_fallback_sampling_usage,
        audit_single_minute_daily_cliff,
        certify_comp_crc_stages,
        classify_provider_quota_event,
        compute_adp_ht_quantile_reserve_micro_usd,
        prepare_attempt_scoped_reasoning_input,
        resolve_positional_continuation,
        run_crn500_inflight_fallback_benchmark,
        stamp_positional_continuation,
    )


class TestInflightHoldWindowAndFallbackGuard(unittest.TestCase):
    def test_01_crashed_worker_holds_expire_despite_continuous_traffic(self) -> None:
        ledger = DisjointInflightHoldLedger(max_budget_micro_usd=1_000_000)
        for i in range(3):
            self.assertTrue(ledger.admit_and_reserve(f"dead_{i}", 720, now_ms=0, lease_ttl_ms=60_000))
        self.assertEqual(ledger.effective_committed_micro_usd(2_000), 2_160)

        for step in range(1, 7):
            t_ms = step * 20_000
            rid = f"healthy_{step}"
            self.assertTrue(ledger.admit_and_reserve(rid, 720, now_ms=t_ms, lease_ttl_ms=60_000))
            ledger.settle(rid, actual_spend_micro_usd=120, now_ms=t_ms + 500)

        self.assertEqual(ledger.settled_spend_micro_usd, 720)
        self.assertEqual(ledger.effective_committed_micro_usd(125_000), 720)

    def test_02_late_settlement_after_expiry_is_idempotent_with_before_expiry(self) -> None:
        led_early = DisjointInflightHoldLedger(max_budget_micro_usd=100_000)
        led_late = DisjointInflightHoldLedger(max_budget_micro_usd=100_000)
        for led in (led_early, led_late):
            led.admit_and_reserve("slow_req", 5_000, now_ms=0, lease_ttl_ms=30_000)
            led.admit_and_reserve("peer_req", 4_000, now_ms=10_000, lease_ttl_ms=60_000)

        res_early = led_early.settle("slow_req", actual_spend_micro_usd=1_800, now_ms=25_000)
        res_late = led_late.settle("slow_req", actual_spend_micro_usd=1_800, now_ms=35_000)
        self.assertFalse(res_early["was_late_after_expiry"])
        self.assertTrue(res_late["was_late_after_expiry"])
        self.assertEqual(
            led_early.effective_committed_micro_usd(35_000),
            led_late.effective_committed_micro_usd(35_000),
        )
        self.assertEqual(led_late.effective_committed_micro_usd(35_000), 5_800)

    def test_03_adp_ht_quantile_reserve_monotone_projection(self) -> None:
        reserve = compute_adp_ht_quantile_reserve_micro_usd(
            input_tokens=1_000,
            grid_edges_tokens=[256, 512, 1024, 2048],
            exceedance_ucb_bps=[4200, 1800, 450, 100],
            tail_tolerance_bps=500,
            in_rate_micro_per_1k=1_000,
            out_rate_micro_per_1k=4_000,
        )
        self.assertEqual(reserve, 5_096)

    def test_04_openrouter_402_inflight_vs_zero_balance_separation(self) -> None:
        transient = classify_provider_quota_event(
            "openrouter", 402, "openrouter_in_flight_budget", balance_micro_usd=2_500_000, retry_after_s=4
        )
        self.assertFalse(transient["wildcard_account_quarantine"])
        self.assertEqual(transient["action"], "KEY_SCOPED_TRANSIENT_BACKOFF")
        self.assertEqual(transient["cooldown_s"], 4)

        exhausted = classify_provider_quota_event(
            "openrouter", 402, "openrouter_credits", balance_micro_usd=0, retry_after_s=0
        )
        self.assertTrue(exhausted["wildcard_account_quarantine"])

    def test_05_together_hyperbolic_voyage_cloudflare_nebius_traps(self) -> None:
        tog = classify_provider_quota_event("together_ai", 403, purchased_spend_micro_usd=0)
        self.assertTrue(tog["wildcard_account_quarantine"])
        hyp = classify_provider_quota_event("hyperbolic", 403, "inference_requires_pro", purchased_spend_micro_usd=1_000_000)
        self.assertTrue(hyp["wildcard_account_quarantine"])
        voy = classify_provider_quota_event("voyage_ai", 200, is_batch_api=True, model_id="voyage-4-large")
        self.assertEqual(voy["action"], "BLOCK_CARD_LEAK_ROUTE_SYNC_V4")
        cf_3036 = classify_provider_quota_event("cloudflare_workers_ai", 429, "3036")
        self.assertTrue(cf_3036["wildcard_account_quarantine"])
        cf_5035 = classify_provider_quota_event("cloudflare_workers_ai", 403, "5035")
        self.assertFalse(cf_5035["wildcard_account_quarantine"])
        neb = classify_provider_quota_event("nebius_token_factory", 200, is_private_payload=True)
        self.assertEqual(neb["action"], "BLOCK_NON_ZDR_SPECULATIVE_DECODING_TRAIN")

    def test_06_anchor_pinned_window_limiter_matches_litellm_52965_repro(self) -> None:
        lim = AnchorPinnedWindowLimiter(limit_requests=1, window_size_ms=5_000)
        r0 = lim.check_or_refuse(0)
        r2 = lim.check_or_refuse(2_000)
        r4 = lim.check_or_refuse(4_000)
        r55 = lim.check_or_refuse(5_500)
        self.assertTrue(r0["allowed"])
        self.assertFalse(r2["allowed"])
        self.assertFalse(r4["allowed"])
        self.assertEqual(r2["reset_at_ms"], 5_000)
        self.assertEqual(r4["reset_at_ms"], 5_000)
        self.assertEqual(r2["retry_after_s"], 3)
        self.assertEqual(r4["retry_after_s"], 1)
        self.assertTrue(r55["allowed"])

    def test_07_sambanova_single_minute_cliff_and_groq_413(self) -> None:
        sn = audit_single_minute_daily_cliff(rpm_cap=20, rpd_cap=20, tpm_cap=200_000, req_tokens=4_000)
        self.assertTrue(sn["single_minute_exhausts_day"])
        self.assertEqual(sn["recommended_paced_rpm"], 2)
        gr = audit_single_minute_daily_cliff(rpm_cap=30, rpd_cap=1_000, tpm_cap=8_000, req_tokens=9_200)
        self.assertTrue(gr["exceeds_single_call_tpm_413"])
        self.assertFalse(gr["admissible"])

    def test_08_fallback_sampling_usage_attribution_pydantic_16012(self) -> None:
        partial = attribute_fallback_sampling_usage(
            accepted_usage=(30, 15),
            failed_attempts_usage=[(100, 40), (100, 40), (100, 40)],
            max_total_tokens=400,
        )
        self.assertEqual(partial["input_tokens"], 330)
        self.assertEqual(partial["output_tokens"], 135)
        self.assertEqual(partial["total_tokens"], 465)
        self.assertTrue(partial["exceeded_usage_limit"])

        all_failed = attribute_fallback_sampling_usage(
            accepted_usage=None,
            failed_attempts_usage=[(120, 30), (90, 20)],
            max_total_tokens=200,
        )
        self.assertTrue(all_failed["all_models_failed"])
        self.assertEqual(all_failed["total_tokens"], 260)
        self.assertTrue(all_failed["exceeded_usage_limit"])

    def test_09_positional_continuation_nested_and_duplicate_id_pydantic_12883(self) -> None:
        tree = [[("gemini-4-neon", "key_slot_a"), ("gemini-4-neon", "key_slot_b")], ("claude-sonnet", "key_slot_c")]
        pin_b = stamp_positional_continuation(0, stamp_positional_continuation(1))
        self.assertEqual(pin_b, (0, 1))
        self.assertEqual(resolve_positional_continuation(tree, pin_b), ("gemini-4-neon", "key_slot_b"))

    def test_10_attempt_scoped_cow_preserves_fallback_reasoning_litellm_56523(self) -> None:
        caller_history = [
            {"role": "user", "content": "hi"},
            {
                "id": "rs_mb_1",
                "type": "reasoning",
                "status": "completed",
                "origin_model_id": "dep-mb-fallback",
                "encrypted_content": "rsn_secret_mb",
                "summary": ["thinking"],
            },
        ]
        primary_payload = prepare_attempt_scoped_reasoning_input(caller_history, ["dep-m-primary"])
        self.assertNotIn("encrypted_content", primary_payload[1])
        self.assertIn("encrypted_content", caller_history[1])
        fallback_payload = prepare_attempt_scoped_reasoning_input(caller_history, ["dep-mb-fallback"])
        self.assertEqual(fallback_payload[1]["encrypted_content"], "rsn_secret_mb")

    def test_11_comp_crc_stage_certification_arxiv_2611_11114(self) -> None:
        ok = certify_comp_crc_stages([(1, 99), (2, 199), (0, 99)], [200, 200, 100], 500)
        self.assertTrue(ok["certified"])
        bad = certify_comp_crc_stages([(5, 99), (1, 199), (0, 99)], [200, 200, 100], 500)
        self.assertFalse(bad["certified"])
        self.assertEqual(bad["failed_stages"], [0])

    def test_12_crn500_benchmark_hygiene(self) -> None:
        res = run_crn500_inflight_fallback_benchmark(500)
        self.assertEqual(res["guarded_false_402_account_kills"], 0)
        self.assertEqual(res["guarded_uncounted_fallback_tokens"], 0)
        self.assertEqual(res["guarded_wiped_reasoning_turns"], 0)
        self.assertLess(res["guarded_phantom_lockouts"], res["legacy_phantom_lockouts"])
        self.assertGreater(res["wait_reduction_pct"], 50.0)

    def test_13_ci_workflow_verifies_every_formal_lean_file(self) -> None:
        repo_root = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
        ci_path = os.path.join(repo_root, ".github", "workflows", "ci.yml")
        formal_dir = os.path.join(repo_root, "formal")
        if not (os.path.exists(ci_path) and os.path.isdir(formal_dir)):
            self.skipTest("not running inside drift-watch repo tree")
        ci_text = open(ci_path, "r", encoding="utf-8").read()
        missing = []
        for dp, _, fns in os.walk(formal_dir):
            for fn in sorted(fns):
                if fn.endswith(".lean"):
                    rel = os.path.relpath(os.path.join(dp, fn), repo_root).replace("\\", "/")
                    if rel not in ci_text:
                        missing.append(rel)
        self.assertEqual(missing, [], f"Unverified Lean files omitted from ci.yml: {missing}")


if __name__ == "__main__":
    unittest.main()
