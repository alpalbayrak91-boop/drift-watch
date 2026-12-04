# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for OpenRouter silent substitution, shared `:free` pool, and 24h >30% overflow guard."""

from __future__ import annotations

from pathlib import Path
import unittest

from drift_watch.openrouter_substitution_overflow_guard import (
    OPENROUTER_FEE_ABSORBED_MICRO_USD,
    admit_openrouter_shared_free_pool,
    compute_substitution_adjusted_quality_bps,
    evaluate_24h_overflow_demotion,
    evaluate_substitution_pin_policy,
    openrouter_shared_free_rpd_cap,
    run_crn500_pg17_dec04_substitution_overflow_ablation,
)


class OpenRouterSubstitutionOverflowGuardTest(unittest.TestCase):
    def test_live_pg17_groq_24h_overflow_demotion_triggers_above_30pct(self) -> None:
        # Live 2026-12-04T16:21Z PG17 quota_ledger: 25 complete, 14 quota -> 35.8974% > 30.00%
        live_dec = evaluate_24h_overflow_demotion(25, 14)
        self.assertTrue(live_dec.demote_overflow)
        self.assertEqual(live_dec.error_rate_bps, 3_589)
        self.assertEqual(live_dec.reason_code, "OVERFLOW_30PCT_DEMOTE")

        # Exact 30.00% boundary (21 complete, 9 quota = 30.00%) must NOT trigger strict >30%
        boundary_dec = evaluate_24h_overflow_demotion(21, 9)
        self.assertFalse(boundary_dec.demote_overflow)
        self.assertEqual(boundary_dec.error_rate_bps, 3_000)

        # Below min_samples (2 complete, 3 quota = 5 < 10) holds demotion
        small_dec = evaluate_24h_overflow_demotion(2, 3)
        self.assertFalse(small_dec.demote_overflow)
        self.assertEqual(small_dec.reason_code, "INSUFFICIENT_24H_SAMPLES")

    def test_live_pg17_openrouter_975pct_silent_substitution_discount_and_pin(self) -> None:
        # Live 2026-12-04T16:21Z PG17 quota_ledger: 1 exact gemma-4-31b-it:free (9,250 bps),
        # 39 substituted nvidia/nemotron-3.5-lightning:free (8,400 bps)
        eff_q = compute_substitution_adjusted_quality_bps(9_250, 8_400, 1, 39)
        self.assertEqual(eff_q, 8_440)
        self.assertGreaterEqual(eff_q, 8_400)
        self.assertLessEqual(eff_q, 9_250)

        high_sla = evaluate_substitution_pin_policy(9_250, 8_400, 1, 39, 9_000)
        self.assertTrue(high_sla.pin_disallow_fallbacks)
        self.assertTrue(high_sla.eligible_for_sla)
        self.assertEqual(high_sla.substitution_rate_bps, 9_750)
        self.assertEqual(high_sla.action, "PIN_ALLOW_FALLBACKS_FALSE")

        low_sla = evaluate_substitution_pin_policy(9_250, 8_400, 1, 39, 8_200)
        self.assertFalse(low_sla.pin_disallow_fallbacks)
        self.assertEqual(low_sla.action, "ADMIT_POOLED_FREE_DEFAULT")

    def test_shared_free_pool_blocks_k_alias_overcount_and_9usd_cliff(self) -> None:
        self.assertEqual(openrouter_shared_free_rpd_cap(5_000_000), 50)
        self.assertEqual(openrouter_shared_free_rpd_cap(OPENROUTER_FEE_ABSORBED_MICRO_USD), 1_000)

        # Three :free aliases at [400, 350, 250] = 1,000 total RPD: each < 1,000 individually,
        # but shared account-wide :free pool is full!
        blocked = admit_openrouter_shared_free_pool(
            (3, 4, 2), (400, 350, 250), OPENROUTER_FEE_ABSORBED_MICRO_USD
        )
        self.assertFalse(blocked.admitted)
        self.assertEqual(blocked.reason_code, "BLOCK_SHARED_FREE_RPD_CAP")

        ok = admit_openrouter_shared_free_pool(
            (3, 4, 2), (400, 350, 249), OPENROUTER_FEE_ABSORBED_MICRO_USD
        )
        self.assertTrue(ok.admitted)
        self.assertEqual(ok.pooled_rpd_used, 1_000)

    def test_crn500_ablation_strict_dominance_and_opsec_zero_chr36(self) -> None:
        res = run_crn500_pg17_dec04_substitution_overflow_ablation(num_seeds=500, calls_per_seed=80)
        self.assertLess(res["guarded_429_count"], res["naive_429_count"] // 10)
        self.assertEqual(res["guarded_sla_breaches"], 0)
        self.assertGreater(res["naive_sla_breaches"], 5_000)
        self.assertGreater(res["guarded_mean_net_bps_per_seed"], res["naive_mean_net_bps_per_seed"])

        root = Path(__file__).resolve().parents[1]
        for rel in (
            "src/drift_watch/openrouter_substitution_overflow_guard.py",
            "tests/test_openrouter_substitution_overflow_guard.py",
            "formal/DriftWatchSubstitutionOverflowPoolSoundness.lean",
        ):
            self.assertEqual((root / rel).read_bytes().count(36), 0)


if __name__ == "__main__":
    unittest.main()
