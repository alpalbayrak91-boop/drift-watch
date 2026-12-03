# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT OR Apache-2.0
"""Unit tests for QuotaWhittleRouterV2, DualStockFlowNeuronLedger, and Dec 2026 ZDR/HTTP guards."""

from __future__ import annotations

from pathlib import Path
import unittest

from drift_watch.inference_quota_whittle_v2_guard import (
    CF_DAILY_FREE_NEURONS,
    DualStockFlowNeuronLedger,
    GEMINI_TIER1_LOCK90_10MIN_MICRO_USD,
    QuotaWhittleRouterV2,
    VERIFIED_DEC2026_7_ZDR_ARMS,
    classify_provider_http_error,
    compute_cf_paid_overage_micro_usd,
    is_gemini_rpd_reset_due,
    run_crn500_whittle_v2_benchmark,
    verify_dec2026_counterexamples,
)


class TestInferenceQuotaWhittleV2Guard(unittest.TestCase):
    def test_all_six_dec2026_counterexamples_hold(self) -> None:
        verdicts = verify_dec2026_counterexamples()
        for key, passed in verdicts.items():
            self.assertTrue(passed, msg=f"Counterexample check failed: {key}")

    def test_stock_conservation_under_normal_and_overrun_settlement(self) -> None:
        ledger = DualStockFlowNeuronLedger(initial_stock_micro_usd=20_000)
        ok, reason = ledger.admit("r1", now_sec=1.0, base_worst_micro_usd=6_000)
        self.assertTrue(ok)
        self.assertEqual(reason, "ADMITTED")
        self.assertTrue(ledger.check_conservation())
        refund = ledger.settle("r1", now_sec=2.0, actual_base_micro_usd=4_200)
        self.assertEqual(refund, 1_800)
        self.assertFalse(ledger.circuit_tripped)
        self.assertTrue(ledger.check_conservation())

        ok2, _ = ledger.admit("r2", now_sec=3.0, base_worst_micro_usd=5_000)
        self.assertTrue(ok2)
        refund2 = ledger.settle("r2", now_sec=4.0, actual_base_micro_usd=25_000)
        self.assertEqual(refund2, 0)
        self.assertTrue(ledger.circuit_tripped)
        self.assertEqual(ledger.available_micro_usd, 0)
        self.assertEqual(ledger.settled_micro_usd, 20_000)
        self.assertEqual(ledger.unbacked_overrun_micro_usd, 9_200)
        self.assertTrue(ledger.check_conservation())

        ok3, reason3 = ledger.admit("r3", now_sec=5.0, base_worst_micro_usd=100)
        self.assertFalse(ok3)
        self.assertEqual(reason3, "CIRCUIT_TRIPPED_OVERRUN")

    def test_sliding_10min_flow_window_eviction(self) -> None:
        ledger = DualStockFlowNeuronLedger(
            initial_stock_micro_usd=50_000_000,
            rolling_flow_cap_micro_usd=GEMINI_TIER1_LOCK90_10MIN_MICRO_USD,
            flow_window_sec=600.0,
        )
        ok1, _ = ledger.admit("f1", now_sec=0.0, base_worst_micro_usd=8_800_000)
        self.assertTrue(ok1)
        ledger.settle("f1", now_sec=5.0, actual_base_micro_usd=8_800_000)

        ok_blocked, reason = ledger.admit("f2", now_sec=300.0, base_worst_micro_usd=500_000)
        self.assertFalse(ok_blocked)
        self.assertEqual(reason, "ROLLING_10MIN_FLOW_WALL_GUARD")

        ok_after, _ = ledger.admit("f3", now_sec=606.0, base_worst_micro_usd=500_000)
        self.assertTrue(ok_after)

    def test_cloudflare_free_vs_paid_neuron_bridge(self) -> None:
        self.assertEqual(compute_cf_paid_overage_micro_usd(0, CF_DAILY_FREE_NEURONS), 0)
        self.assertEqual(compute_cf_paid_overage_micro_usd(9_500, 1_500), 11)

        free_ledger = DualStockFlowNeuronLedger(initial_stock_micro_usd=1_000_000, workers_paid_plan=False)
        ok_free, reason_free = free_ledger.admit("cf1", 1.0, base_worst_micro_usd=0, est_neurons=9_501)
        self.assertFalse(ok_free)
        self.assertEqual(reason_free, "CF_FREE_NEURON_LOCK95_GUARD")

        paid_ledger = DualStockFlowNeuronLedger(initial_stock_micro_usd=1_000_000, workers_paid_plan=True)
        ok_paid, _ = paid_ledger.admit("cf2", 1.0, base_worst_micro_usd=0, est_neurons=11_000)
        self.assertTrue(ok_paid)
        self.assertEqual(paid_ledger.escrowed_micro_usd, 11)
        paid_ledger.settle("cf2", 2.0, actual_base_micro_usd=0, actual_neurons=11_000)
        self.assertEqual(paid_ledger.settled_micro_usd, 11)
        self.assertTrue(paid_ledger.check_conservation())

    def test_http_subcode_and_pacific_reset_guards(self) -> None:
        self.assertEqual(
            classify_provider_http_error("groq", 498).quarantine_mode,
            "REROUTE_IMMEDIATE_NO_PENALTY",
        )
        self.assertEqual(
            classify_provider_http_error("cloudflare", 403, "5035").quarantine_mode,
            "MASK_PAID_MODEL_PAIR",
        )
        self.assertEqual(
            classify_provider_http_error("gemini", 429, "RPD_EXHAUSTED", seconds_until_pacific_midnight=28500).cooldown_sec,
            28500,
        )
        self.assertFalse(is_gemini_rpd_reset_due(419, is_pdt_summer=True))
        self.assertTrue(is_gemini_rpd_reset_due(420, is_pdt_summer=True))

    def test_etag_304_zero_cost_and_crn500_dominance(self) -> None:
        router = QuotaWhittleRouterV2()
        self.assertEqual(len(VERIFIED_DEC2026_7_ZDR_ARMS), 7)
        r1 = router.route_and_settle("q1", "sha_same", 1.0, 200, 100, 80, confidential=True)
        self.assertEqual(r1["status"], "ROUTED_OK")
        r2 = router.route_and_settle("q2", "sha_same", 2.0, 200, 100, 80, confidential=True, etag_hit=True)
        self.assertEqual(r2["status"], "HTTP_304_NOT_MODIFIED")
        self.assertEqual(r2["cost_micro_usd"], 0)

        bench = run_crn500_whittle_v2_benchmark(n_seeds=500)
        self.assertEqual(bench["whittle_zdr_leaks"], 0)
        self.assertEqual(bench["whittle_flow_breaches"], 0)
        self.assertLess(bench["whittle_v2_mean_429"], bench["blind_rr_mean_429"])
        self.assertLess(bench["whittle_v2_mean_429"], bench["single_arm_mean_429"])
        self.assertEqual(bench["whittle_strict_wins"], 500)

    def test_kural3_zero_ascii36_across_module_tests_and_lean(self) -> None:
        repo_root = Path(__file__).resolve().parents[1]
        targets = [
            repo_root / "src" / "drift_watch" / "inference_quota_whittle_v2_guard.py",
            repo_root / "tests" / "test_inference_quota_whittle_v2_guard.py",
            repo_root / "formal" / "DriftWatchInferenceQuotaWhittleV2Soundness.lean",
        ]
        for p in targets:
            raw = p.read_bytes()
            self.assertEqual(raw.count(bytes([36])), 0, msg=f"Found ASCII-36 in {p}")


if __name__ == "__main__":
    unittest.main()
