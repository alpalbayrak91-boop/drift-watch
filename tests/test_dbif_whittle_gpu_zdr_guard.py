#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT OR Apache-2.0
"""Unit tests for drift_watch.dbif_whittle_gpu_zdr_guard."""

from __future__ import annotations

from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

import drift_watch
from drift_watch.dbif_whittle_gpu_zdr_guard import (
    MODAL_L4_RATE_MICRO_USD_PER_SEC,
    DualBucketEscrowLedger,
    compute_causal_gpu_worst_case_micro_usd,
    compute_coupled_gpu_batch_micro_usd,
    compute_dynamic_voucher_reserve_micro_usd,
    dbif_whittle_gpu_zdr_gate_bps,
    evaluate_zdr_fail_closed_endpoint,
    run_crn_dbif_whittle_ablation,
    verify_dbif_counterexamples,
)


class TestDbifWhittleGpuZdrGuard(unittest.TestCase):
    def test_zero_ascii_dollar_across_artifacts(self) -> None:
        paths = [
            SRC_DIR / "drift_watch" / "dbif_whittle_gpu_zdr_guard.py",
            REPO_ROOT / "formal" / "DriftWatchDbifWhittleGpuZdrSoundness.lean",
            Path(__file__),
        ]
        for p in paths:
            self.assertNotIn(chr(36), p.read_text(encoding="utf-8"), f"ASCII-36 in {p}")

    def test_top_level_drift_watch_exports_all_12_dbif_symbols(self) -> None:
        expected = [
            "CEREBRAS_FREE_RETIRED_EPOCH_UTC",
            "GITHUB_MODELS_RETIRED_EPOCH_UTC",
            "MODAL_H100_RATE_MICRO_USD_PER_SEC",
            "MODAL_L4_RATE_MICRO_USD_PER_SEC",
            "MODAL_MODEL_API_CREDIT_EXCLUSION_EPOCH_UTC",
            "DualBucketEscrowLedger",
            "compute_coupled_gpu_batch_micro_usd",
            "compute_dynamic_voucher_reserve_micro_usd",
            "dbif_whittle_gpu_zdr_gate_bps",
            "evaluate_zdr_fail_closed_endpoint",
            "run_crn_dbif_whittle_ablation",
            "verify_dbif_counterexamples",
        ]
        for sym in expected:
            self.assertTrue(hasattr(drift_watch, sym), f"Missing top-level symbol {sym}")

    def test_counterexamples_and_overrun_circuit_breaker(self) -> None:
        verdicts = verify_dbif_counterexamples()
        for key, ok in verdicts.items():
            self.assertTrue(ok, f"Counterexample failed: {key}")

    def test_token_overrun_trips_circuit_without_clamping_window(self) -> None:
        ledger = DualBucketEscrowLedger(rpm_limit=10, gross_tpm_limit=10000, initial_voucher_micro_usd=50000)
        ok, _ = ledger.admit_phase1("req_tok", 0.0, prompt_tokens=2000, max_output_tokens=2000, worst_case_micro_usd=3000)
        self.assertTrue(ok)
        refund = ledger.settle_phase2("req_tok", 1.5, actual_gross_tokens=5200, actual_cost_micro_usd=2400)
        self.assertEqual(refund, 600)
        self.assertTrue(ledger.circuit_tripped)
        self.assertEqual(ledger.current_window_gross_tokens(2.0), 5200)
        self.assertTrue(ledger.check_conservation_invariant())

    def test_causal_worst_case_bounds_realized_cost_for_all_gaps(self) -> None:
        causal_bound = compute_causal_gpu_worst_case_micro_usd(
            max_exec_sec=8,
            scaledown_window_sec=10,
            max_cold_boot_sec=4,
            gpu_rate_micro_usd_per_sec=MODAL_L4_RATE_MICRO_USD_PER_SEC,
            cpu_milli_cores=500,
            memory_mib=2048,
        )
        for exec_s in (1, 4, 8):
            for gap_s in (0, 3, 10, 25, 120):
                for boot_s in (0, 2, 4):
                    realized = compute_coupled_gpu_batch_micro_usd(
                        exec_sec=exec_s,
                        inter_arrival_sec=gap_s,
                        scaledown_window_sec=10,
                        gpu_rate_micro_usd_per_sec=MODAL_L4_RATE_MICRO_USD_PER_SEC,
                        cpu_milli_cores=500,
                        memory_mib=2048,
                        cold_boot_sec=boot_s,
                    )
                    self.assertLessEqual(realized, causal_bound)

    def test_zdr_and_bps_gate_fail_closed(self) -> None:
        self.assertEqual(dbif_whittle_gpu_zdr_gate_bps(50000, 10000, 2000, 10000, False, True), 0)
        self.assertEqual(dbif_whittle_gpu_zdr_gate_bps(10000, 10000, 2000, 10000, True, True), 0)
        self.assertEqual(dbif_whittle_gpu_zdr_gate_bps(50000, 10000, 10000, 10000, True, True), 0)
        pos = dbif_whittle_gpu_zdr_gate_bps(50000, 10000, 2000, 10000, True, True)
        self.assertGreater(pos, 0)
        self.assertLessEqual(pos, 10000)

        v_modal_api = evaluate_zdr_fail_closed_endpoint("modal_model_api", 1796256000, zero_card_overage=True)
        self.assertFalse(v_modal_api.allowed)
        self.assertEqual(compute_dynamic_voucher_reserve_micro_usd(40000, 0, 120000, 2500), 0)

    def test_causal_crn_ablation_ordering_and_zero_429(self) -> None:
        res = run_crn_dbif_whittle_ablation(n_seeds=30)
        self.assertTrue(res["causal_lookahead_free"])
        pol = res["policies"]
        self.assertEqual(pol["P3_DBIF_Cliff_Whittle_5s"]["mean_429_rate"], 0.0)
        self.assertEqual(pol["P3_DBIF_Cliff_Whittle_5s"]["total_zdr_leaks"], 0)
        self.assertEqual(pol["P3_DBIF_Cliff_Whittle_5s"]["total_card_overage_usd"], 0.0)
        self.assertGreater(pol["P3_DBIF_Cliff_Whittle_5s"]["mean_nonzero_inflight_frac"], 0.25)
        self.assertGreater(res["ceteris_paribus_p3_minus_p2_5s"]["mean_delta_usd"], 0.0)
        self.assertGreater(res["scaledown_only_p2_5s_minus_p2_60s"]["mean_delta_usd"], 0.0)
        self.assertGreater(res["escrow_plus_reserve_p3_minus_p1_5s"]["mean_delta_usd"], 0.0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
