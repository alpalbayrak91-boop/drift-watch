# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit, hostile spec-gaming, pure-AST co_names, PBT-5000, Lean-parity, and CRN tests
for Part 9 DBIF-Whittle Escrow, CAS Reaper, 3-Way ZDR Gate & Serverless GPU Scaledown.
"""

from __future__ import annotations

import ast
from enum import IntEnum, IntFlag
import inspect
import pathlib
import random
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT / "src") not in sys.path:
    sys.path.insert(0, str(ROOT / "src"))

from drift_watch.dbif_whittle_gpu_zdr_guard import (  # noqa: E402
    MODAL_L4_RATE_MICRO_USD_PER_SEC,
    DualBucketEscrowLedger,
    compute_coupled_gpu_batch_micro_usd,
    compute_dynamic_voucher_reserve_micro_usd,
    dbif_whittle_gpu_zdr_gate_bps,
    evaluate_zdr_fail_closed_endpoint,
    run_crn_dbif_whittle_ablation,
    verify_dbif_counterexamples,
)


class _SubInt(int):
    pass


class _EvilEqInt(int):
    def __eq__(self, other: object) -> bool:
        raise RuntimeError("dunder trap")


class _StatusEnum(IntEnum):
    OK = 80


class _BitFlag(IntFlag):
    PASS = 80


class _TrojanSpoof:
    def __repr__(self) -> str:
        return "80"


class DbifWhittleGpuZdrGuardTests(unittest.TestCase):
    def test_01_pure_ast_co_names_and_zero_ascii36(self) -> None:
        self.assertEqual(dbif_whittle_gpu_zdr_gate_bps.__code__.co_names, ())
        src = inspect.getsource(dbif_whittle_gpu_zdr_gate_bps)
        tree = ast.parse(src)
        for node in ast.walk(tree):
            self.assertNotIsInstance(node, (ast.Import, ast.ImportFrom, ast.Call, ast.Attribute))

        for rel in (
            "src/drift_watch/dbif_whittle_gpu_zdr_guard.py",
            "tests/test_dbif_whittle_gpu_zdr_guard.py",
            "formal/DriftWatchDbifWhittleGpuZdrSoundness.lean",
        ):
            raw = (ROOT / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), raw)

    def test_02_hostile_spec_gaming_and_ood_rejection(self) -> None:
        hostiles = (
            True,
            False,
            None,
            80.0,
            "80",
            _SubInt(80),
            _EvilEqInt(80),
            _StatusEnum.OK,
            _BitFlag.PASS,
            _TrojanSpoof(),
            -6,
            106,
        )
        for bad in hostiles:
            for slot in range(5):
                args = [80, 80, 80, 80, 80]
                args[slot] = bad
                self.assertEqual(dbif_whittle_gpu_zdr_gate_bps(*args), -30000)

        for ood in (-5, -1, 101, 105):
            self.assertEqual(dbif_whittle_gpu_zdr_gate_bps(ood, 80, 80, 80, 80), -29000)
        for low in (0, 35, 59):
            self.assertEqual(dbif_whittle_gpu_zdr_gate_bps(low, 100, 100, 100, 100), -26000)

    def test_03_lean_parity_hessian_and_pbt_5000(self) -> None:
        self.assertEqual(dbif_whittle_gpu_zdr_gate_bps(60, 60, 60, 60, 60), 4400)
        self.assertEqual(dbif_whittle_gpu_zdr_gate_bps(100, 100, 100, 100, 100), 45200)
        self.assertEqual(
            dbif_whittle_gpu_zdr_gate_bps(60, 60, 60, 60, 60)
            - dbif_whittle_gpu_zdr_gate_bps(59, 100, 100, 100, 100),
            30400,
        )
        rng = random.Random(20261202)
        for _ in range(5000):
            v = [rng.randint(60, 98) for _ in range(5)]
            s0 = dbif_whittle_gpu_zdr_gate_bps(*v)
            self.assertTrue(4400 <= s0 <= 45200)
            k = rng.randint(0, 4)
            v1 = list(v)
            v1[k] += 1
            self.assertGreaterEqual(dbif_whittle_gpu_zdr_gate_bps(*v1) - s0, 140)
            if k < 4:
                v2 = list(v)
                v2[k + 1] += 1
                v12 = list(v)
                v12[k] += 1
                v12[k + 1] += 1
                hess = (
                    dbif_whittle_gpu_zdr_gate_bps(*v12)
                    - dbif_whittle_gpu_zdr_gate_bps(*v1)
                    - dbif_whittle_gpu_zdr_gate_bps(*v2)
                    + s0
                )
                self.assertEqual(hess, 2)

    def test_04_cx1_to_cx5_and_dual_bucket_conservation(self) -> None:
        cx = verify_dbif_counterexamples()
        self.assertEqual(cx["CX1"]["hardened_overage_micro_usd"], 0)
        self.assertEqual(cx["CX2"]["reaped_count_second_pass"], 0)
        self.assertEqual(cx["CX2"]["stale_settle_accepted"], 0)
        self.assertGreater(cx["CX3"]["vuln_leaks"], 0)
        self.assertEqual(cx["CX3"]["hardened_leaks"], 0)
        self.assertEqual(cx["CX4"]["legacy_300s_mu"] - cx["CX4"]["coupled_15s_mu"], 5_871_000)
        self.assertEqual(cx["CX5"]["static_spoilage_mu"], 1_600_000)
        self.assertEqual(cx["CX5"]["dynamic_spoilage_mu"], 0)

        ledger = DualBucketEscrowLedger(recurring_grant_micro_usd=2000, coupon_grant_micro_usd=3000)
        ep = ledger.reserve("job-a", 4500, acquired_epoch_s=10)
        self.assertEqual(ep, 1)
        self.assertTrue(ledger.check_conservation())
        self.assertTrue(ledger.settle_cas("job-a", msg_epoch=1, actual_micro_usd=3200))
        self.assertTrue(ledger.check_conservation())
        self.assertEqual(ledger.coupon_settled_micro_usd, 3000)
        self.assertEqual(ledger.recurring_settled_micro_usd, 200)
        self.assertEqual(ledger.recurring_available_micro_usd, 1800)

        self.assertFalse(evaluate_zdr_fail_closed_endpoint(True, True, False))
        self.assertTrue(evaluate_zdr_fail_closed_endpoint(True, False, False))
        self.assertEqual(MODAL_L4_RATE_MICRO_USD_PER_SEC, 206)
        self.assertEqual(compute_dynamic_voucher_reserve_micro_usd(1_600_000, 200_000, 0), 0)
        _, tot, gap = compute_coupled_gpu_batch_micro_usd(10, 15, 60)
        self.assertEqual((tot, gap), (10 * 75 * 206, 10 * 60 * 206))

    def test_05_crn_ablation_dominance(self) -> None:
        res = run_crn_dbif_whittle_ablation(n_seeds=60, n_jobs=160, or_rpd_cap=1000)
        p_stat = res["single_bucket_static"]
        p_dbif = res["dbif_whittle_inflight"]
        self.assertEqual(p_dbif["total_http_429"], 0)
        self.assertEqual(p_dbif["total_http_402"], 0)
        self.assertEqual(p_dbif["total_zdr_violations"], 0)
        self.assertLess(p_dbif["mean_cash_usd"], p_stat["mean_cash_usd"])
        self.assertLess(p_dbif["mean_spoilage_pct"], p_stat["mean_spoilage_pct"])


if __name__ == "__main__":
    unittest.main()
