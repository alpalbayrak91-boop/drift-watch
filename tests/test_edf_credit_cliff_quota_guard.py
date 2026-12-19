# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Tests for edf_credit_cliff_quota_guard.py.

Zero ASCII-36 characters and zero assert statements (python3 -O invariant).
"""

from __future__ import annotations

import ast
from decimal import Decimal
from fractions import Fraction
from pathlib import Path
import sys
import unittest

_ROOT = Path(__file__).resolve().parent.parent
for _p in (_ROOT, _ROOT / "src"):
    if _p.is_dir() and str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

from src.drift_watch.edf_credit_cliff_quota_guard import (
    EntityRetentionContext,
    EvaluatedWorkload,
    QuotaWorkloadItem,
    deduplicate_workloads,
    evaluate_quota_workload,
    normalize_quarter_hour_ticks,
    schedule_edf_quota_knapsack,
)


class TestEdfCreditCliffQuotaGuard(unittest.TestCase):
    def test_01_quarter_hour_tick_normalization(self) -> None:
        self.assertEqual(normalize_quarter_hour_ticks(16), 64)
        self.assertEqual(normalize_quarter_hour_ticks("16"), 64)
        self.assertEqual(normalize_quarter_hour_ticks(Decimal("4.25")), 17)
        self.assertEqual(normalize_quarter_hour_ticks(Fraction(9, 4)), 9)
        with self.assertRaises(ValueError):
            normalize_quarter_hour_ticks("1.10")
        with self.assertRaises(ValueError):
            normalize_quarter_hour_ticks(False)  # type: ignore[arg-type]

    def test_02_voucher_only_override_and_entity_registration_fallback(self) -> None:
        unregistered = EntityRetentionContext(
            registered_exporter_entity=False,
            prior_accumulated_minor=35_000_000,
            fx_local_minor_per_usd_cent=36,
        )
        registered = EntityRetentionContext(
            registered_exporter_entity=True,
            repatriated_settlement=True,
            qualifying_technical_scope=True,
            prior_accumulated_minor=35_000_000,
            fx_local_minor_per_usd_cent=36,
        )
        voucher_item = QuotaWorkloadItem(
            workload_id="W-VOUCHER-CLIFF",
            endpoint_key="https://api.example.org/voucher",
            headline_cents=1_500_000,
            cash_cents=700_000,
            voucher_cents=175_000,
            voucher_liquidity_bps=0,
            fee_cents=0,
            failure_cost_cents=0,
            success_prob=Fraction(15, 100),
            duration_hours="16",
            deadline_hours="300",
            retention_mode="incidental_exemption",
            seat_divisor=4,
            single_operator=True,
            voucher_only_override=True,
        )
        ev_cliff = evaluate_quota_workload(voucher_item, unregistered)
        self.assertEqual(ev_cliff.liquid_gross_cents, 0)
        self.assertEqual(ev_cliff.status_code, "ZERO_LIQUID_CREDIT_CLIFF")

        export_item = QuotaWorkloadItem(
            workload_id="W-EXPORT-SERVICE",
            endpoint_key="https://api.example.org/export",
            headline_cents=200_000,
            cash_cents=185_000,
            voucher_cents=0,
            voucher_liquidity_bps=0,
            fee_cents=0,
            failure_cost_cents=0,
            success_prob=Fraction(14, 100),
            duration_hours="16",
            deadline_hours="720",
            retention_mode="entity_deduction",
        )
        ev_unreg = evaluate_quota_workload(export_item, unregistered)
        ev_reg = evaluate_quota_workload(export_item, registered)
        self.assertEqual(ev_unreg.status_code, "FALLBACK_PROGRESSIVE_UNREGISTERED")
        self.assertEqual(ev_reg.status_code, "OK_ENTITY_100PCT_DEDUCTION")
        self.assertEqual(ev_unreg.effective_withholding_bps, 1500)
        self.assertEqual(ev_reg.effective_withholding_bps, 0)

    def test_03_deduplication_and_edf_deadline_knapsack_optimality(self) -> None:
        dups = [
            EvaluatedWorkload(
                workload_id="W-DUP",
                endpoint_key="https://api.example.org/dup/",
                ticks=16,
                deadline_ticks=400,
                liquid_gross_cents=500_000,
                effective_withholding_bps=0,
                net_yield_cents=500_000,
                expected_cents_exact=Fraction(69_418, 1),
                expected_cents_floor=69_418,
                status_code="OK",
            )
            for _ in range(11)
        ]
        self.assertEqual(len(deduplicate_workloads(dups)), 1)
        self.assertEqual(schedule_edf_quota_knapsack(dups, 80).total_expected_cents_floor, 69_418)

        small_ratio = EvaluatedWorkload(
            workload_id="W-SMALL",
            endpoint_key="https://api.example.org/s",
            ticks=4,
            deadline_ticks=40,
            liquid_gross_cents=21_001,
            effective_withholding_bps=0,
            net_yield_cents=21_001,
            expected_cents_exact=Fraction(21_001, 1),
            expected_cents_floor=21_001,
            status_code="OK",
        )
        large_total = EvaluatedWorkload(
            workload_id="W-LARGE",
            endpoint_key="https://api.example.org/l",
            ticks=40,
            deadline_ticks=40,
            liquid_gross_cents=90_999,
            effective_withholding_bps=0,
            net_yield_cents=90_999,
            expected_cents_exact=Fraction(90_999, 1),
            expected_cents_floor=90_999,
            status_code="OK",
        )
        opt = schedule_edf_quota_knapsack([small_ratio, large_total], budget_hours=10)
        self.assertEqual(opt.total_expected_cents_floor, 90_999)

        twin_a = EvaluatedWorkload(
            workload_id="W-TWIN-A",
            endpoint_key="https://api.example.org/ta",
            ticks=24,
            deadline_ticks=24,
            liquid_gross_cents=50_000,
            effective_withholding_bps=0,
            net_yield_cents=50_000,
            expected_cents_exact=Fraction(50_000, 1),
            expected_cents_floor=50_000,
            status_code="OK",
        )
        twin_b = EvaluatedWorkload(
            workload_id="W-TWIN-B",
            endpoint_key="https://api.example.org/tb",
            ticks=24,
            deadline_ticks=24,
            liquid_gross_cents=50_000,
            effective_withholding_bps=0,
            net_yield_cents=50_000,
            expected_cents_exact=Fraction(50_000, 1),
            expected_cents_floor=50_000,
            status_code="OK",
        )
        sched_twins = schedule_edf_quota_knapsack([twin_a, twin_b], budget_hours=12)
        self.assertEqual(len(sched_twins.selected), 1)
        self.assertEqual(sched_twins.total_expected_cents_floor, 50_000)

    def test_04_ast_hygiene_and_zero_ascii36(self) -> None:
        for rel in (
            "src/drift_watch/edf_credit_cliff_quota_guard.py",
            "tests/test_edf_credit_cliff_quota_guard.py",
            "formal/edf_credit_gate/DriftWatchEdfCreditCliffSoundness.lean",
        ):
            path = _ROOT / rel
            text = path.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), text)
            if rel.endswith(".py"):
                tree = ast.parse(text)
                self.assertEqual([n for n in ast.walk(tree) if isinstance(n, ast.Assert)], [])


if __name__ == "__main__":
    unittest.main()
