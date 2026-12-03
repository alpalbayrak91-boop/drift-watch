# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit and property tests for src/drift_watch/cache_cliff_spendguard.py."""

from __future__ import annotations

import ast
from decimal import Decimal
import inspect
from pathlib import Path
import unittest

from drift_watch.cache_cliff_spendguard import (
    FILE_OCR_FLAT_MICRO_USD_PER_PAGE,
    STANDALONE_SEARCH_MICRO_USD_PER_REQ,
    HardCapConcurrencyLedger,
    build_default_cache_cliff_lanes,
    cache_cliff_spendguard_zero_cash_gate_bps,
    cache_concurrency_whittle_index,
    compute_cache_cliff_call_cost_usd,
    compute_flat_ocr_cost_micro_usd,
    compute_web_search_route_micro_usd,
    is_weekday_peak_utc,
    run_cache_cliff_concurrency_crn_ablation,
)


class TestCacheCliffSpendGuard(unittest.TestCase):
    def test_01_pure_ast_zero_call_and_zero_chr36_hygiene(self) -> None:
        src = inspect.getsource(cache_cliff_spendguard_zero_cash_gate_bps)
        self.assertNotIn(chr(36), src)
        self.assertEqual(cache_cliff_spendguard_zero_cash_gate_bps.__code__.co_names, ())
        tree = ast.parse(src)
        for node in ast.walk(tree):
            self.assertNotIsInstance(node, (ast.Call, ast.Attribute, ast.Subscript, ast.For, ast.While))

        self.assertEqual(cache_cliff_spendguard_zero_cash_gate_bps(60, 60, 60, 60, 60, 60), 6400)
        self.assertEqual(cache_cliff_spendguard_zero_cash_gate_bps(80, 80, 80, 80, 80, 80), 32680)
        self.assertEqual(cache_cliff_spendguard_zero_cash_gate_bps(100, 100, 100, 100, 100, 100), 68560)
        self.assertEqual(cache_cliff_spendguard_zero_cash_gate_bps(59, 100, 100, 100, 100, 100), -29800)
        self.assertEqual(cache_cliff_spendguard_zero_cash_gate_bps(True, 80, 80, 80, 80, 80), -30000)

    def test_02_deepseek_50x_30x_cache_cliffs_and_holiday_weekend_offpeak(self) -> None:
        by_id = {x.lane_id: x for x in build_default_cache_cliff_lanes()}
        flash = by_id["deepseek_v41_flash"]
        pro = by_id["deepseek_v4_pro"]
        self.assertEqual(flash.max_in_flight, 2500)
        self.assertEqual(flash.rpm_cap, 0)
        self.assertEqual(pro.max_in_flight, 500)
        self.assertEqual(pro.rpd_cap, 0)

        c_off_miss = compute_cache_cliff_call_cost_usd(flash, 1_000_000, 0, Decimal("0.00"), 12 * 60, True)
        c_off_hit = compute_cache_cliff_call_cost_usd(flash, 1_000_000, 0, Decimal("1.00"), 12 * 60, True)
        c_peak_miss = compute_cache_cliff_call_cost_usd(flash, 1_000_000, 0, Decimal("0.00"), 2 * 60, True)
        c_holiday_miss = compute_cache_cliff_call_cost_usd(
            flash, 1_000_000, 0, Decimal("0.00"), 2 * 60, True, is_public_holiday_offpeak=True
        )
        self.assertEqual(c_off_miss, Decimal("0.150000"))
        self.assertEqual(c_off_hit, Decimal("0.003000"))
        self.assertEqual(c_off_miss / c_off_hit, Decimal("50"))
        self.assertEqual(c_peak_miss, Decimal("0.300000"))
        self.assertEqual(c_holiday_miss, Decimal("0.150000"))

        p_off_miss = compute_cache_cliff_call_cost_usd(pro, 1_000_000, 0, Decimal("0.00"), 15 * 60, True)
        p_off_hit = compute_cache_cliff_call_cost_usd(pro, 1_000_000, 0, Decimal("1.00"), 15 * 60, True)
        p_peak_out = compute_cache_cliff_call_cost_usd(pro, 0, 1_000_000, Decimal("0.00"), 7 * 60, True)
        self.assertEqual(p_off_miss / p_off_hit, Decimal("30"))
        self.assertEqual(p_peak_out, Decimal("3.960000"))
        self.assertFalse(is_weekday_peak_utc(2 * 60, False, flash.peak_utc_windows))

    def test_03_nov18_serverside_web_search_zero_fee_vs_standalone_and_flat_ocr(self) -> None:
        by_id = {x.lane_id: x for x in build_default_cache_cliff_lanes()}
        flash = by_id["deepseek_v41_flash"]
        comp = compute_web_search_route_micro_usd(
            flash,
            search_calls=10,
            appended_tokens_per_search=1000,
            minute_of_day=14 * 60,
            use_serverside_tool=True,
            cache_hit_on_subsequent_turn=True,
            is_weekday=True,
        )
        self.assertEqual(comp["saved_request_fee_micro_usd"], 10 * STANDALONE_SEARCH_MICRO_USD_PER_REQ)
        self.assertLess(comp["routed_total_micro_usd"], comp["standalone_total_micro_usd"])
        self.assertEqual(compute_flat_ocr_cost_micro_usd(1000), 1000 * FILE_OCR_FLAT_MICRO_USD_PER_PAGE)

    def test_04_hardcap_concurrency_ledger_and_whittle_monotonicity(self) -> None:
        ledger = HardCapConcurrencyLedger(cap_micro_usd=500, max_in_flight=2)
        self.assertTrue(ledger.try_admit(300))
        self.assertTrue(ledger.try_admit(200))
        self.assertFalse(ledger.try_admit(0))  # Blocked by max_in_flight=2
        ledger.release_slot()
        self.assertFalse(ledger.try_admit(1))  # Blocked by cap_micro_usd=500
        self.assertTrue(ledger.try_admit(0))
        self.assertEqual(ledger.spent_micro_usd, 500)

        w_low = cache_concurrency_whittle_index(
            Decimal("0.95"), Decimal("0.80"), Decimal("0.10"), Decimal("0.05"), Decimal("0.0005"), False
        )
        w_high_haz = cache_concurrency_whittle_index(
            Decimal("0.95"), Decimal("0.80"), Decimal("0.10"), Decimal("0.35"), Decimal("0.0005"), False
        )
        w_peak = cache_concurrency_whittle_index(
            Decimal("0.95"), Decimal("0.80"), Decimal("0.10"), Decimal("0.05"), Decimal("0.0010"), True
        )
        w_sat = cache_concurrency_whittle_index(
            Decimal("0.95"), Decimal("0.80"), Decimal("1.00"), Decimal("0.05"), Decimal("0.0005"), False
        )
        self.assertGreater(w_low, w_high_haz)
        self.assertGreater(w_low, w_peak)
        self.assertEqual(w_sat, Decimal("-1.000000"))

    def test_05_crn_ablation_zero_cash_and_micro_budget(self) -> None:
        ab_zero = run_cache_cliff_concurrency_crn_ablation(Decimal("0.0000"), seeds=10)
        ab_micro = run_cache_cliff_concurrency_crn_ablation(Decimal("0.5000"), seeds=10)
        self.assertEqual(Decimal(str(ab_zero["guard_max_spend_usd"])), Decimal("0.000000"))
        self.assertLessEqual(Decimal(str(ab_micro["guard_max_spend_usd"])), Decimal("0.500000"))
        self.assertGreater(float(ab_zero["error_reduction_pct"]), 90.0)
        self.assertGreater(float(ab_micro["guard_mean_completed"]), float(ab_micro["naive_mean_completed"]))

        mod_path = Path(__file__).resolve().parents[1] / "src" / "drift_watch" / "cache_cliff_spendguard.py"
        lean_path = (
            Path(__file__).resolve().parents[1] / "formal" / "DriftWatchCacheCliffSpendGuardSoundness.lean"
        )
        self.assertNotIn(chr(36), mod_path.read_text(encoding="utf-8"))
        self.assertNotIn(chr(36), lean_path.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
