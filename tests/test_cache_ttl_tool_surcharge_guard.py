# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit and formal-parity tests for CacheTtlToolSurchargeGuard (T1..T16)."""

from __future__ import annotations

import ast
import inspect
import pathlib
import sys
import unittest

try:
    from drift_watch import cache_ttl_tool_surcharge_guard as guard_mod
except ModuleNotFoundError:
    _KONU5_DIR = pathlib.Path(__file__).resolve().parents[1] / "konu5"
    if str(_KONU5_DIR) not in sys.path:
        sys.path.insert(0, str(_KONU5_DIR))
    import cache_ttl_tool_surcharge_guard as guard_mod  # type: ignore[no-redef]


class TestCacheTtlToolSurchargeGuard(unittest.TestCase):
    """Deterministic 22-test suite covering Lean T1..T16 parity and provider cliffs."""

    def test_01_t1_interarrival_envelope_5m_vs_1h(self) -> None:
        for n in (1, 2, 3, 5, 12):
            for delta_s in (301, 600, 1800, 3600):
                self.assertEqual(guard_mod.sim_cache_5m_bps(delta_s, n), n * 12_500)
                self.assertEqual(guard_mod.sim_cache_1h_bps(delta_s, n), 20_000 + (n - 1) * 1_000)

    def test_02_t2_1h_strictly_cheaper_than_5m_for_n_ge_2(self) -> None:
        for n in (2, 3, 8, 25):
            for delta_s in (301, 900, 3600):
                c1h = guard_mod.sim_cache_1h_bps(delta_s, n)
                c5m = guard_mod.sim_cache_5m_bps(delta_s, n)
                self.assertLess(c1h, c5m)
                sel = guard_mod.select_anthropic_cache_mode("claude-sonnet-4-5", 50_000, n, delta_s, False)
                if n == 2:
                    self.assertEqual(sel.selected_mode, "UNCACHED")
                    self.assertEqual(sel.selected_trace_bps, 20_000)
                else:
                    self.assertEqual(sel.selected_mode, "CACHE_1H")

    def test_03_t3_1h_strictly_cheaper_than_uncached_for_n_ge_3(self) -> None:
        for n in (3, 4, 10, 40):
            for delta_s in (350, 1200, 3600):
                c1h = guard_mod.sim_cache_1h_bps(delta_s, n)
                c_un = guard_mod.sim_uncached_bps(n)
                self.assertLess(c1h, c_un)
                sel = guard_mod.select_anthropic_cache_mode("claude-opus-4-6", 80_000, n, delta_s, False)
                self.assertEqual(sel.selected_mode, "CACHE_1H")

    def test_04_t4_single_shot_hierarchy_and_batch_mode(self) -> None:
        for delta_s in (0, 120, 900, 7200):
            for base_units in (1, 7, 100):
                b50 = guard_mod.sim_batch_50_bps(1) * base_units
                un = guard_mod.sim_uncached_bps(1) * base_units
                c5m = guard_mod.sim_cache_5m_bps(delta_s, 1) * base_units
                c1h = guard_mod.sim_cache_1h_bps(delta_s, 1) * base_units
                self.assertLess(b50, un)
                self.assertLess(un, c5m)
                self.assertLess(c5m, c1h)
        sel_sync = guard_mod.select_anthropic_cache_mode("claude-sonnet-4-5", 40_000, 1, 60, allow_batch=False)
        self.assertEqual(sel_sync.selected_mode, "UNCACHED")
        sel_batch = guard_mod.select_anthropic_cache_mode("claude-sonnet-4-5", 40_000, 1, 60, allow_batch=True)
        self.assertEqual(sel_batch.selected_mode, "BATCH_50")
        self.assertEqual(sel_batch.scaled_prompt_token_units, 20_000)

    def test_05_sub_5m_interarrival_prefers_5m_cache_at_n_ge_2(self) -> None:
        sel = guard_mod.select_anthropic_cache_mode("claude-sonnet-4-5", 60_000, 2, 180, allow_batch=False)
        self.assertEqual(sel.trace_5m_bps, 13_500)
        self.assertEqual(sel.trace_1h_bps, 21_000)
        self.assertEqual(sel.trace_uncached_bps, 20_000)
        self.assertEqual(sel.selected_mode, "CACHE_5M")

    def test_06_haiku_5_5_100k_prompt_token_cap_enforced(self) -> None:
        ok_boundary = guard_mod.select_anthropic_cache_mode("claude-haiku-5-5", 100_000, 3, 120, False)
        self.assertTrue(ok_boundary.allowed)
        self.assertEqual(ok_boundary.reason_code, "OK")

        blocked = guard_mod.select_anthropic_cache_mode("claude-haiku-5.5-202611", 100_001, 3, 120, True)
        self.assertFalse(blocked.allowed)
        self.assertEqual(blocked.selected_mode, "BLOCKED_HAIKU_5_5_PROMPT_CAP")
        self.assertEqual(blocked.reason_code, "HAIKU_5_5_100K_PROMPT_LIMIT_EXCEEDED")

        non_haiku = guard_mod.select_anthropic_cache_mode("claude-sonnet-4-5", 150_000, 3, 120, False)
        self.assertTrue(non_haiku.allowed)

    def test_07_t5_storage_net_savings_iff_threshold(self) -> None:
        self.assertGreater(guard_mod.net_cache_savings_micro_usd(1_000, 400, 100, 5), 0)
        self.assertFalse(guard_mod.should_cache_bypass(1_000, 400, 100, 5))
        self.assertEqual(guard_mod.net_cache_savings_micro_usd(1_000, 400, 100, 6), 0)
        self.assertTrue(guard_mod.should_cache_bypass(1_000, 400, 100, 6))

    def test_08_t6_t7_negative_savings_triggers_bypass_and_caps_cost(self) -> None:
        for hold_hours in range(0, 15):
            routed = guard_mod.routed_effective_cost_micro_usd(1_200, 500, 150, hold_hours)
            self.assertLessEqual(routed, 1_200)
            savings = guard_mod.net_cache_savings_micro_usd(1_200, 500, 150, hold_hours)
            if savings < 0:
                self.assertTrue(guard_mod.should_cache_bypass(1_200, 500, 150, hold_hours))
                self.assertEqual(routed, 1_200)

    def test_09_t14_storage_hold_hours_monotone_bypass(self) -> None:
        prev_bypass = False
        for h in range(0, 20):
            curr = guard_mod.should_cache_bypass(900, 300, 100, h)
            if prev_bypass:
                self.assertTrue(curr)
            prev_bypass = curr

    def test_10_t16_gemini_explicit_cache_3600_scaled_breakeven(self) -> None:
        # expected_hits * (p_in - p_hit) * 3600 == 2 * 900 * 3600 = 6_480_000 == 1_800 * 3_600 -> tie rejects explicit
        dec_tie = guard_mod.evaluate_gemini_explicit_cache_gate(
            expected_hits=2,
            base_p_in_micro_usd=1_000,
            base_p_hit_micro_usd=100,
            storage_hr_micro_usd=1_800,
            ttl_seconds=3_600,
            epoch_utc_sec=1_798_761_599,
        )
        self.assertFalse(dec_tie.use_explicit_cache)
        self.assertTrue(dec_tie.cache_bypass)
        self.assertLessEqual(dec_tie.implicit_scaled_cost_3600, dec_tie.explicit_scaled_cost_3600)

        # expected_hits = 3 -> 3 * 900 * 3600 = 9_720_000 > 6_480_000 -> explicit accepted
        dec_win = guard_mod.evaluate_gemini_explicit_cache_gate(
            expected_hits=3,
            base_p_in_micro_usd=1_000,
            base_p_hit_micro_usd=100,
            storage_hr_micro_usd=1_800,
            ttl_seconds=3_600,
            epoch_utc_sec=1_798_761_599,
        )
        self.assertTrue(dec_win.use_explicit_cache)
        self.assertFalse(dec_win.cache_bypass)
        self.assertLess(dec_win.explicit_scaled_cost_3600, dec_win.implicit_scaled_cost_3600)

    def test_11_gemini_jan2027_epoch_1798761600_2x_transition_flag(self) -> None:
        pre = guard_mod.evaluate_gemini_explicit_cache_gate(2, 500, 100, 1_000, 3_600, 1_798_761_599)
        self.assertFalse(pre.jan2027_2x_transition_flag)
        self.assertEqual(pre.tariff_multiplier, 1)
        self.assertEqual(pre.effective_p_in_micro_usd, 500)
        self.assertFalse(pre.use_explicit_cache)

        post = guard_mod.evaluate_gemini_explicit_cache_gate(2, 500, 100, 1_000, 3_600, 1_798_761_600)
        self.assertTrue(post.jan2027_2x_transition_flag)
        self.assertEqual(post.tariff_multiplier, 2)
        self.assertEqual(post.effective_p_in_micro_usd, 1_000)
        self.assertEqual(post.effective_p_hit_micro_usd, 200)
        self.assertTrue(post.use_explicit_cache)

    def test_12_t8_exhausted_free_quota_zero_card_lock_fail_closed_all_providers(self) -> None:
        for provider, tool, exhausted_used in (
            ("openai", "web_search", 0),
            ("anthropic", "web_search", 0),
            ("gemini", "grounding", 500),
            ("deepseek", "web_search", 0),
        ):
            dec = guard_mod.evaluate_builtin_tool_surcharge_gate(provider, tool, exhausted_used, zero_card_lock=True)
            self.assertFalse(dec.allowed)
            self.assertEqual(dec.step_overage_micro_usd, 0)
            self.assertEqual(dec.next_used_today, exhausted_used)
            self.assertEqual(dec.reason_code, "BLOCKED_ZERO_CARD_LOCK_QUOTA_EXHAUSTED")

    def test_13_t9_zero_card_lock_trace_overage_zero_invariant(self) -> None:
        for free_lim in (0, 5, 500):
            for used in (0, 3, 500, 650):
                self.assertEqual(guard_mod.step_overage_micro_usd(used, free_lim, True, 35_000), 0)
                self.assertEqual(guard_mod.trace_overage_micro_usd(used, free_lim, True, 35_000, 25), 0)

    def test_14_t10_builtin_tool_quota_monotonic_acceptance_and_unlocked_surcharge(self) -> None:
        for f1 in range(0, 10):
            for f2 in range(f1, 12):
                for used in range(0, 12):
                    for lock in (True, False):
                        if guard_mod.allow_builtin_tool_call(used, f1, lock):
                            self.assertTrue(guard_mod.allow_builtin_tool_call(used, f2, lock))
        unlocked = guard_mod.evaluate_builtin_tool_surcharge_gate("openai", "web_search", 0, zero_card_lock=False)
        self.assertTrue(unlocked.allowed)
        self.assertEqual(unlocked.step_overage_micro_usd, 10_000)
        self.assertEqual(unlocked.next_used_today, 1)

    def test_15_unknown_provider_or_tool_fails_closed(self) -> None:
        dec = guard_mod.evaluate_builtin_tool_surcharge_gate("unknown_vendor", "magic_search", 0, zero_card_lock=False)
        self.assertFalse(dec.allowed)
        self.assertEqual(dec.step_overage_micro_usd, 0)
        self.assertEqual(dec.reason_code, "UNKNOWN_PROVIDER_OR_BUILTIN_TOOL_FAIL_CLOSED")

    def test_16_deepseek_utc_peak_dual_band_vs_offpeak_5000_bps(self) -> None:
        base_day = 1_764_979_200  # 2025-12-06T00:00:00Z (exact midnight multiple of 86400)
        self.assertEqual(base_day % 86_400, 0)
        cases = [
            (0, False, 5_000, 500),
            (3_599, False, 5_000, 500),
            (3_600, True, 10_000, 1_000),   # 01:00 UTC start peak 1
            (14_399, True, 10_000, 1_000),  # 03:59:59 UTC inside peak 1
            (14_400, False, 5_000, 500),    # 04:00 UTC off-peak gap
            (21_599, False, 5_000, 500),
            (21_600, True, 10_000, 1_000),  # 06:00 UTC start peak 2
            (35_999, True, 10_000, 1_000),  # 09:59:59 UTC inside peak 2
            (36_000, False, 5_000, 500),    # 10:00 UTC off-peak
            (86_399, False, 5_000, 500),
        ]
        for offset, exp_peak, exp_bps, exp_cost in cases:
            ts = base_day + offset
            self.assertEqual(guard_mod.is_deepseek_utc_peak_dual_band(ts), exp_peak)
            self.assertEqual(guard_mod.deepseek_tariff_multiplier_bps(ts), exp_bps)
            self.assertEqual(guard_mod.apply_deepseek_utc_tariff_micro_usd(1_000, ts), exp_cost)

    def test_17_t11_same_monthly_cohort_zero_decision_delay(self) -> None:
        t_prev = 100
        t_next = 128
        for t1 in (101, 110, 127):
            for t2 in range(t1, 129):
                d1 = guard_mod.cohort_decision_day(t_prev, t_next, 28, 14, t1)
                d2 = guard_mod.cohort_decision_day(t_prev, t_next, 28, 14, t2)
                self.assertEqual(d1, d2)
                self.assertEqual(guard_mod.cohort_decision_delay(t_prev, t_next, 28, 14, t1, t2), 0)

    def test_18_t12_t13_silent_reject_misclass_bound_monotone_and_strict_decrease(self) -> None:
        t_prev = 50
        bounds = [
            guard_mod.silent_reject_false_class_bound_bps(5_000, 1_200, t_prev, t)
            for t in range(50, 58)
        ]
        for idx in range(len(bounds) - 1):
            self.assertLessEqual(bounds[idx + 1], bounds[idx])
            if bounds[idx] > 0:
                self.assertLess(bounds[idx + 1], bounds[idx])
        self.assertEqual(bounds[-1], 0)

    def test_19_t15_cohort_boundary_rollover_positive_delay_and_first_monday(self) -> None:
        dec_nov = guard_mod.first_monday_day_of_month(2026, 11)
        dec_dec = guard_mod.first_monday_day_of_month(2026, 12)
        dec_jan = guard_mod.first_monday_day_of_month(2027, 1)
        self.assertEqual((dec_nov, dec_dec, dec_jan), (2, 7, 4))

        delay = guard_mod.cohort_decision_delay(100, 135, 28, 14, 100, 101)
        self.assertEqual(delay, 35)
        self.assertGreater(delay, 0)

    def test_20_facade_guard_integration(self) -> None:
        guard = guard_mod.CacheTtlToolSurchargeGuard(zero_card_lock=True)
        bypass, routed, savings = guard.evaluate_storage_bypass(2_000, 800, 200, 3)
        self.assertFalse(bypass)
        self.assertEqual(routed, 1_400)
        self.assertEqual(savings, 600)

        gem = guard.evaluate_gemini_cache(4, 1_000, 100, 500, 3_600, 1_798_761_600)
        self.assertTrue(gem.jan2027_2x_transition_flag)
        self.assertTrue(gem.use_explicit_cache)

        tool_dec = guard.evaluate_tool_surcharge("gemini", "grounding", 499)
        self.assertTrue(tool_dec.allowed)
        self.assertEqual(tool_dec.step_overage_micro_usd, 0)

        peak, bps, cost = guard.evaluate_deepseek_tariff(2_000, 1_764_979_200 + 7_200)
        self.assertTrue(peak)
        self.assertEqual((bps, cost), (10_000, 2_000))

    def test_21_strict_int64_and_bool_validation(self) -> None:
        with self.assertRaises(TypeError):
            guard_mod.sim_cache_5m_bps(True, 2)  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            guard_mod.sim_uncached_bps(3.5)  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            guard_mod.allow_builtin_tool_call(0, 5, 1)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            guard_mod.sim_cache_1h_bps(-1, 2)
        with self.assertRaises(OverflowError):
            guard_mod.require_int64(1 << 63, "overflow_probe")

    def test_22_zero_ast_assert_and_zero_ascii36_hygiene(self) -> None:
        mod_path = pathlib.Path(inspect.getfile(guard_mod)).resolve()
        test_path = pathlib.Path(__file__).resolve()
        repo_root = test_path.parents[1]
        lean_path = repo_root / "formal" / "DriftWatchCacheTtlToolSurchargeSoundness.lean"

        for py_file in (mod_path, test_path):
            raw = py_file.read_bytes()
            self.assertNotIn(36, raw, f"ASCII-36 found in {py_file}")
            tree = ast.parse(raw.decode("utf-8"), filename=str(py_file))
            assert_nodes = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
            self.assertEqual(len(assert_nodes), 0, f"ast.Assert found in {py_file}")

        if lean_path.exists():
            lean_raw = lean_path.read_bytes()
            self.assertNotIn(36, lean_raw)
            lean_text = lean_raw.decode("utf-8")
            self.assertNotIn("sorry", lean_text.split("-/")[-1])
            self.assertNotIn("decide", lean_text.split("-/")[-1])
            self.assertNotIn("Classical.choice", lean_text.split("-/")[-1])


if __name__ == "__main__":
    unittest.main()
