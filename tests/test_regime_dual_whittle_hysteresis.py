# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit & property tests for Regime-Adaptive Dual-Whittle Hysteresis & Serverless Obs Guards."""

from __future__ import annotations

import ast
import inspect
from pathlib import Path
import sys
import unittest

try:
    from drift_watch.regime_dual_whittle_hysteresis import (
        SchmittRegimeHysteresis,
        _CumulativeSurvivalCache,
        compute_radw_whittle_index,
        default_ee7be5_radw_specs,
        evaluate_axiom_query_ingest_asymmetry,
        evaluate_grafana_cardinality_explosion,
        evaluate_honeycomb_span_fanout,
        evaluate_langfuse_unit_fanout,
        evaluate_neon_nov2026_account_cap,
        evaluate_sentry_developer_cliff,
        run_radw_crn_ablation,
        serverless_obs_dual_whittle_gate_bps,
        simulate_radw_vs_naive_whittle,
    )
except ImportError:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from regime_dual_whittle_hysteresis import (  # type: ignore
        SchmittRegimeHysteresis,
        _CumulativeSurvivalCache,
        compute_radw_whittle_index,
        default_ee7be5_radw_specs,
        evaluate_axiom_query_ingest_asymmetry,
        evaluate_grafana_cardinality_explosion,
        evaluate_honeycomb_span_fanout,
        evaluate_langfuse_unit_fanout,
        evaluate_neon_nov2026_account_cap,
        evaluate_sentry_developer_cliff,
        run_radw_crn_ablation,
        serverless_obs_dual_whittle_gate_bps,
        simulate_radw_vs_naive_whittle,
    )


class TestRegimeDualWhittleHysteresis(unittest.TestCase):
    def test_pure_ast_gate_zero_co_names_and_opsec(self) -> None:
        self.assertEqual(serverless_obs_dual_whittle_gate_bps.__code__.co_names, ())
        src = inspect.getsource(serverless_obs_dual_whittle_gate_bps)
        self.assertNotIn(chr(36), src)
        tree = ast.parse(src)
        forbidden = (
            ast.Call,
            ast.Attribute,
            ast.Subscript,
            ast.For,
            ast.While,
            ast.Div,
            ast.FloorDiv,
            ast.Mod,
        )
        for node in ast.walk(tree):
            self.assertFalse(isinstance(node, forbidden), f"Forbidden AST node: {type(node)}")

    def test_gate_supermodularity_and_fail_closed_codes(self) -> None:
        self.assertEqual(serverless_obs_dual_whittle_gate_bps(True, 5, 5, 1, 0), -35000)
        self.assertEqual(serverless_obs_dual_whittle_gate_bps(11, 5, 5, 1, 0), -31000)
        self.assertEqual(serverless_obs_dual_whittle_gate_bps(5, 5, 5, 0, 0), -29000)
        self.assertEqual(serverless_obs_dual_whittle_gate_bps(5, 5, 1, 1, 0), -28000)
        self.assertEqual(serverless_obs_dual_whittle_gate_bps(5, 5, 5, 1, 3), -27000)
        d01 = (
            serverless_obs_dual_whittle_gate_bps(4, 5, 5, 1, 0)
            - serverless_obs_dual_whittle_gate_bps(4, 4, 5, 1, 0)
            - serverless_obs_dual_whittle_gate_bps(3, 5, 5, 1, 0)
            + serverless_obs_dual_whittle_gate_bps(3, 4, 5, 1, 0)
        )
        d12 = (
            serverless_obs_dual_whittle_gate_bps(3, 5, 6, 1, 0)
            - serverless_obs_dual_whittle_gate_bps(3, 5, 5, 1, 0)
            - serverless_obs_dual_whittle_gate_bps(3, 4, 6, 1, 0)
            + serverless_obs_dual_whittle_gate_bps(3, 4, 5, 1, 0)
        )
        d02 = (
            serverless_obs_dual_whittle_gate_bps(4, 4, 6, 1, 0)
            - serverless_obs_dual_whittle_gate_bps(4, 4, 5, 1, 0)
            - serverless_obs_dual_whittle_gate_bps(3, 4, 6, 1, 0)
            + serverless_obs_dual_whittle_gate_bps(3, 4, 5, 1, 0)
        )
        self.assertEqual((d01, d12, d02), (14, 12, 10))

    def test_six_serverless_data_and_obs_cliff_guards(self) -> None:
        neon_trap = evaluate_neon_nov2026_account_cap(50, 512, 40000)
        self.assertFalse(neon_trap["admitted"])
        self.assertEqual(neon_trap["effective_account_cap_mib"], 20480)
        self.assertEqual(neon_trap["reason"], "ACCOUNT_20GIB_WRITE_LOCK_CLIFF")

        neon_ok = evaluate_neon_nov2026_account_cap(16, 1024, 75000)
        self.assertTrue(neon_ok["admitted"])

        lf_trap = evaluate_langfuse_unit_fanout(4000, 10, 2)
        self.assertEqual(lf_trap["units_per_trace"], 13)
        self.assertEqual(lf_trap["billable_units"], 52000)
        self.assertFalse(lf_trap["admitted_hobby_lock80"])
        self.assertEqual(lf_trap["route"], "SELF_HOST_MIT_LANGFUSE_ZERO_USD")
        self.assertEqual(lf_trap["max_lock80_traces"], 3076)

        hc_trap = evaluate_honeycomb_span_fanout(1000000, 25)
        self.assertFalse(hc_trap["admitted_lock80"])
        self.assertEqual(hc_trap["avoided_pro_floor_micro_usd"], 150000000)

        ax_trap = evaluate_axiom_query_ingest_asymmetry(20480, 20480, 2000, 1200)
        self.assertTrue(ax_trap["ingest_lock80_ok"])
        self.assertFalse(ax_trap["query_lock80_ok"])
        self.assertEqual(ax_trap["bottleneck"], "QUERY_GB_HOURS_CLIFF")

        gf_trap = evaluate_grafana_cardinality_explosion(25, [10, 8, 6])
        self.assertEqual(gf_trap["active_series"], 12000)
        self.assertFalse(gf_trap["admitted_lock80"])
        self.assertTrue(gf_trap["exceeds_free_10k"])

        sn_trap = evaluate_sentry_developer_cliff(3000, 20, mid_cycle_business_upgrade=True)
        self.assertFalse(sn_trap["admitted"])
        self.assertTrue(sn_trap["retroactive_repricing_blocked"])

    def test_schmitt_hysteresis_deadband_zero_chattering(self) -> None:
        hyst = SchmittRegimeHysteresis(theta_low_bps=300, theta_high_bps=700)
        jitter = [490, 510] * 30
        for val in jitter:
            hyst.step_bps(val)
        self.assertEqual(hyst.regime_flips, 0)
        self.assertFalse(hyst.guarded)
        hyst.step_bps(720)
        self.assertTrue(hyst.guarded)
        for val in jitter:
            hyst.step_bps(val)
        self.assertEqual(hyst.regime_flips, 1)
        self.assertTrue(hyst.guarded)
        hyst.step_bps(280)
        self.assertFalse(hyst.guarded)
        self.assertEqual(hyst.regime_flips, 2)

    def test_radw_index_monotone_and_negative_at_zero_age(self) -> None:
        spec = default_ee7be5_radw_specs(3.0)[0]
        cache = _CumulativeSurvivalCache(spec, 1.0 / 12.0)
        idx0 = compute_radw_whittle_index(cache, 0, 0.12, 18, c429_usd=0.0)
        self.assertLess(idx0, 0.0)
        vals = [compute_radw_whittle_index(cache, m, 0.12, 18, c429_usd=2.0) for m in range(25)]
        for i in range(len(vals) - 1):
            self.assertLessEqual(vals[i], vals[i + 1] + 1e-9)

    def test_blg_aa095f8d_zero429_parity_and_regime4_reversal(self) -> None:
        r1 = simulate_radw_vs_naive_whittle(default_ee7be5_radw_specs(2.5), 6.0, outage_prob=0.0, seed=101)
        r3 = simulate_radw_vs_naive_whittle(default_ee7be5_radw_specs(-1.0), 6.0, outage_prob=0.0, seed=103)
        self.assertEqual(r1["radw_hysteresis"]["captured_usd_day"], r1["naive_whittle_rmab"]["captured_usd_day"])
        self.assertEqual(r3["radw_hysteresis"]["captured_usd_day"], 4549.5)

        r4 = simulate_radw_vs_naive_whittle(
            default_ee7be5_radw_specs(3.0),
            quota_h=8.0,
            outage_prob=0.12,
            outage_dur_h=1.5,
            c429_usd=0.0,
            seed=104,
        )
        self.assertEqual(r4["naive_whittle_rmab"]["captured_usd_day"], 3524.25)
        self.assertGreater(r4["radw_hysteresis"]["captured_usd_day"], 3609.00)
        self.assertGreaterEqual(r4["radw_vs_naive_pct"], 5.0)

    def test_crn_multi_seed_net_surplus_dominance(self) -> None:
        crn = run_radw_crn_ablation(seeds=25)
        self.assertGreater(crn["radw_mean_net_surplus_usd_day"], crn["naive_mean_net_surplus_usd_day"])
        self.assertLess(crn["radw_mean_429"], crn["naive_mean_429"])
        self.assertGreaterEqual(crn["radw_seed_wins"], 23)


if __name__ == "__main__":
    unittest.main()
