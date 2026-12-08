# SPDX-License-Identifier: Apache-2.0
"""Unit tests for drift_watch.fcac_dual_shadow_governance_guard."""

from __future__ import annotations

import ast
import pathlib
import unittest

from drift_watch.fcac_dual_shadow_governance_guard import (
    DualShadowArmSpec,
    clamped_compliant_surplus_bps,
    evaluate_hazard_attenuated_index_bps,
    fcac_dual_shadow_index_bps,
    is_arm_dispatch_eligible,
    provenance_gate_compliant,
    run_crn_dual_shadow_ablation,
    solve_fluid_dual_upper_bound_bps,
    weibull_rate_limit_hazard,
)


class TestFcacDualShadowGovernanceGuard(unittest.TestCase):
    def test_zero_assert_and_zero_currency_glyph(self) -> None:
        src_path = (
            pathlib.Path(__file__).resolve().parents[1]
            / "src"
            / "drift_watch"
            / "fcac_dual_shadow_governance_guard.py"
        )
        raw = src_path.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), raw)
        tree = ast.parse(raw)
        self.assertEqual([n for n in ast.walk(tree) if isinstance(n, ast.Assert)], [])

    def test_three_factor_provenance_gate(self) -> None:
        self.assertFalse(provenance_gate_compliant(False, False, True, False))
        self.assertFalse(provenance_gate_compliant(True, True, False, False))
        self.assertFalse(provenance_gate_compliant(True, True, True, True))
        self.assertTrue(provenance_gate_compliant(True, True, True, False))
        self.assertTrue(provenance_gate_compliant(True, False, False, False))

    def test_negative_gross_clamping_and_ineligible_strict_negativity(self) -> None:
        neg_arm = DualShadowArmSpec("neg", -500, 2, 1, deadline_step=5)
        self.assertEqual(clamped_compliant_surplus_bps(neg_arm, 1), 0)

        susp_arm = DualShadowArmSpec("susp", 9000, 2, 1, deadline_step=5, circuit_suspended=True)
        self.assertFalse(is_arm_dispatch_eligible(susp_arm, 1))
        self.assertLess(
            fcac_dual_shadow_index_bps(
                susp_arm, 1, urgency_bonus_bps=5000, lambda_quota_bps=0, lambda_operator_bps=0
            ),
            0,
        )

        frz_arm = DualShadowArmSpec("frz", 4000, 1, 1, deadline_step=10, freeze_active=True, freeze_step=3)
        self.assertTrue(is_arm_dispatch_eligible(frz_arm, 3))
        self.assertFalse(is_arm_dispatch_eligible(frz_arm, 4))
        self.assertLess(
            evaluate_hazard_attenuated_index_bps(
                frz_arm, 4, available_quota_units=5.0, lambda_quota_bps=10, lambda_operator_bps=10
            ),
            0.0,
        )

    def test_shadow_price_antitonicity_and_weibull_monotone(self) -> None:
        arm = DualShadowArmSpec("ok", 5000, 3, 2, deadline_step=6)
        idx_low = fcac_dual_shadow_index_bps(
            arm, 1, urgency_bonus_bps=200, lambda_quota_bps=50, lambda_operator_bps=100
        )
        idx_high_q = fcac_dual_shadow_index_bps(
            arm, 1, urgency_bonus_bps=200, lambda_quota_bps=150, lambda_operator_bps=100
        )
        idx_high_o = fcac_dual_shadow_index_bps(
            arm, 1, urgency_bonus_bps=200, lambda_quota_bps=50, lambda_operator_bps=250
        )
        self.assertLessEqual(idx_high_q, idx_low)
        self.assertLessEqual(idx_high_o, idx_low)
        self.assertEqual(weibull_rate_limit_hazard(0.0), 0.0)
        self.assertLess(weibull_rate_limit_hazard(0.5), weibull_rate_limit_hazard(1.2))

    def test_crn_ablation_and_fluid_upper_bound(self) -> None:
        res = run_crn_dual_shadow_ablation(n_seeds=200)
        self.assertLessEqual(res["dual_guard_mean_bps"], res["fluid_upper_bound_bps"] + 1e-6)
        self.assertGreater(res["dual_guard_mean_bps"], res["naive_unguarded_mean_bps"])
        self.assertEqual(res["dual_guard_suspended_leaks"], 0)
        self.assertGreater(res["naive_suspended_leaks"], 0)
        ub = solve_fluid_dual_upper_bound_bps(
            [DualShadowArmSpec("a", 4000, 2, 2, deadline_step=5)],
            total_quota_budget=4,
            total_operator_budget=4,
        )
        self.assertGreaterEqual(ub.upper_bound_bps, 4000.0)


if __name__ == "__main__":
    unittest.main()
