"""Unit tests for empirical_yield_epigraph_guard (KONU-5 / Drift-Watch)."""

from __future__ import annotations

import inspect
import pickle
import unittest

from drift_watch import empirical_yield_epigraph_guard as mod


class TestEmpiricalYieldEpigraphGuard(unittest.TestCase):
    def test_ru_tail_subgradient_preserves_unit_mass_under_ties(self) -> None:
        # Binary 429 burst scenario where 8% of scenarios hit 1.0 -> 95% VaR ties at 1.0
        tied_losses = [0.0] * 92 + [1.0] * 8
        eta, cvar, weights = mod.compute_ru_tail_subgradient_weights(tied_losses, alpha=0.95)
        self.assertEqual(eta, 1.0)
        self.assertAlmostEqual(cvar, 1.0, places=9)
        self.assertAlmostEqual(sum(weights), 1.0, places=9)
        # Naive strict > eta rule from BLG-C8D4D2EC loses 100% of dual mass (0.0)
        self.assertEqual(mod.compute_naive_strict_tail_mass(tied_losses, alpha=0.95), 0.0)

    def test_kkt_bisection_binds_tightly_and_masks_quarantine(self) -> None:
        scen = []
        for s in range(200):
            burst = 1.0 if s >= 186 else 0.0
            scen.append([
                0.018 + 0.022 * burst + 0.0001 * (s % 7),
                0.024 + 0.038 * burst + 0.0002 * (s % 5),
                0.031 + 0.065 * burst + 0.0001 * (s % 3),
                0.350,
            ])
        q_mask = [False, False, False, True]
        res = mod.solve_epigraph_entropic_cvar_kkt(
            scen, cvar_cap_bps=460.0, requested_tau=0.50, quarantined_mask=q_mask
        )
        self.assertTrue(res["soft_breaches_cap"])
        self.assertTrue(res["cvar_within_cap"])
        self.assertGreater(res["kkt_lambda_cap"], 0.0)
        # Tight complementary slackness (< 0.5 bps vs BLG-C8D4D2EC 4.53 bps coarse-grid gap)
        self.assertLess(res["complementary_slackness_bps"], 0.5)
        self.assertEqual(res["quarantine_leak_bps"], 0.0)
        self.assertEqual(res["weights"][3], 0.0)

    def test_goodhart_ppi_clamps_negative_cov_vendi_and_freezes_plakakes(self) -> None:
        alloc = mod.allocate_empirical_project_budget_bps(mod.ALPLAB_14D_EMPIRICAL_COHORT_20261206)
        ppi = alloc["ppi_goodhart_audit"]
        self.assertLess(ppi["cov_ext_proxy_bps2"], 0.0)
        self.assertTrue(ppi["goodhart_decoupled"])
        self.assertEqual(ppi["proxy_weight"], 0.0)

        rec = alloc["recommended_budget_bps"]
        self.assertEqual(alloc["total_allocated_bps"], 10000)
        self.assertEqual(rec["PLAKAKES_2D_FROZEN"], 0)
        self.assertEqual(rec["OM_ISCI_UNVERIFIED_QUEUE"], 0)
        self.assertGreater(rec["PATROLL_PRIOR_ART"], rec["PURE_VENDI_OPERATOR_CHURN"])
        self.assertGreater(rec["HAT1_ERDOS_OEIS_PALOMAR"], rec["PURE_VENDI_OPERATOR_CHURN"])
        self.assertGreater(rec["HAT3_PROOFGATE_DRIFTWATCH_WHEELCAP"], rec["ALPESS_INTERNAL_DRAFTS"])
        # Pure Vendi churn reduced sharply below its 784 bps (7.84%) historical burn
        self.assertLess(rec["PURE_VENDI_OPERATOR_CHURN"], 150)

    def test_litellm_49793_http200_unparsable_not_retryable_500_and_keeps_usage(self) -> None:
        html_res = mod.classify_unparsable_chat_http_response(200, "<html>gateway</html>")
        self.assertFalse(html_res.ok)
        self.assertEqual(html_res.upstream_status_code, 200)
        self.assertEqual(html_res.effective_status_code, 200)
        self.assertFalse(html_res.is_retryable_server_error)
        self.assertEqual(html_res.error_kind, "UNPARSABLE_NON_JSON_2XX")

        partial_json = mod.classify_unparsable_chat_http_response(
            200,
            {"id": "cmpl-1", "usage": {"prompt_tokens": 500, "completion_tokens": 50, "total_tokens": 550}},
            prompt_rate_micro_usd_per_1k=2000,
            completion_rate_micro_usd_per_1k=10000,
        )
        self.assertFalse(partial_json.ok)
        self.assertEqual(partial_json.effective_status_code, 200)
        self.assertFalse(partial_json.is_retryable_server_error)
        self.assertEqual(partial_json.preserved_usage.total_tokens, 550)
        self.assertEqual(partial_json.preserved_usage.billed_micro_usd, 1500)

        real_502 = mod.classify_unparsable_chat_http_response(502, "Bad Gateway")
        self.assertTrue(real_502.is_retryable_server_error)
        self.assertEqual(real_502.effective_status_code, 502)

    def test_pydantic_ai_13526_decision_handoff_pickle_and_fallback_cost_limit(self) -> None:
        err = mod.BilledDecisionHandOffError(
            "decision-router", "sql_route", 0.35, 0.75, mod.UsageTokenRecord(300, 15, 315, 1200)
        )
        unpickled = pickle.loads(pickle.dumps(err))
        self.assertEqual(unpickled.usage.total_tokens, 315)
        self.assertEqual(unpickled.usage.billed_micro_usd, 1200)

        agg = mod.accumulate_fallback_handoff_usage(
            [unpickled],
            mod.UsageTokenRecord(700, 200, 900, 4200),
            cost_limit_micro_usd=5000,
        )
        self.assertEqual(agg["combined_usage"].total_tokens, 1215)
        self.assertEqual(agg["combined_usage"].billed_micro_usd, 5400)
        self.assertFalse(agg["within_cost_limit"])
        self.assertTrue(agg["naive_leaked_budget_bypass"])

    def test_zero_ascii36_hygiene(self) -> None:
        src = inspect.getsource(mod)
        self.assertNotIn(chr(36), src)


if __name__ == "__main__":
    unittest.main()
