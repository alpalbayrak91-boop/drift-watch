# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for drift_watch.multiclock_cliff_martingale_guard."""

from __future__ import annotations

from fractions import Fraction
import pathlib
import unittest

from drift_watch.multiclock_cliff_martingale_guard import (
    BREAKER_STATE_CLOSED,
    BREAKER_STATE_OPEN,
    CLIFF_MODE_RETROACTIVE_FIRST_CENT,
    CLIFF_MODE_STEP_SUBSCRIPTION_JUMP,
    CLIFF_MODE_UNBOUNDED_OVERAGE,
    CLOCK_LOCKOUT_SINGLE_REQ_TPM,
    RESPONSE_HARD_QUARANTINE_AUTH,
    RESPONSE_HARD_QUARANTINE_BILLING,
    RESPONSE_HARD_QUARANTINE_DEPRECATED,
    RESPONSE_OK,
    RESPONSE_TRANSIENT_RATE_LIMIT,
    VilleRateLimitCircuitBreaker,
    classify_upstream_response,
    compute_effective_daily_capacity,
    evaluate_billing_cliff,
    parse_reset_header_seconds,
    verify_module_source_hygiene,
)


class TestMulticlockCliffMartingaleGuard(unittest.TestCase):
    def test_01_healthy_http200_response(self) -> None:
        res = classify_upstream_response(200, {"content-type": "application/json"}, '{"id":"cmpl-1","choices":[]}')
        self.assertEqual(res.category, RESPONSE_OK)
        self.assertTrue(res.is_ok)
        self.assertFalse(res.quarantine)
        self.assertFalse(res.is_silent_http200_error)

    def test_02_silent_http200_embedded_429_json(self) -> None:
        body = '{"error": {"code": 429, "message": "Rate limit exceeded: free-models-per-day", "metadata": {"headers": {"X-RateLimit-Reset": "1797000060000"}}}}'
        res = classify_upstream_response(200, {}, body, now_epoch_sec=1797000000.0)
        self.assertEqual(res.category, RESPONSE_TRANSIENT_RATE_LIMIT)
        self.assertTrue(res.is_silent_http200_error)
        self.assertEqual(res.effective_status, 429)
        self.assertTrue(res.should_retry)
        self.assertFalse(res.quarantine)
        self.assertAlmostEqual(res.retry_after_sec or 0.0, 60.0, places=3)

    def test_03_silent_http200_embedded_429_sse_stream(self) -> None:
        sse = 'data: {"id":"1","choices":[{"delta":{"content":"hi"}}]}\ndata: {"error":{"code":429,"message":"Too Many Requests"}}\ndata: [DONE]\n'
        res = classify_upstream_response(200, {"retry-after": "15"}, sse)
        self.assertEqual(res.category, RESPONSE_TRANSIENT_RATE_LIMIT)
        self.assertTrue(res.is_silent_http200_error)
        self.assertEqual(res.retry_after_sec, 15.0)

    def test_04_http402_and_code2314_billing_quarantine(self) -> None:
        res = classify_upstream_response(402, {}, '{"code": "2314", "message": "Billing required for tier"}')
        self.assertEqual(res.category, RESPONSE_HARD_QUARANTINE_BILLING)
        self.assertTrue(res.quarantine)
        self.assertFalse(res.should_retry)
        self.assertEqual(res.provider_error_code, "2314")

    def test_05_silent_http200_embedded_billing_wall(self) -> None:
        res = classify_upstream_response(200, {}, '{"error": {"code": "insufficient_credits", "message": "Account has negative balance"}}')
        self.assertEqual(res.category, RESPONSE_HARD_QUARANTINE_BILLING)
        self.assertTrue(res.is_silent_http200_error)
        self.assertEqual(res.effective_status, 402)
        self.assertTrue(res.quarantine)

    def test_06_http410_and_model_decommissioned_quarantine(self) -> None:
        res_410 = classify_upstream_response(410, {}, '{"error": "Endpoint retired"}')
        self.assertEqual(res_410.category, RESPONSE_HARD_QUARANTINE_DEPRECATED)
        self.assertTrue(res_410.quarantine)
        self.assertFalse(res_410.should_retry)

        res_emb = classify_upstream_response(400, {}, '{"error": {"code": "model_decommissioned", "message": "Model has been retired"}}')
        self.assertEqual(res_emb.category, RESPONSE_HARD_QUARANTINE_DEPRECATED)
        self.assertTrue(res_emb.quarantine)

    def test_07_cloudflare_3036_neuron_exhaustion_429(self) -> None:
        body = '{"success": false, "errors": [{"code": 3036, "message": "Daily free allocation of 10,000 neurons used"}]}'
        res = classify_upstream_response(429, {"retry-after": "3600"}, body)
        self.assertEqual(res.category, RESPONSE_TRANSIENT_RATE_LIMIT)
        self.assertTrue(res.should_retry)
        self.assertFalse(res.quarantine)
        self.assertEqual(res.provider_error_code, "3036")
        self.assertEqual(res.retry_after_sec, 3600.0)

    def test_08_go_duration_and_epoch_reset_header_parsing(self) -> None:
        self.assertAlmostEqual(parse_reset_header_seconds("1m30.5s") or 0.0, 90.5, places=3)
        self.assertAlmostEqual(parse_reset_header_seconds("250ms") or 0.0, 0.25, places=4)
        self.assertAlmostEqual(parse_reset_header_seconds("1797000120", now_epoch_sec=1797000000.0) or 0.0, 120.0, places=3)

    def test_09_http401_403_auth_quarantine(self) -> None:
        res = classify_upstream_response(403, {}, '{"error": {"message": "API key disabled"}}')
        self.assertEqual(res.category, RESPONSE_HARD_QUARANTINE_AUTH)
        self.assertTrue(res.quarantine)
        self.assertFalse(res.should_retry)

    def test_10_single_request_tpm_lockout_despite_high_rpd(self) -> None:
        cap = compute_effective_daily_capacity(rpd=1_000, rpm=30, tpd=200_000, tpm=8_000, tokens_per_request=8_001)
        self.assertEqual(cap.effective_daily_requests, 0)
        self.assertTrue(cap.is_locked_out)
        self.assertEqual(cap.limiting_clock, CLOCK_LOCKOUT_SINGLE_REQ_TPM)

    def test_11_four_clock_tpd_bottleneck_over_rpd(self) -> None:
        cap = compute_effective_daily_capacity(rpd=1_000, rpm=30, tpd=200_000, tpm=8_000, tokens_per_request=5_000)
        self.assertEqual(cap.effective_daily_requests, 40)
        self.assertEqual(cap.limiting_clock, "TPD")
        self.assertFalse(cap.is_locked_out)

    def test_12_neuron_metered_heavy_vs_light_model_divergence(self) -> None:
        heavy_70b = compute_effective_daily_capacity(
            daily_neurons=10_000,
            neurons_per_1m_in=26_668,
            neurons_per_1m_out=204_805,
            in_tokens=4_096,
            out_tokens=1_024,
        )
        self.assertEqual(heavy_70b.neurons_per_request, 319)
        self.assertEqual(heavy_70b.effective_daily_requests, 31)
        self.assertLess(heavy_70b.effective_daily_requests, 50)

        light_8b = compute_effective_daily_capacity(
            daily_neurons=10_000,
            neurons_per_1m_in=4_119,
            neurons_per_1m_out=34_868,
            in_tokens=1_000,
            out_tokens=500,
        )
        self.assertEqual(light_8b.neurons_per_request, 22)
        self.assertEqual(light_8b.effective_daily_requests, 454)
        self.assertGreater(light_8b.effective_daily_requests, 450)

        bge_rerank = compute_effective_daily_capacity(
            daily_neurons=10_000,
            neurons_per_1m_in=283,
            neurons_per_1m_out=0,
            in_tokens=10_000,
            out_tokens=0,
        )
        self.assertEqual(bge_rerank.neurons_per_request, 3)
        self.assertEqual(bge_rerank.effective_daily_requests, 3_333)

    def test_13_retroactive_first_cent_billing_cliff(self) -> None:
        safe = evaluate_billing_cliff(
            CLIFF_MODE_RETROACTIVE_FIRST_CENT,
            current_usage=350,
            delta_usage=50,
            waiver_threshold_cents=500,
            safety_margin_bps=8_000,
        )
        self.assertTrue(safe.admitted)
        self.assertEqual(safe.bill_after_cents, 0)

        cliff = evaluate_billing_cliff(
            CLIFF_MODE_RETROACTIVE_FIRST_CENT,
            current_usage=500,
            delta_usage=1,
            waiver_threshold_cents=500,
            safety_margin_bps=10_000,
        )
        self.assertFalse(cliff.admitted)
        self.assertTrue(cliff.cliff_triggered)
        self.assertEqual(cliff.bill_before_cents, 0)
        self.assertEqual(cliff.bill_after_cents, 501)
        self.assertEqual(cliff.marginal_cost_cents, 501)

    def test_14_step_subscription_jump_cliff(self) -> None:
        ok_two = evaluate_billing_cliff(
            CLIFF_MODE_STEP_SUBSCRIPTION_JUMP,
            current_usage=1,
            delta_usage=1,
            max_free_units=2,
            base_plan_fee_cents=2_500,
            extra_unit_fee_cents=1_000,
        )
        self.assertTrue(ok_two.admitted)
        self.assertEqual(ok_two.bill_after_cents, 0)

        jump_three = evaluate_billing_cliff(
            CLIFF_MODE_STEP_SUBSCRIPTION_JUMP,
            current_usage=2,
            delta_usage=1,
            max_free_units=2,
            base_plan_fee_cents=2_500,
            extra_unit_fee_cents=1_000,
        )
        self.assertFalse(jump_three.admitted)
        self.assertTrue(jump_three.cliff_triggered)
        self.assertEqual(jump_three.bill_after_cents, 3_500)
        self.assertEqual(jump_three.marginal_cost_cents, 3_500)

    def test_15_unbounded_overage_warning_and_preventive_cutoff(self) -> None:
        dec = evaluate_billing_cliff(
            CLIFF_MODE_UNBOUNDED_OVERAGE,
            current_usage=750,
            delta_usage=100,
            soft_budget_cents=1_000,
            hard_spend_cap_cents=None,
            safety_margin_bps=8_000,
        )
        self.assertFalse(dec.admitted)
        self.assertTrue(dec.unbounded_warning)
        self.assertEqual(dec.preventive_cutoff_limit, 800)

    def test_16_ville_martingale_exact_expectation_conservation_under_h0(self) -> None:
        p0 = Fraction(1, 10)
        lam = Fraction(5, 1)
        cb_fail = VilleRateLimitCircuitBreaker(p0=p0, alpha=Fraction(1, 20), lam=lam)
        cb_ok = VilleRateLimitCircuitBreaker(p0=p0, alpha=Fraction(1, 20), lam=lam)
        w1 = cb_fail.observe(1).wealth
        w0 = cb_ok.observe(0).wealth
        expected_w = p0 * w1 + (Fraction(1, 1) - p0) * w0
        self.assertEqual(expected_w, Fraction(1, 1))
        self.assertGreaterEqual(w1, Fraction(0, 1))
        self.assertGreaterEqual(w0, Fraction(0, 1))

    def test_17_ville_martingale_nonnegative_boundary_lam_inv_p0(self) -> None:
        p0 = Fraction(1, 5)
        cb = VilleRateLimitCircuitBreaker(p0=p0, alpha=Fraction(1, 20), lam=Fraction(5, 1))
        step = cb.observe(0)
        self.assertEqual(step.wealth, Fraction(0, 1))
        self.assertEqual(step.state, BREAKER_STATE_CLOSED)

    def test_18_ville_martingale_trips_under_sustained_429_burst_and_latches(self) -> None:
        cb = VilleRateLimitCircuitBreaker(p0=Fraction(1, 20), alpha=Fraction(1, 20), lam=Fraction(4, 1))
        for _ in range(3):
            snap = cb.observe(1)
        self.assertTrue(snap.tripped)
        self.assertEqual(cb.state, BREAKER_STATE_OPEN)
        self.assertGreaterEqual(cb.wealth, Fraction(20, 1))
        after_ok = cb.observe(0)
        self.assertTrue(after_ok.tripped)
        self.assertEqual(cb.state, BREAKER_STATE_OPEN)
        cb.reset()
        self.assertFalse(cb.tripped)
        self.assertEqual(cb.wealth, Fraction(1, 1))

    def test_19_bool_rejection_on_strict_int_inputs(self) -> None:
        with self.assertRaises(TypeError):
            classify_upstream_response(True)  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            compute_effective_daily_capacity(rpd=True, tokens_per_request=100)  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            evaluate_billing_cliff(CLIFF_MODE_RETROACTIVE_FIRST_CENT, True, 1)  # type: ignore[arg-type]

    def test_20_invalid_martingale_parameters_raise_value_error(self) -> None:
        with self.assertRaises(ValueError):
            VilleRateLimitCircuitBreaker(p0=Fraction(0, 1))
        with self.assertRaises(ValueError):
            VilleRateLimitCircuitBreaker(p0=Fraction(1, 5), lam=Fraction(6, 1))
        with self.assertRaises(ValueError):
            VilleRateLimitCircuitBreaker(alpha=Fraction(1, 1))

    def test_21_zero_assert_and_zero_ascii36_self_hygiene(self) -> None:
        mod_file = pathlib.Path(__file__).resolve().parent.parent / "src" / "drift_watch" / "multiclock_cliff_martingale_guard.py"
        test_file = pathlib.Path(__file__).resolve()
        for path in (mod_file, test_file):
            rep = verify_module_source_hygiene(path.read_text(encoding="utf-8"))
            self.assertTrue(rep.is_clean, f"Hygiene failure in {path.name}: {rep}")
            self.assertEqual(rep.assert_node_count, 0)
            self.assertEqual(rep.ascii_36_byte_count, 0)


if __name__ == "__main__":
    unittest.main()
