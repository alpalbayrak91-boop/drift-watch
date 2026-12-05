# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit and property tests for frontier_context_tokenizer_cliff_guard (FC01..FC12)."""

from __future__ import annotations

from pathlib import Path
import random
import sys
import unittest

try:
    from drift_watch.frontier_context_tokenizer_cliff_guard import (
        ANTHROPIC_HAIKU_55_CLIFF_TOKENS,
        OPENAI_LONG_CONTEXT_CLIFF_TOKENS,
        OPENAI_ULTRAFAST_6X_EPOCH_UTC,
        ceil_nano_to_micro_usd,
        classify_anthropic_spend_or_rate_error,
        detect_crawler_tarpit_response,
        estimate_claude47_inflated_tokens,
        evaluate_anthropic_frontier_call,
        evaluate_openai_frontier_call,
        frontier_context_cliff_gate_bps,
        run_crn500_frontier_cliff_ablation,
    )
except ImportError:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from frontier_context_tokenizer_cliff_guard import (  # type: ignore[no-redef]
        ANTHROPIC_HAIKU_55_CLIFF_TOKENS,
        OPENAI_LONG_CONTEXT_CLIFF_TOKENS,
        OPENAI_ULTRAFAST_6X_EPOCH_UTC,
        ceil_nano_to_micro_usd,
        classify_anthropic_spend_or_rate_error,
        detect_crawler_tarpit_response,
        estimate_claude47_inflated_tokens,
        evaluate_anthropic_frontier_call,
        evaluate_openai_frontier_call,
        frontier_context_cliff_gate_bps,
        run_crn500_frontier_cliff_ablation,
    )


class FrontierContextTokenizerCliffGuardTests(unittest.TestCase):
    def test_fc01_haiku55_above_100k_exact_5x_across_all_buckets(self) -> None:
        short = evaluate_anthropic_frontier_call(
            model_id="claude-haiku-5.5",
            uncached_in=40_000,
            cache_write_5m=20_000,
            cache_write_1h=10_000,
            cache_read=25_000,
            tool_overhead_tokens=5_000,
            max_output_tokens=2_000,
            zero_cash_strict=False,
        )
        self.assertEqual(short.prompt_length_tokens, 100_000)
        self.assertFalse(short.cliff_triggered)
        # Double every token bucket so prompt_length = 200,000 > 100,000 -> 2x tokens * 5x rate = 10x
        long_2x = evaluate_anthropic_frontier_call(
            model_id="claude-haiku-5.5",
            uncached_in=80_000,
            cache_write_5m=40_000,
            cache_write_1h=20_000,
            cache_read=50_000,
            tool_overhead_tokens=10_000,
            max_output_tokens=4_000,
            zero_cash_strict=False,
        )
        self.assertTrue(long_2x.cliff_triggered)
        self.assertEqual(long_2x.estimated_micro_usd, 10 * short.estimated_micro_usd)

    def test_fc02_cache_read_decouples_itpm_from_100k_billing_cliff(self) -> None:
        res = evaluate_anthropic_frontier_call(
            model_id="claude-haiku-5.5",
            uncached_in=5_000,
            cache_read=96_000,
            max_output_tokens=1_000,
            itpm_remaining=10_000,
            zero_cash_strict=False,
        )
        self.assertTrue(res.allowed)
        self.assertEqual(res.itpm_counted_tokens, 5_000)
        self.assertEqual(res.prompt_length_tokens, 101_000)
        self.assertTrue(res.cliff_triggered)
        # 5x rates: 5000*0.50 + 96000*0.05 + 1000*2.50 USD / 1M = 2500 + 4800 + 2500 = 9800 micro-USD
        self.assertEqual(res.estimated_micro_usd, 9_800)

    def test_fc03_claude47_tokenizer_inflation_and_browser_toolset(self) -> None:
        inflated_plain = estimate_claude47_inflated_tokens(76_924)
        self.assertGreater(inflated_plain, ANTHROPIC_HAIKU_55_CLIFF_TOKENS)
        inflated_browser = estimate_claude47_inflated_tokens(
            71_527,
            uses_tools=True,
            tool_choice="any",
            builtin_tools=("browser_toolset_20260801",),
        )
        self.assertGreater(inflated_browser, ANTHROPIC_HAIKU_55_CLIFF_TOKENS)

    def test_fc04_sonnet_flat_1m_and_inference_geo_us_rules(self) -> None:
        pre46 = evaluate_anthropic_frontier_call(
            model_id="claude-haiku-4.5",
            uncached_in=10_000,
            inference_geo="us",
            zero_cash_strict=False,
        )
        self.assertFalse(pre46.allowed)
        self.assertEqual(pre46.http_status, 400)
        self.assertEqual(pre46.committed_micro_usd, 0)

        sonnet_global = evaluate_anthropic_frontier_call(
            model_id="claude-sonnet-5.5",
            uncached_in=500_000,
            max_output_tokens=10_000,
            inference_geo="global",
            zero_cash_strict=False,
        )
        sonnet_us = evaluate_anthropic_frontier_call(
            model_id="claude-sonnet-5.5",
            uncached_in=500_000,
            max_output_tokens=10_000,
            inference_geo="us",
            zero_cash_strict=False,
        )
        self.assertFalse(sonnet_global.cliff_triggered)
        self.assertEqual(10 * sonnet_us.estimated_micro_usd, 11 * sonnet_global.estimated_micro_usd)

    def test_fc05_managed_agents_session_billing_and_batch_exclusion(self) -> None:
        batch_ma = evaluate_anthropic_frontier_call(
            model_id="claude-sonnet-5.5",
            uncached_in=1_000,
            mode="batch",
            managed_agent_phase="running",
            managed_agent_hours=2,
            zero_cash_strict=False,
        )
        self.assertFalse(batch_ma.allowed)
        self.assertEqual(batch_ma.http_status, 400)

        idle_ma = evaluate_anthropic_frontier_call(
            model_id="claude-sonnet-5.5",
            uncached_in=0,
            max_output_tokens=0,
            managed_agent_phase="idle",
            managed_agent_hours=5,
            zero_cash_strict=False,
        )
        running_ma = evaluate_anthropic_frontier_call(
            model_id="claude-sonnet-5.5",
            uncached_in=0,
            max_output_tokens=0,
            managed_agent_phase="running",
            managed_agent_hours=3,
            zero_cash_strict=False,
        )
        self.assertEqual(idle_ma.estimated_micro_usd, 0)
        self.assertEqual(running_ma.estimated_micro_usd, 240_000)

    def test_fc06_anthropic_spend_cap_tristate_classifier(self) -> None:
        org_cap = classify_anthropic_spend_or_rate_error(
            429, "rate_limit_error", "enforced_spend_limit_reached", "Enforced monthly spend limit"
        )
        ws_cap = classify_anthropic_spend_or_rate_error(
            400,
            "invalid_request_error",
            "",
            "You have reached your specified workspace API usage limits.",
        )
        transient = classify_anthropic_spend_or_rate_error(
            429, "rate_limit_error", "", "Number of request tokens has exceeded your ITPM rate limit"
        )
        self.assertEqual(org_cap.classification, "ORG_MONTHLY_SPEND_CAP_QUARANTINE")
        self.assertFalse(org_cap.retryable)
        self.assertEqual(ws_cap.classification, "WORKSPACE_USER_SPEND_CAP_QUARANTINE")
        self.assertFalse(ws_cap.retryable)
        self.assertEqual(transient.classification, "TRANSIENT_RATE_LIMIT_BACKOFF")
        self.assertTrue(transient.retryable)

    def test_fc07_and_fc08_openai_272k_asymmetric_and_gpt62_flex_exclusion(self) -> None:
        flex_blocked = evaluate_openai_frontier_call(
            model_id="gpt-6.2-astra",
            uncached_in=10_000,
            service_tier="flex",
            zero_cash_strict=False,
        )
        self.assertFalse(flex_blocked.allowed)
        self.assertEqual(flex_blocked.http_status, 400)

        cyber_over = evaluate_openai_frontier_call(
            model_id="gpt-5.6-cyber",
            uncached_in=OPENAI_LONG_CONTEXT_CLIFF_TOKENS + 1,
            zero_cash_strict=False,
        )
        self.assertFalse(cyber_over.allowed)
        self.assertEqual(cyber_over.reason, "specialized_model_disallows_above_272k")

        short_sol = evaluate_openai_frontier_call(
            model_id="gpt-6.2-sol",
            uncached_in=200_000,
            max_output_tokens=10_000,
            zero_cash_strict=False,
        )
        # 200k * 2.00 + 10k * 10.00 = 400,000 + 100,000 = 500,000 micro-USD
        self.assertEqual(short_sol.estimated_micro_usd, 500_000)

        long_sol = evaluate_openai_frontier_call(
            model_id="gpt-6.2-sol",
            uncached_in=300_000,
            max_output_tokens=10_000,
            zero_cash_strict=False,
        )
        # >272k: 300k * 4.00 (2x) + 10k * 15.00 (1.5x) = 1,200,000 + 150,000 = 1,350,000 micro-USD
        self.assertTrue(long_sol.long_context_triggered)
        self.assertEqual(long_sol.estimated_micro_usd, 1_350_000)

    def test_fc09_openai_ultrafast_march2027_3x_to_6x_cliff(self) -> None:
        pre = evaluate_openai_frontier_call(
            model_id="gpt-6.2-astra",
            uncached_in=300_000,
            max_output_tokens=5_000,
            service_tier="ultrafast",
            now_epoch_utc=OPENAI_ULTRAFAST_6X_EPOCH_UTC - 1,
            zero_cash_strict=False,
        )
        post = evaluate_openai_frontier_call(
            model_id="gpt-6.2-astra",
            uncached_in=300_000,
            max_output_tokens=5_000,
            service_tier="ultrafast",
            now_epoch_utc=OPENAI_ULTRAFAST_6X_EPOCH_UTC,
            zero_cash_strict=False,
        )
        self.assertEqual(pre.ultrafast_multiplier, 3)
        self.assertEqual(post.ultrafast_multiplier, 6)
        self.assertEqual(post.estimated_micro_usd, 2 * pre.estimated_micro_usd)

    def test_fc10_codabench_iocaine_tarpit_and_302_detection(self) -> None:
        html_200 = detect_crawler_tarpit_response(
            200, "text/html; charset=utf-8", "<html><body>Brave New World</body></html>"
        )
        iocaine_200 = detect_crawler_tarpit_response(
            200, "application/json", "{\"server\": \"iocaine:42069\"}"
        )
        redir_302 = detect_crawler_tarpit_response(302, "text/html", "")
        clean_json = detect_crawler_tarpit_response(
            200, "application/json", "{\"id\": 18759, \"participants_count\": 20}"
        )
        self.assertFalse(html_200.admitted)
        self.assertTrue(html_200.poisoned)
        self.assertFalse(iocaine_200.admitted)
        self.assertTrue(iocaine_200.poisoned)
        self.assertFalse(redir_302.admitted)
        self.assertTrue(clean_json.admitted)
        self.assertFalse(clean_json.poisoned)

    def test_fc11_and_fc12_voucher_preflight_property_and_supermodular_gate(self) -> None:
        rng = random.Random(20261205)
        for _ in range(500):
            voucher = rng.randint(0, 2_000_000)
            u_in = rng.randint(1_000, 350_000)
            c_in = rng.randint(0, 120_000)
            m_out = rng.randint(100, 8_000)
            d_ant = evaluate_anthropic_frontier_call(
                model_id="claude-haiku-5.5",
                uncached_in=u_in,
                cache_read=c_in,
                max_output_tokens=m_out,
                zero_cash_strict=True,
                voucher_balance_micro_usd=voucher,
            )
            if d_ant.allowed:
                self.assertLessEqual(d_ant.committed_micro_usd, voucher)
            else:
                self.assertEqual(d_ant.committed_micro_usd, 0)

            a1 = rng.randint(60, 90)
            a2 = rng.randint(a1 + 1, 100)
            b1 = rng.randint(60, 90)
            b2 = rng.randint(b1 + 1, 100)
            c3, c4, c5, c6 = (rng.randint(60, 100) for _ in range(4))
            cross_diff = (
                frontier_context_cliff_gate_bps(a2, b2, c3, c4, c5, c6)
                - frontier_context_cliff_gate_bps(a1, b2, c3, c4, c5, c6)
                - frontier_context_cliff_gate_bps(a2, b1, c3, c4, c5, c6)
                + frontier_context_cliff_gate_bps(a1, b1, c3, c4, c5, c6)
            )
            self.assertEqual(cross_diff, 2 * (a2 - a1) * (b2 - b1))
            self.assertGreaterEqual(frontier_context_cliff_gate_bps(a1, b1, c3, c4, c5, c6), 65_000)

        self.assertEqual(frontier_context_cliff_gate_bps(-1, 80, 80, 80, 80, 80), -31_000)
        self.assertEqual(frontier_context_cliff_gate_bps(59, 80, 80, 80, 80, 80), -27_000)

    def test_strict_int_rejects_bool_and_crn500_zero_leakage(self) -> None:
        with self.assertRaises(TypeError):
            ceil_nano_to_micro_usd(True)  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            frontier_context_cliff_gate_bps(True, 80, 80, 80, 80, 80)  # type: ignore[arg-type]

        ablation = run_crn500_frontier_cliff_ablation(500)
        self.assertEqual(ablation["seeds"], 500)
        self.assertGreater(ablation["naive_overage_micro_usd"], 1_000_000_000)
        self.assertEqual(ablation["guarded_overage_micro_usd"], 0)
        self.assertGreater(ablation["naive_wasted_retries"], 0)
        self.assertEqual(ablation["guarded_wasted_retries"], 0)
        self.assertGreater(ablation["naive_tarpit_ingestions"], 0)
        self.assertEqual(ablation["guarded_tarpit_ingestions"], 0)
        self.assertGreater(ablation["naive_flex_400_errors"], 0)
        self.assertEqual(ablation["guarded_flex_400_errors"], 0)


if __name__ == "__main__":
    unittest.main()
