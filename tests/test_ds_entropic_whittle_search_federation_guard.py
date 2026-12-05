"""Unit tests for ds_entropic_whittle_search_federation_guard (IS-AMAHMUT-13DDBF)."""

from __future__ import annotations

from pathlib import Path
import sys
import unittest

try:
    from drift_watch.ds_entropic_whittle_search_federation_guard import (
        BRAVE_LOCK80_MONTHLY_REQUESTS,
        EXA_CONTENTS_PER_VIEW_MICRO_USD,
        EXA_LITE_SEARCH_MICRO_USD,
        FIRECRAWL_V1_SUNSET_EPOCH_UTC,
        DsEntropicArmState,
        DsEntropicRouterBridge,
        DsEntropicWhittlePlanner,
        TwoPhaseTpmEscrow,
        compute_ds_entropic_whittle_score,
        compute_p95_completion_cap,
        ds_entropic_whittle_search_federation_gate6_bps,
        evaluate_tpm_admission_and_413_guard,
        normalize_search_federation_request,
        parse_brave_multi_window_headers,
        run_crn500_ds_entropic_search_federation_ablation,
        select_federated_search_provider,
    )
except ImportError:
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from ds_entropic_whittle_search_federation_guard import (  # type: ignore[no-redef]
        BRAVE_LOCK80_MONTHLY_REQUESTS,
        EXA_CONTENTS_PER_VIEW_MICRO_USD,
        EXA_LITE_SEARCH_MICRO_USD,
        FIRECRAWL_V1_SUNSET_EPOCH_UTC,
        DsEntropicArmState,
        DsEntropicRouterBridge,
        DsEntropicWhittlePlanner,
        TwoPhaseTpmEscrow,
        compute_ds_entropic_whittle_score,
        compute_p95_completion_cap,
        ds_entropic_whittle_search_federation_gate6_bps,
        evaluate_tpm_admission_and_413_guard,
        normalize_search_federation_request,
        parse_brave_multi_window_headers,
        run_crn500_ds_entropic_search_federation_ablation,
        select_federated_search_provider,
    )


class TestDsEntropicWhittleSearchFederationGuard(unittest.TestCase):
    """Verify every search federation trap, P95 TPM bound, and DS-EntropicWhittle rule."""

    def test_pure_ast_gate6_and_supermodularity(self) -> None:
        code = ds_entropic_whittle_search_federation_gate6_bps.__code__
        self.assertEqual(code.co_names, ())
        self.assertEqual(len(code.co_varnames), 6)
        self.assertEqual(
            ds_entropic_whittle_search_federation_gate6_bps(True, True, True, True, True, True),
            10_000,
        )
        self.assertLess(
            ds_entropic_whittle_search_federation_gate6_bps(True, False, True, True, True, True),
            10_000,
        )
        lhs = ds_entropic_whittle_search_federation_gate6_bps(
            True, False, True, False, True, False
        ) + ds_entropic_whittle_search_federation_gate6_bps(
            False, True, True, False, True, False
        )
        rhs = ds_entropic_whittle_search_federation_gate6_bps(
            True, True, True, False, True, False
        ) + ds_entropic_whittle_search_federation_gate6_bps(
            False, False, True, False, True, False
        )
        self.assertLess(lhs, rhs)

    def test_firecrawl_gov_research_zero_credit_and_category_scrape_traps(self) -> None:
        gov_direct = normalize_search_federation_request(
            "firecrawl", "/v2/search/gov", {"query": "sec rule"}, zero_credit_only=True
        )
        self.assertTrue(gov_direct.admissible)
        self.assertEqual(gov_direct.estimated_credits, 0)
        self.assertFalse(gov_direct.consumes_general_web_rpm)
        self.assertAlmostEqual(gov_direct.qps_cap, 5.0)

        gov_cat = normalize_search_federation_request(
            "firecrawl", "/v2/search", {"query": "fda guidance", "categories": ["gov"]}
        )
        self.assertTrue(gov_cat.admissible)
        self.assertTrue(gov_cat.rewritten_endpoint)
        self.assertEqual(gov_cat.normalized_path, "/v2/search/gov")
        self.assertEqual(gov_cat.estimated_credits, 0)
        self.assertFalse(gov_cat.consumes_general_web_rpm)

        res_paid = normalize_search_federation_request(
            "firecrawl",
            "/v2/search",
            {"query": "combinatorics", "categories": ["research"], "limit": 15},
            zero_credit_only=False,
        )
        self.assertTrue(res_paid.admissible)
        self.assertEqual(res_paid.estimated_credits, 4)
        self.assertTrue(res_paid.consumes_general_web_rpm)

        res_rewritten = normalize_search_federation_request(
            "firecrawl",
            "/v2/search",
            {"query": "combinatorics", "categories": ["research"]},
            zero_credit_only=True,
        )
        self.assertTrue(res_rewritten.admissible)
        self.assertTrue(res_rewritten.rewritten_endpoint)
        self.assertEqual(res_rewritten.normalized_path, "/v2/search/research/papers")
        self.assertEqual(res_rewritten.estimated_credits, 0)

        scrape_gov = normalize_search_federation_request(
            "firecrawl",
            "/v2/scrape",
            {"url": "https://www.sec.gov/files/report.pdf", "zeroDataRetention": True},
            zero_credit_only=True,
        )
        self.assertFalse(scrape_gov.admissible)
        self.assertEqual(scrape_gov.estimated_credits, 2)

        v1_dead = normalize_search_federation_request(
            "firecrawl",
            "/v1/search",
            {"query": "legacy"},
            now_epoch_utc=FIRECRAWL_V1_SUNSET_EPOCH_UTC + 1,
        )
        self.assertFalse(v1_dead.admissible)

    def test_brave_zero_card_strict_x402_answers_and_comma_headers(self) -> None:
        blocked_card = normalize_search_federation_request(
            "brave",
            "/res/v1/web/search",
            {"q": "lean 4"},
            zero_card_strict=True,
            has_preactivated_key=False,
        )
        self.assertFalse(blocked_card.admissible)

        blocked_x402 = normalize_search_federation_request(
            "brave",
            "https://search.agent.s.brave.app/res/v1/web/search",
            {"q": "lean 4"},
            zero_cash_strict=True,
            has_preactivated_key=True,
        )
        self.assertFalse(blocked_x402.admissible)
        self.assertEqual(blocked_x402.estimated_micro_usd, 5000)

        blocked_ans = normalize_search_federation_request(
            "brave",
            "/res/v1/answers",
            {"q": "explain"},
            zero_cash_strict=True,
            has_preactivated_key=True,
        )
        self.assertFalse(blocked_ans.admissible)
        self.assertEqual(blocked_ans.qps_cap, 2.0)

        ok_brave = normalize_search_federation_request(
            "brave",
            "/res/v1/web/search",
            {"q": "filecoin pay v2"},
            zero_card_strict=True,
            has_preactivated_key=True,
            monthly_used_units=799,
        )
        self.assertTrue(ok_brave.admissible)
        self.assertEqual(ok_brave.qps_cap, 50.0)
        self.assertFalse(ok_brave.persistent_cache_allowed)

        exhausted_brave = normalize_search_federation_request(
            "brave",
            "/res/v1/web/search",
            {"q": "filecoin pay v2"},
            zero_card_strict=True,
            has_preactivated_key=True,
            monthly_used_units=BRAVE_LOCK80_MONTHLY_REQUESTS,
        )
        self.assertFalse(exhausted_brave.admissible)

        win = parse_brave_multi_window_headers(
            {
                "X-RateLimit-Limit": "50, 0, 100",
                "X-RateLimit-Remaining": "0, 0, 42",
                "X-RateLimit-Reset": "1, 1419704, 1",
            },
            monthly_2xx_used=120,
        )
        self.assertEqual(win.burst_limit_rps, 50)
        self.assertEqual(win.monthly_remaining_effective, 680)
        self.assertEqual(win.effective_remaining, 0)
        self.assertEqual(win.synthesized_retry_after_s, 1)

    def test_exa_starter_qps_split_view_multiplier_and_agent_runs(self) -> None:
        lite = normalize_search_federation_request(
            "exa",
            "/search",
            {"query": "ucan invocation", "type": "lite", "numResults": 25, "snapshotAsOf": "2026-11-01T00:00:00Z"},
        )
        self.assertTrue(lite.admissible)
        self.assertEqual(lite.qps_cap, 10.0)
        self.assertEqual(lite.estimated_micro_usd, EXA_LITE_SEARCH_MICRO_USD)
        self.assertEqual(lite.normalized_payload["numResults"], 10)
        self.assertNotIn("snapshotAsOf", lite.normalized_payload)

        deep = normalize_search_federation_request(
            "exa",
            "/search",
            {"query": "entropic whittle", "type": "deep"},
        )
        self.assertTrue(deep.admissible)
        self.assertEqual(deep.qps_cap, 5.0)
        self.assertEqual(deep.estimated_micro_usd, 15_000)

        cnt_clamped = normalize_search_federation_request(
            "exa",
            "/contents",
            {"urls": ["https://a.org", "https://b.org"], "text": True, "highlights": True, "summary": True},
            clamp_exa_single_view=True,
        )
        self.assertEqual(cnt_clamped.qps_cap, 100.0)
        self.assertEqual(cnt_clamped.estimated_micro_usd, 2 * EXA_CONTENTS_PER_VIEW_MICRO_USD)

        cnt_unclamped = normalize_search_federation_request(
            "exa",
            "/contents",
            {"urls": ["https://a.org", "https://b.org"], "text": True, "highlights": True, "summary": True},
            clamp_exa_single_view=False,
        )
        self.assertEqual(cnt_unclamped.estimated_micro_usd, 6 * EXA_CONTENTS_PER_VIEW_MICRO_USD)

        run_post = normalize_search_federation_request(
            "exa", "/agent/runs", {"prompt": "audit"}, active_exa_agent_runs=12
        )
        self.assertTrue(run_post.admissible)
        self.assertEqual(run_post.qps_cap, 5.0)
        self.assertEqual(run_post.qps_units_consumed, 2)

        run_poll = normalize_search_federation_request(
            "exa", "/agent/runs/run_123", {"_http_method": "GET"}
        )
        self.assertEqual(run_poll.qps_units_consumed, 0)

    def test_tavily_basic_credit_pin_and_http_434_flex_strip(self) -> None:
        tav = normalize_search_federation_request(
            "tavily",
            "/search",
            {
                "query": "otf internet freedom fund",
                "auto_parameters": True,
                "search_depth": "advanced",
                "max_age_hours": 12,
                "fetch_timeout": 5.0,
            },
        )
        self.assertTrue(tav.admissible)
        self.assertEqual(tav.estimated_credits, 1)
        self.assertEqual(tav.normalized_payload["search_depth"], "basic")
        self.assertFalse(tav.normalized_payload["auto_parameters"])
        self.assertNotIn("max_age_hours", tav.normalized_payload)
        self.assertNotIn("fetch_timeout", tav.normalized_payload)

    def test_federated_domain_selector(self) -> None:
        gov_sel = select_federated_search_provider("gov", {"query": "nist sp 800"}, zero_card_strict=True)
        self.assertEqual((gov_sel.provider, gov_sel.normalized_path, gov_sel.estimated_credits), ("firecrawl", "/v2/search/gov", 0))

        sch_sel = select_federated_search_provider("scholarly", {"query": "erdos sunflower"}, zero_card_strict=True)
        self.assertEqual((sch_sel.provider, sch_sel.normalized_path, sch_sel.estimated_credits), ("firecrawl", "/v2/search/research/papers", 0))

        gen_sel = select_federated_search_provider(
            "general", {"query": "usdfc stability pool"}, zero_card_strict=True, has_brave_preactivated_key=False
        )
        self.assertEqual(gen_sel.provider, "exa")
        self.assertEqual(gen_sel.qps_cap, 10.0)

    def test_p95_tpm_budget_413_precheck_and_escrow_conservation(self) -> None:
        samples = [180, 210, 240, 260, 290, 310, 325, 340, 355, 380, 410, 420, 430, 445, 460, 480, 495, 500, 510, 820]
        cap = compute_p95_completion_cap("router_tool", samples, safety_margin_bps=11_000, model_hard_max_tokens=4096)
        self.assertLess(cap, 700)

        adm = evaluate_tpm_admission_and_413_guard(
            4500, "router_tool", samples, org_tpm_limit=8000, tpm_remaining=5500
        )
        self.assertTrue(adm.admissible_within_remaining)
        self.assertFalse(adm.precheck_413_reroute)
        self.assertGreater(adm.default_upfront_tpm_reserve, 7000)

        blk = evaluate_tpm_admission_and_413_guard(
            7700, "router_tool", samples, org_tpm_limit=8000, tpm_remaining=8000
        )
        self.assertFalse(blk.admissible_within_remaining)
        self.assertTrue(blk.precheck_413_reroute)

        escrow = TwoPhaseTpmEscrow(8000)
        self.assertTrue(escrow.reserve("r1", 5061))
        self.assertTrue(escrow.check_invariant())
        refund = escrow.settle("r1", 4790)
        self.assertEqual(refund, 271)
        self.assertTrue(escrow.check_invariant())
        self.assertEqual(escrow.settled, 4790)
        self.assertEqual(escrow.available, 8000 - 4790)

    def test_ds_entropic_whittle_pg17_48h_ranking_and_crn500(self) -> None:
        bridge = DsEntropicRouterBridge.from_pg17_48h_baseline()
        ranked = bridge.planner.rank_arms(prompt_tokens=1800, task_profile="router_tool")
        by_id = {s.arm_id: s for s in ranked}

        self.assertTrue(by_id["sambanova:gpt-oss-120b"].quarantined)
        self.assertFalse(by_id["sambanova:gpt-oss-120b"].admissible)

        self.assertGreater(
            by_id["groq:openai/gpt-oss-120b"].ds_entropic_whittle_bps,
            by_id["groq:qwen/qwen3.8-27b"].ds_entropic_whittle_bps,
        )
        self.assertGreater(
            by_id["openrouter:google/gemma-4-31b-it:free"].ds_entropic_whittle_bps,
            by_id["groq:qwen/qwen3.8-27b"].ds_entropic_whittle_bps,
        )

        payload, budget = bridge.prepare_oai_payload_with_p95_cap(
            {"model": "openai/gpt-oss-120b", "messages": [{"role": "user", "content": "ping"}]},
            prompt_tokens_estimate=1200,
            provider="groq",
            task_profile="router_tool",
        )
        self.assertEqual(payload["max_completion_tokens"], budget.p95_max_completion_tokens)

        arm = DsEntropicArmState("a", "groq", 9000, 8000, 8000, 4096, ok_count=20, quota_429_count=5)
        s_low = compute_ds_entropic_whittle_score(arm, 1000, kl_radius_nats=0.02)
        s_high = compute_ds_entropic_whittle_score(arm, 1000, kl_radius_nats=0.20)
        self.assertLess(s_high.ds_entropic_whittle_bps, s_low.ds_entropic_whittle_bps)

        crn = run_crn500_ds_entropic_search_federation_ablation(num_seeds=500, steps_per_seed=60)
        self.assertLess(crn["ds_entropic_p95_429_or_413_rate_bps"], crn["risk_neutral_p95_429_or_413_rate_bps"])
        self.assertLess(crn["risk_neutral_p95_429_or_413_rate_bps"], crn["naive_unbounded_429_or_413_rate_bps"])
        self.assertEqual(crn["policies"]["ds_entropic_p95"]["dead_arm_hits"], 0)
        self.assertEqual(crn["policies"]["ds_entropic_p95"]["search_credits_burned"], 0)
        self.assertGreater(crn["429_reduction_vs_naive_bps"], 7000)


if __name__ == "__main__":
    unittest.main()
