# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for `drift_watch.cardless_search_sunset_pareto_guard`."""

from __future__ import annotations

import ast
from fractions import Fraction
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

import drift_watch.cardless_search_sunset_pareto_guard as guard_mod  # noqa: E402
from drift_watch.cardless_search_sunset_pareto_guard import (  # noqa: E402
    DEFAULT_REF_EPOCH_UTC,
    EXA_TIER_11_25_USD,
    EXA_TIER_1_10_USD,
    EXA_TIER_26_100_USD,
    GOOGLE_CSE_SUNSET_EPOCH_UTC,
    CardlessPoolCandidate,
    ParetoCandidate,
    canonicalize_search_endpoint,
    check_search_endpoint_sunset,
    compute_search_call_cost,
    pareto_dominates,
    route_cardless_workload,
    select_pareto_lock80_frontier,
)


class TestCardlessSearchSunsetParetoGuard(unittest.TestCase):
    def test_01_ast_zero_asserts_zero_ascii36_and_exports(self) -> None:
        mod_path = SRC_DIR / "drift_watch" / "cardless_search_sunset_pareto_guard.py"
        test_path = Path(__file__).resolve()
        mod_bytes = mod_path.read_bytes()
        test_bytes = test_path.read_bytes()
        self.assertNotIn(0x24, mod_bytes)
        self.assertNotIn(0x24, test_bytes)

        tree = ast.parse(mod_bytes.decode("utf-8"), filename=str(mod_path))
        assert_nodes = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        self.assertEqual(len(assert_nodes), 0)

        exports = guard_mod.__all__
        self.assertEqual(len(exports), len(set(exports)))
        for name in exports:
            self.assertTrue(hasattr(guard_mod, name))

    def test_02_canonicalize_url_scheme_host_port_and_slashes(self) -> None:
        canon = canonicalize_search_endpoint("HTTPS://API.FIRECRAWL.DEV.:443///v2//search/?q=abc#frag")
        self.assertEqual((canon.scheme, canon.host, canon.port, canon.path), ("https", "api.firecrawl.dev", None, "/v2/search"))
        self.assertEqual(canon.canonical_key, "https://api.firecrawl.dev/v2/search")
        custom_port = canonicalize_search_endpoint("https://api.firecrawl.dev:8443/v2/search")
        self.assertEqual(custom_port.port, 8443)

    def test_03_google_cse_canonical_and_legacy_www_googleapis_hosts_blocked(self) -> None:
        for raw in (
            "https://customsearch.googleapis.com/customsearch/v1",
            "https://WWW.GOOGLEAPIS.COM:443/customsearch/v1?cx=1&q=test",
            "www.googleapis.com/customsearch/v1",
            "googleapis.com/customsearch/v1",
            "https://content-customsearch.googleapis.com/customsearch/v1",
            "https://content.googleapis.com/customsearch/v1",
            "//customsearch.googleapis.com/customsearch/v1",
        ):
            verdict = check_search_endpoint_sunset(raw, now_epoch_utc=DEFAULT_REF_EPOCH_UTC)
            self.assertFalse(verdict.allowed)
            self.assertEqual((verdict.provider, verdict.status_code), ("google_cse", 403))
            self.assertEqual(verdict.reason_code, "BLOCKED_GOOGLE_CSE_CLOSED_TO_NEW_CUSTOMERS")
            self.assertEqual(verdict.sunset_date_iso, "2027-01-01")

    def test_04_google_cse_siterestrict_and_percent_encoded_bypass_blocked(self) -> None:
        for raw in (
            "https://customsearch.googleapis.com/customsearch/v1/siterestrict",
            "https://www.googleapis.com//customsearch///v1//siterestrict/",
            "https://www.googleapis.com/%63%75%73%74%6f%6d%73%65%61%72%63%68/v1/siterestrict",
            "/customsearch/v1/siterestrict",
            "//customsearch/v1",
        ):
            verdict = check_search_endpoint_sunset(raw)
            self.assertFalse(verdict.allowed)
            self.assertEqual(verdict.provider, "google_cse")

    def test_05_google_cse_symbolic_keys_and_2027_01_01_sunset_transition(self) -> None:
        for key in (
            "google_cse", "google-cse", "google_custom_search", "google_cse_siterestrict",
            "google:cse", "google:customsearch", "google:/customsearch/v1/siterestrict",
            "cse:siterestrict", "ep://google_cse/v1",
        ):
            verdict = check_search_endpoint_sunset(key)
            self.assertFalse(verdict.allowed)
            self.assertEqual(verdict.provider, "google_cse")

        pre = check_search_endpoint_sunset(
            "https://customsearch.googleapis.com/customsearch/v1",
            now_epoch_utc=GOOGLE_CSE_SUNSET_EPOCH_UTC - 1,
            is_existing_google_cse_customer=True,
            allow_card_gated=True,
        )
        self.assertTrue(pre.allowed)
        self.assertEqual(pre.status_code, 200)

        post = check_search_endpoint_sunset(
            "https://customsearch.googleapis.com/customsearch/v1",
            now_epoch_utc=GOOGLE_CSE_SUNSET_EPOCH_UTC,
            is_existing_google_cse_customer=True,
            allow_card_gated=True,
        )
        self.assertFalse(post.allowed)
        self.assertEqual((post.status_code, post.reason_code), (410, "BLOCKED_GOOGLE_CSE_SUNSET_20270101"))

    def test_06_firecrawl_legacy_v1_url_and_hostless_path_blocked(self) -> None:
        for raw in (
            "https://api.firecrawl.dev/v1", "https://api.firecrawl.dev/v1/scrape",
            "https://api.firecrawl.dev/v1/search", "https://api.firecrawl.dev/v1/crawl",
            "api.firecrawl.dev/v1", "api.firecrawl.dev/v1/scrape",
            "/v1", "/v1/scrape", "/v1/search",
        ):
            verdict = check_search_endpoint_sunset(raw)
            self.assertFalse(verdict.allowed)
            self.assertEqual((verdict.status_code, verdict.reason_code), (410, "BLOCKED_FIRECRAWL_V1_LEGACY_SUNSET"))

    def test_07_firecrawl_double_slash_v1_and_dot_traversal_bypass_blocked(self) -> None:
        for raw in (
            "//v1/scrape", "///v1//scrape/", "//v1", "//api.firecrawl.dev/v1/scrape",
            "https://api.firecrawl.dev//v1//scrape", "https://api.firecrawl.dev/v2/../v1/scrape",
            "/v2/%2e%2e/%76%31/scrape", "https://api.firecrawl.dev/%2576%2531/search",
        ):
            verdict = check_search_endpoint_sunset(raw)
            self.assertFalse(verdict.allowed)
            self.assertEqual((verdict.status_code, verdict.reason_code), (410, "BLOCKED_FIRECRAWL_V1_LEGACY_SUNSET"))

    def test_08_firecrawl_symbolic_v1_and_retired_extract_blocked(self) -> None:
        for raw in (
            "firecrawl:/v1", "firecrawl:/v1/scrape", "firecrawl:v1/search",
            "firecrawl://v1/scrape", "ep://firecrawl/v1/scrape",
            "firecrawl/v1/scrape", "firecrawl_v1", "firecrawl-v1",
        ):
            verdict = check_search_endpoint_sunset(raw)
            self.assertFalse(verdict.allowed)
            self.assertEqual((verdict.status_code, verdict.reason_code), (410, "BLOCKED_FIRECRAWL_V1_LEGACY_SUNSET"))
        for ext in ("https://api.firecrawl.dev/v2/extract", "/extract", "firecrawl:/extract"):
            verdict = check_search_endpoint_sunset(ext)
            self.assertFalse(verdict.allowed)
            self.assertEqual((verdict.status_code, verdict.reason_code), (410, "BLOCKED_FIRECRAWL_EXTRACT_SUNSET"))

    def test_09_card_gated_endpoints_rejected_by_default(self) -> None:
        for raw in (
            "https://api.search.brave.com/res/v1/web/search", "brave_search",
            "brave:/res/v1/web/search", "https://api.perplexity.ai/chat/completions",
            "perplexity_sonar", "https://api.parallel.ai/v1/search", "parallel_build",
            "https://unblocker.decodo.com/v2/scrape", "decodo_site_unblocker", "serpapi:/search",
        ):
            verdict = check_search_endpoint_sunset(raw, allow_card_gated=False)
            self.assertFalse(verdict.allowed)
            self.assertTrue(verdict.requires_card)
            self.assertEqual((verdict.status_code, verdict.reason_code), (402, "BLOCKED_CARD_GATED_ENDPOINT"))

        self.assertTrue(check_search_endpoint_sunset("https://api.search.brave.com/res/v1/web/search", allow_card_gated=True).allowed)
        bing = check_search_endpoint_sunset("https://api.bing.microsoft.com/v7.0/search", allow_card_gated=True)
        self.assertFalse(bing.allowed)
        self.assertEqual(bing.status_code, 410)

    def test_10_active_cardless_endpoints_and_transport_spoof_guards(self) -> None:
        for raw, expected_prov in (
            ("https://api.firecrawl.dev/v2/search", "firecrawl"),
            ("firecrawl:/v2/agent", "firecrawl"),
            ("/v2/search", "firecrawl"),
            ("https://api.exa.ai/search", "exa"),
            ("https://api.tavily.com/search", "tavily"),
            ("https://r.jina.ai/https://example.com", "jina"),
            ("https://google.serper.dev/search", "serper"),
            ("https://scraper-api.decodo.com/v2/scrape", "decodo"),
        ):
            verdict = check_search_endpoint_sunset(raw)
            self.assertTrue(verdict.allowed)
            self.assertEqual(verdict.provider, expected_prov)
            self.assertFalse(verdict.requires_card)

        self.assertEqual(
            check_search_endpoint_sunset("https://api.firecrawl.dev.attacker.invalid/v2/search").reason_code,
            "BLOCKED_UNVERIFIED_ENDPOINT_FAIL_CLOSED",
        )
        self.assertEqual(
            check_search_endpoint_sunset("http://api.firecrawl.dev/v2/search").reason_code,
            "BLOCKED_INSECURE_HTTP_SCHEME",
        )
        self.assertEqual(
            check_search_endpoint_sunset("https://api.firecrawl.dev:8443/v2/search").reason_code,
            "BLOCKED_NON_STANDARD_PORT",
        )
        for malformed in (
            "", "   ", "https://user:secret@api.firecrawl.dev/v2/search",
            "/../../v1/scrape", "/v2/search\\bad", "/v2/search%00", "ftp://api.firecrawl.dev/v2/search",
        ):
            with self.assertRaises(ValueError):
                check_search_endpoint_sunset(malformed)

    def test_11_firecrawl_v2_search_dynamic_ceil_credits_across_result_counts(self) -> None:
        for n_res, expected_cr in ((1, 2), (5, 2), (10, 2), (11, 4), (20, 4), (21, 6), (25, 6), (30, 6), (31, 8), (100, 20)):
            res = compute_search_call_cost("firecrawl", num_results=n_res)
            self.assertEqual(res.billed_credits, expected_cr)
            self.assertEqual(res.cost_usd, Fraction(expected_cr * 8, 1_000))

        with_scrape = compute_search_call_cost("firecrawl", num_results=15, scrape_per_result=True, json_extraction_addons=1)
        self.assertEqual(with_scrape.billed_credits, 79)
        zero_idx = compute_search_call_cost("firecrawl", num_results=20, endpoint="https://api.firecrawl.dev/v2/search/research/papers")
        self.assertEqual((zero_idx.billed_credits, zero_idx.cost_usd), (0, Fraction(0, 1)))

    def test_12_exa_three_tier_rational_and_float_usd_accounting(self) -> None:
        self.assertEqual(compute_search_call_cost("exa", 1).cost_usd, EXA_TIER_1_10_USD)
        self.assertEqual(compute_search_call_cost("exa", 10).cost_usd, EXA_TIER_1_10_USD)
        self.assertEqual(compute_search_call_cost("exa", 11).cost_usd, EXA_TIER_11_25_USD)
        self.assertEqual(compute_search_call_cost("exa", 25).cost_usd, EXA_TIER_11_25_USD)
        self.assertEqual(compute_search_call_cost("exa", 26).cost_usd, EXA_TIER_26_100_USD)
        self.assertEqual(compute_search_call_cost("exa", 100).cost_usd, EXA_TIER_26_100_USD)

        c_float = compute_search_call_cost("exa", 12, exa_tier_rates_usd=(0.004, 0.012, 0.030), exa_content_views=2)
        self.assertIsInstance(c_float.cost_usd, Fraction)
        self.assertAlmostEqual(c_float.cost_usd_float, 0.012 + 12 * 2 * 0.001, places=9)

        c_frac = compute_search_call_cost(
            "exa", 30, exa_tier_rates_usd=(Fraction(4, 1000), Fraction(12, 1000), Fraction(30, 1000))
        )
        self.assertEqual(c_frac.cost_usd, Fraction(30, 1000))
        with self.assertRaises(ValueError):
            compute_search_call_cost("exa", num_results=101)

    def test_13_jina_reader_standard_vs_ocr_multiplier_accounting(self) -> None:
        std = compute_search_call_cost("jina_reader", num_results=3, base_tokens_per_result=1_200)
        ocr_default = compute_search_call_cost("jina_reader", num_results=3, base_tokens_per_result=1_200, ocr_enabled=True)
        ocr_custom = compute_search_call_cost("jina", num_results=3, base_tokens_per_result=1_000, ocr_enabled=True, ocr_multiplier=2.5)
        self.assertEqual(std.billed_tokens, 3_600)
        self.assertEqual(ocr_default.billed_tokens, 144_000)
        self.assertEqual(ocr_custom.billed_tokens, 7_500)
        self.assertEqual(ocr_default.cost_usd, std.cost_usd * 40)
        with self.assertRaises(ValueError):
            compute_search_call_cost("jina", num_results=1, ocr_enabled=True, ocr_multiplier=0.5)

    def test_14_tavily_basic_and_advanced_credit_accounting(self) -> None:
        basic = compute_search_call_cost("tavily", num_results=10, search_depth="basic")
        adv = compute_search_call_cost("tavily", num_results=20, search_depth="advanced")
        self.assertEqual((basic.billed_credits, adv.billed_credits), (1, 2))
        self.assertEqual(adv.cost_usd, basic.cost_usd * 2)
        with self.assertRaises(ValueError):
            compute_search_call_cost("tavily", num_results=21, search_depth="basic")
        with self.assertRaises(ValueError):
            compute_search_call_cost("tavily", num_results=5, search_depth="invalid")

    def test_15_cost_accounting_rejects_nan_inf_negative_zero_and_bool_inputs(self) -> None:
        for bad in (0, -1, -100, True, False, float("nan"), float("inf"), float("-inf"), 2.5):
            with self.assertRaises(ValueError):
                compute_search_call_cost("firecrawl", num_results=bad)  # type: ignore[arg-type]
        for bad_rate in (float("nan"), float("inf"), float("-inf"), -0.001, Fraction(-1, 100), True):
            with self.assertRaises(ValueError):
                compute_search_call_cost("firecrawl", num_results=5, unit_credit_usd=bad_rate)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                compute_search_call_cost("jina", num_results=1, ocr_enabled=True, ocr_multiplier=bad_rate)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            compute_search_call_cost("firecrawl", num_results=5, endpoint="//v1/scrape")

    def test_16_router_enforces_positive_min_agent_credits_and_reserve_floor(self) -> None:
        pool = [CardlessPoolCandidate("firecrawl", "https://api.firecrawl.dev/v2/agent", remaining_credits=200)]
        for bad_min in (0, -1, True, float("nan"), float("inf")):
            with self.assertRaises(ValueError):
                route_cardless_workload(pool, workload_kind="agent", min_agent_run_credits=bad_min, reserve_credits=50)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            route_cardless_workload(pool, workload_kind="agent", min_agent_run_credits=25, reserve_credits=24)
        with self.assertRaises(ValueError):
            route_cardless_workload(pool, workload_kind="agent", min_agent_run_credits=1, reserve_credits=0)
        low_pool = [CardlessPoolCandidate("firecrawl", "https://api.firecrawl.dev/v2/agent", 200, pool_reserve_credits=9)]
        with self.assertRaises(ValueError):
            route_cardless_workload(low_pool, workload_kind="agent", min_agent_run_credits=10, reserve_credits=50)

    def test_17_router_prevents_v2_agent_zero_credit_exhaustion_leak(self) -> None:
        exhausted_zero_pool = [
            CardlessPoolCandidate(
                "firecrawl", "https://api.firecrawl.dev/v2/agent",
                remaining_credits=0, agent_free_runs_used=5, agent_free_runs_limit=5,
            ),
            CardlessPoolCandidate("tavily", "https://api.tavily.com/search", remaining_credits=120),
        ]
        dec = route_cardless_workload(exhausted_zero_pool, workload_kind="agent", min_agent_run_credits=15, reserve_credits=40)
        self.assertTrue(dec.routed)
        self.assertEqual((dec.selected_provider, dec.failover_index), ("tavily", 1))
        self.assertEqual(dec.rejected_reasons[0][1], "REJECTED_AGENT_POST_FREE_POSITIVE_RESERVE_FLOOR")

        just_below = [
            CardlessPoolCandidate(
                "firecrawl", "https://api.firecrawl.dev/v2/agent",
                remaining_credits=54, agent_free_runs_used=5, agent_free_runs_limit=5,
            )
        ]
        dec_blocked = route_cardless_workload(just_below, workload_kind="agent", min_agent_run_credits=15, reserve_credits=40)
        self.assertFalse(dec_blocked.routed)
        self.assertEqual(dec_blocked.reason_code, "DEFERRED_ALL_CARDLESS_POOLS_BLOCKED")

    def test_18_router_admits_v2_agent_free_daily_run_and_post_free_above_reserve(self) -> None:
        free_pool = [
            CardlessPoolCandidate(
                "firecrawl", "https://api.firecrawl.dev/v2/agent",
                remaining_credits=10, agent_free_runs_used=4, agent_free_runs_limit=5,
            )
        ]
        dec_free = route_cardless_workload(
            free_pool, workload_kind="agent", min_agent_run_credits=15, reserve_credits=40, agent_max_credits=500
        )
        self.assertTrue(dec_free.routed and dec_free.used_free_daily_agent_run)
        self.assertEqual(dec_free.billed_credits, 0)

        dec_over = route_cardless_workload(
            free_pool, workload_kind="agent", min_agent_run_credits=15, reserve_credits=40, agent_max_credits=2_501
        )
        self.assertFalse(dec_over.routed)
        self.assertEqual(dec_over.rejected_reasons[0][1], "REJECTED_AGENT_MAX_CREDITS_EXCEEDS_2500_FREE_CEILING")

        metered_pool = [
            CardlessPoolCandidate(
                "firecrawl", "https://api.firecrawl.dev/v2/agent",
                remaining_credits=65, agent_free_runs_used=5, agent_free_runs_limit=5,
            )
        ]
        dec_metered = route_cardless_workload(
            metered_pool, workload_kind="agent", min_agent_run_credits=15, reserve_credits=40, agent_max_credits=25
        )
        self.assertTrue(dec_metered.routed)
        self.assertFalse(dec_metered.used_free_daily_agent_run)
        self.assertEqual((dec_metered.billed_credits, dec_metered.remaining_after_call), (25, 40))

    def test_19_router_rpm_window_protection_and_deterministic_failover_chain(self) -> None:
        chain = [
            CardlessPoolCandidate("firecrawl", "https://api.firecrawl.dev/v1/search", 500, priority=0),
            CardlessPoolCandidate("brave", "https://api.search.brave.com/res/v1/web/search", 500, requires_card=True, priority=1),
            CardlessPoolCandidate("firecrawl", "https://api.firecrawl.dev/v2/search", 500, rpm_used=20, rpm_limit=20, priority=2),
            CardlessPoolCandidate("exa", "https://api.exa.ai/search", 300, rpm_used=4, rpm_limit=10, priority=3),
            CardlessPoolCandidate("tavily", "https://api.tavily.com/search", 300, rpm_used=1, rpm_limit=60, priority=3),
        ]
        dec1 = route_cardless_workload(chain, num_results=10, min_agent_run_credits=10, reserve_credits=50)
        dec2 = route_cardless_workload(chain, num_results=10, min_agent_run_credits=10, reserve_credits=50)
        self.assertTrue(dec1.routed)
        self.assertEqual(dec1, dec2)
        self.assertEqual((dec1.selected_provider, dec1.failover_index), ("exa", 3))
        self.assertEqual(dec1.rejected_reasons[2][1], "REJECTED_RPM_WINDOW_EXHAUSTED")

    def test_20_router_num_results_gt_10_stepped_credit_failover(self) -> None:
        chain = [
            CardlessPoolCandidate("firecrawl", "https://api.firecrawl.dev/v2/search", remaining_credits=55),
            CardlessPoolCandidate("tavily", "https://api.tavily.com/search", remaining_credits=100),
        ]
        d10 = route_cardless_workload(chain, num_results=10, min_agent_run_credits=5, reserve_credits=50)
        d25 = route_cardless_workload(chain, num_results=25, min_agent_run_credits=5, reserve_credits=50)
        self.assertEqual((d10.selected_provider, d10.billed_credits), ("firecrawl", 2))
        self.assertEqual((d25.selected_provider, d25.billed_credits), ("tavily", 1))

    def test_21_pareto_lock80_exact_fraction_eliminates_ieee754_float_rounding_bug(self) -> None:
        base_cost = Fraction(1, 5)
        sub_ulp_worse_cost = Fraction(1, 5) + Fraction(1, 10**18)
        self.assertEqual(float(base_cost), float(sub_ulp_worse_cost))

        c_exact = ParetoCandidate("exact_boundary", "exa", "https://api.exa.ai/search", Fraction(9, 10), base_cost, 120)
        c_sub_ulp = ParetoCandidate("sub_ulp_dominated", "tavily", "https://api.tavily.com/search", Fraction(9, 10), sub_ulp_worse_cost, 120)
        frontier = select_pareto_lock80_frontier([c_sub_ulp, c_exact], budget_limit_usd="0.375", budget_used_usd="0.1")
        self.assertEqual([c.candidate_id for c in frontier], ["exact_boundary"])

    def test_22_pareto_3d_dominance_partial_order_and_deterministic_ordering(self) -> None:
        c_high_q = ParetoCandidate("c_high_q", "exa", "https://api.exa.ai/search", Fraction(95, 100), Fraction(10, 1000), 220)
        c_low_cost = ParetoCandidate("c_low_cost", "tavily", "https://api.tavily.com/search", Fraction(84, 100), Fraction(4, 1000), 180)
        c_low_lat = ParetoCandidate("c_low_lat", "serper", "https://google.serper.dev/search", Fraction(80, 100), Fraction(6, 1000), 95)
        c_dom = ParetoCandidate("c_dom", "firecrawl", "https://api.firecrawl.dev/v2/search", Fraction(82, 100), Fraction(8, 1000), 210)
        self.assertTrue(pareto_dominates(c_low_cost, c_dom))
        self.assertFalse(pareto_dominates(c_low_cost, c_low_cost))
        self.assertFalse(pareto_dominates(c_high_q, c_low_cost))

        frontier = select_pareto_lock80_frontier([c_dom, c_low_lat, c_low_cost, c_high_q])
        self.assertEqual([c.candidate_id for c in frontier], ["c_high_q", "c_low_cost", "c_low_lat"])

    def test_23_pareto_lock80_filters_sunset_card_gated_and_over_quota_candidates(self) -> None:
        pool = [
            ParetoCandidate("sunset_cse", "google_cse", "https://www.googleapis.com/customsearch/v1", Fraction(99, 100), Fraction(1, 1000), 40),
            ParetoCandidate("sunset_fc_v1", "firecrawl", "//v1/scrape", Fraction(99, 100), Fraction(1, 1000), 40),
            ParetoCandidate("card_brave", "brave", "https://api.search.brave.com/res/v1/web/search", Fraction(98, 100), Fraction(1, 1000), 50),
            ParetoCandidate(
                "over_pool_lock80", "firecrawl", "https://api.firecrawl.dev/v2/search",
                Fraction(97, 100), Fraction(2, 1000), 60, quota_used=790, quota_cost=15, quota_limit=1_000,
            ),
            ParetoCandidate(
                "valid_survivor", "tavily", "https://api.tavily.com/search",
                Fraction(88, 100), Fraction(8, 1000), 140, quota_used=790, quota_cost=10, quota_limit=1_000,
            ),
        ]
        frontier = select_pareto_lock80_frontier(pool, budget_limit_usd=Fraction(10, 1), budget_used_usd=Fraction(7992, 1000))
        self.assertEqual([c.candidate_id for c in frontier], ["valid_survivor"])

    def test_24_pareto_rejects_nan_inf_negative_invalid_lock_ratio_and_duplicate_ids(self) -> None:
        for bad_val in (float("nan"), float("inf"), float("-inf"), "NaN", "-Infinity", -1, True):
            with self.assertRaises(ValueError):
                ParetoCandidate("bad", "exa", "https://api.exa.ai/search", bad_val, Fraction(5, 1000), 100)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            ParetoCandidate("zero_lat", "exa", "https://api.exa.ai/search", 1, 0, 0)

        c1 = ParetoCandidate("dup", "exa", "https://api.exa.ai/search", Fraction(8, 10), Fraction(5, 1000), 100)
        c2 = ParetoCandidate("dup", "tavily", "https://api.tavily.com/search", Fraction(9, 10), Fraction(8, 1000), 120)
        with self.assertRaises(ValueError):
            select_pareto_lock80_frontier([c1, c2])
        for bad_ratio in (0, -0.5, 1.01, Fraction(6, 5), float("nan"), True):
            with self.assertRaises(ValueError):
                select_pareto_lock80_frontier([c1], lock_ratio=bad_ratio)  # type: ignore[arg-type]


if __name__ == "__main__":
    unittest.main()
