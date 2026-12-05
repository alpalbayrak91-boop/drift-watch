# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for scholarly_hub_tariff_304_guard."""

from __future__ import annotations

import unittest

from drift_watch.scholarly_hub_tariff_304_guard import (
    HF_ANON_API_QUOTA_5M,
    HF_ANON_RESOLVER_QUOTA_5M,
    admit_openalex_dual_lock80,
    classify_and_optimize_openalex_path,
    effective_retry_after_sec,
    effective_upstream_call_units,
    evaluate_crossref_pool_admission,
    evaluate_scholarly_hub_response,
    parse_hf_draft09_headers,
    resolve_cache_control_ttl_sec,
    resolve_reset_delta_sec,
    rewrite_hf_hub_route,
    run_crn500_scholarly_hub_ablation,
)


class TestScholarlyHubTariff304Guard(unittest.TestCase):
    def test_zenodo_200_retry_after_60_ignored(self) -> None:
        self.assertEqual(effective_retry_after_sec(200, "60", 600), 0)
        self.assertEqual(effective_retry_after_sec(204, 60, 600), 0)
        self.assertEqual(effective_retry_after_sec(304, "60", 600), 0)
        self.assertEqual(effective_retry_after_sec(429, "60", 600), 60)
        self.assertEqual(effective_retry_after_sec(503, "900", 600), 600)

        resp = evaluate_scholarly_hub_response(
            "zenodo",
            200,
            {
                "Retry-After": "60",
                "X-RateLimit-Limit": "133",
                "X-RateLimit-Remaining": "132",
                "X-RateLimit-Reset": "1796334770",
            },
            now_epoch_sec=1796334710,
        )
        self.assertEqual(resp["action"], "PROCEED")
        self.assertEqual(resp["wait_sec"], 0)
        self.assertTrue(resp["bogus_2xx_retry_ignored"])
        self.assertFalse(resp["budget_exhausted_paid_ops_blocked"])

    def test_reset_clock_epoch_vs_delta_disambiguation(self) -> None:
        self.assertEqual(resolve_reset_delta_sec(7688, 1796334712, cap_sec=10000), 7688)
        self.assertEqual(resolve_reset_delta_sec(7688, 1796334712, cap_sec=600), 600)
        self.assertEqual(resolve_reset_delta_sec(1796334770, 1796334710, cap_sec=600), 60)
        self.assertEqual(resolve_reset_delta_sec(1796334700, 1796334710, cap_sec=600), 0)

    def test_etag_less_cache_control_max_age_ttl_extraction(self) -> None:
        # Matches live OpenAlex HTTP/2 200 header: cache-control: max-age=14400, no ETag
        self.assertEqual(
            resolve_cache_control_ttl_sec(200, {"cache-control": "max-age=14400"}, max_ttl_sec=14400),
            14400,
        )
        self.assertEqual(
            resolve_cache_control_ttl_sec(200, {"Cache-Control": "public, max-age=86400"}, max_ttl_sec=3600),
            3600,
        )
        self.assertEqual(
            resolve_cache_control_ttl_sec(200, {"Cache-Control": "private, max-age=300"}),
            0,
        )
        self.assertEqual(
            resolve_cache_control_ttl_sec(200, {"Cache-Control": "no-store, max-age=300"}),
            0,
        )
        self.assertEqual(
            resolve_cache_control_ttl_sec(429, {"Cache-Control": "max-age=14400"}),
            0,
        )

    def test_hf_draft09_parsing_and_resolver_6x_rewrite(self) -> None:
        parsed = parse_hf_draft09_headers(
            '"api";r=498;t=17',
            '"fixed window";"api";q=500;w=300',
        )
        self.assertIsNotNone(parsed)
        assert parsed is not None
        self.assertEqual(parsed.bucket, "api")
        self.assertEqual(parsed.remaining, 498)
        self.assertEqual(parsed.reset_sec, 17)
        self.assertEqual(parsed.quota_limit, 500)
        self.assertEqual(parsed.window_sec, 300)

        rewritten, bucket, lim = rewrite_hf_hub_route(
            "/api/models/openai-community/gpt2/raw/main/config.json"
        )
        self.assertEqual(rewritten, "/openai-community/gpt2/resolve/main/config.json")
        self.assertEqual(bucket, "resolvers")
        self.assertEqual(lim, HF_ANON_RESOLVER_QUOTA_5M)
        self.assertEqual(lim, 6 * HF_ANON_API_QUOTA_5M)

        ds_rewritten, ds_bucket, _ = rewrite_hf_hub_route(
            "/api/datasets/christopher/oeis/blob/main/README.md"
        )
        self.assertEqual(ds_rewritten, "/datasets/christopher/oeis/resolve/main/README.md")
        self.assertEqual(ds_bucket, "resolvers")

    def test_provider_304_vs_local_ttl_accounting(self) -> None:
        self.assertEqual(effective_upstream_call_units("github", False, 304), 0)
        self.assertEqual(effective_upstream_call_units("hf_hub", False, 304), 1)
        self.assertEqual(effective_upstream_call_units("zenodo", False, 200), 1)
        for prov in ("github", "hf_hub", "zenodo", "openalex", "crossref"):
            self.assertEqual(effective_upstream_call_units(prov, True, 200), 0)

    def test_openalex_tariff_singleton_select_awards_and_doi_forwarding(self) -> None:
        # Bug 1 regression: singleton with ?select= & ?mailto= & ?api_key= costs 0 credits
        p_sel = classify_and_optimize_openalex_path(
            "/works/W2741809807?select=id,doi,publication_year&mailto=alpalbayrak91%40gmail.com"
        )
        self.assertEqual(p_sel.operation_class, "SINGLETON")
        self.assertEqual(p_sel.credits, 0)
        self.assertEqual(p_sel.cost_micro_usd, 0)
        self.assertIn("select=id%2Cdoi%2Cpublication_year", p_sel.optimized_path)

        # Awards entity singleton
        p_award = classify_and_optimize_openalex_path("/awards/G1234567?select=id,display_name")
        self.assertEqual(p_award.operation_class, "SINGLETON")
        self.assertEqual(p_award.credits, 0)

        # Bug 2 regression: DOI search/filter rewrite preserves select= and api_key=
        p_doi = classify_and_optimize_openalex_path(
            "/works?search=10.5281/zenodo.24780738&rerank=true&select=id,title&api_key=oa_demo"
        )
        self.assertEqual(
            p_doi.optimized_path,
            "/works/https://doi.org/10.5281/zenodo.24780738?select=id%2Ctitle&api_key=oa_demo",
        )
        self.assertEqual(p_doi.operation_class, "SINGLETON")
        self.assertEqual(p_doi.credits, 0)
        self.assertEqual(p_doi.cost_micro_usd, 0)
        self.assertTrue(p_doi.rewritten)

        p_fdoi = classify_and_optimize_openalex_path(
            "/works?filter=doi:https://doi.org/10.1038/nature12373&select=id"
        )
        self.assertEqual(p_fdoi.credits, 0)
        self.assertEqual(p_fdoi.operation_class, "SINGLETON")
        self.assertEqual(p_fdoi.optimized_path, "/works/https://doi.org/10.1038/nature12373?select=id")

        p_search = classify_and_optimize_openalex_path(
            "/works?search=extremal+combinatorics&rerank=true&per-page=25"
        )
        self.assertEqual(p_search.operation_class, "KEYWORD_SEARCH")
        self.assertEqual(p_search.credits, 10)
        self.assertEqual(p_search.cost_micro_usd, 1000)
        self.assertNotIn("rerank", p_search.optimized_path)

        p_filter = classify_and_optimize_openalex_path(
            "/works?filter=publication_year:2026&per-page=100"
        )
        self.assertEqual(p_filter.operation_class, "FILTER_LIST")
        self.assertEqual(p_filter.credits, 1)

        p_pdf = classify_and_optimize_openalex_path("/content/W2741809807.pdf")
        self.assertEqual(p_pdf.credits, 100)

    def test_openalex_tiered_lock80_and_zero_credit_exhausted_passthrough(self) -> None:
        # Bug 3 regression: 0-credit singletons pass even when keyless (1,000) or keyed (10,000) cap is exhausted
        self.assertTrue(admit_openalex_dual_lock80(1000, 1000, 0, has_api_key=False))
        self.assertTrue(admit_openalex_dual_lock80(9999, 950, 0, has_api_key=True))
        # Keyless Lock-80 is 800/1000, whereas keyed Lock-80 is 8000/10000
        self.assertTrue(admit_openalex_dual_lock80(799, 799, 1, has_api_key=False))
        self.assertFalse(admit_openalex_dual_lock80(800, 100, 1, has_api_key=False))
        self.assertTrue(admit_openalex_dual_lock80(7990, 790, 10, has_api_key=True))
        self.assertFalse(admit_openalex_dual_lock80(8000, 795, 10, has_api_key=True))

        # Bug 4 regression: HTTP 200 zero-credit singleton with x-ratelimit-remaining=0 does NOT stall
        resp_zero_singleton = evaluate_scholarly_hub_response(
            "openalex",
            200,
            {
                "x-ratelimit-limit": "1000",
                "x-ratelimit-remaining": "0",
                "x-ratelimit-credits-used": "0",
                "x-ratelimit-reset": "53302",
            },
            now_epoch_sec=1796461898,
        )
        self.assertEqual(resp_zero_singleton["action"], "PROCEED")
        self.assertEqual(resp_zero_singleton["wait_sec"], 0)
        self.assertTrue(resp_zero_singleton["budget_exhausted_paid_ops_blocked"])

        # Paid op hitting remaining=0 or 429 backs off cleanly
        resp_paid_exhausted = evaluate_scholarly_hub_response(
            "openalex",
            200,
            {
                "x-ratelimit-limit": "1000",
                "x-ratelimit-remaining": "0",
                "x-ratelimit-credits-used": "1",
                "x-ratelimit-reset": "53301",
            },
            now_epoch_sec=1796461898,
            cap_sec=600,
        )
        self.assertEqual(resp_paid_exhausted["action"], "BACKOFF_RESET_WINDOW")
        self.assertEqual(resp_paid_exhausted["wait_sec"], 600)

    def test_crossref_public_vs_polite_pool(self) -> None:
        ok_pub, pool_pub, c_pub, r_pub = evaluate_crossref_pool_admission(
            "AlpLab-research-bot/1.2", "/works/10.1038/nature12373", in_flight=2, current_rps=5
        )
        self.assertFalse(ok_pub)
        self.assertEqual((pool_pub, c_pub, r_pub), ("public-single", 1, 5))

        ok_pol, pool_pol, c_pol, r_pol = evaluate_crossref_pool_admission(
            "AlpLab-research-bot/1.3 (mailto:alpalbayrak91@gmail.com)",
            "/works/10.1038/nature12373",
            in_flight=3,
            current_rps=9,
        )
        self.assertTrue(ok_pol)
        self.assertEqual((pool_pol, c_pol, r_pol), ("polite-single", 3, 10))

    def test_crn500_ablation_zero_guarded_429s_and_stalls(self) -> None:
        res = run_crn500_scholarly_hub_ablation(num_trials=500, seed=20261203)
        self.assertEqual(res["guarded_zenodo_false_stall_sec"], 0)
        self.assertGreater(res["naive_zenodo_false_stall_sec"], 150000)
        self.assertEqual(res["guarded_openalex_429s"], 0)
        self.assertGreater(res["naive_openalex_429s"], 10000)
        self.assertGreater(res["openalex_credit_saving_pct"], 50.0)
        self.assertGreater(res["guarded_singleton_zero_rem_served"], 0)
        self.assertEqual(res["guarded_hf_429s"], 0)
        self.assertGreater(res["naive_hf_429s"], 50000)
        self.assertEqual(res["guarded_crossref_429s"], 0)
        self.assertGreater(res["naive_crossref_429s"], 250)


if __name__ == "__main__":
    unittest.main()
