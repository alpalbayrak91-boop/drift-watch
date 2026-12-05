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
    classify_unpaywall_route,
    effective_retry_after_sec,
    effective_upstream_call_units,
    evaluate_crossref_pool_admission,
    evaluate_scholarly_hub_response,
    is_cacheable_scholarly_payload,
    is_crossref_list_or_search_route,
    parse_hf_draft09_headers,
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

    def test_reset_clock_epoch_vs_delta_disambiguation(self) -> None:
        self.assertEqual(resolve_reset_delta_sec(7688, 1796334712, cap_sec=10000), 7688)
        self.assertEqual(resolve_reset_delta_sec(7688, 1796334712, cap_sec=600), 600)
        self.assertEqual(resolve_reset_delta_sec(1796334770, 1796334710, cap_sec=600), 60)
        self.assertEqual(resolve_reset_delta_sec(1796334700, 1796334710, cap_sec=600), 0)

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

    def test_provider_304_redirect_and_local_ttl_accounting(self) -> None:
        self.assertEqual(effective_upstream_call_units("github", False, 304), 0)
        self.assertEqual(effective_upstream_call_units("github", False, 304, redirect_hops=1), 2)
        self.assertEqual(effective_upstream_call_units("hf_hub", False, 304), 1)
        self.assertEqual(effective_upstream_call_units("hf_hub", False, 200, redirect_hops=1), 2)
        self.assertEqual(effective_upstream_call_units("zenodo", False, 200), 1)
        for prov in ("github", "hf_hub", "zenodo", "openalex", "crossref"):
            self.assertEqual(effective_upstream_call_units(prov, True, 200, redirect_hops=2), 0)

    def test_openalex_tariff_cutover_and_backfill_storm_guard(self) -> None:
        p_doi = classify_and_optimize_openalex_path(
            "/works?search=10.5281/zenodo.24780738&rerank=true"
        )
        self.assertEqual(p_doi.optimized_path, "/works/https://doi.org/10.5281/zenodo.24780738")
        self.assertEqual(p_doi.operation_class, "SINGLETON")
        self.assertEqual(p_doi.credits, 0)
        self.assertEqual(p_doi.cost_micro_usd, 0)
        self.assertTrue(p_doi.rewritten)

        p_fdoi = classify_and_optimize_openalex_path(
            "/works?filter=doi:https://doi.org/10.1038/nature12373"
        )
        self.assertEqual(p_fdoi.credits, 0)
        self.assertEqual(p_fdoi.operation_class, "SINGLETON")

        p_rel = classify_and_optimize_openalex_path("/relationships")
        self.assertEqual(p_rel.optimized_path, "/link-types")
        self.assertTrue(p_rel.rewritten)

        p_storm = classify_and_optimize_openalex_path(
            "/works?filter=from_updated_date:2026-12-07&per-page=200"
        )
        self.assertTrue(p_storm.backfill_storm_risk)

        p_scoped = classify_and_optimize_openalex_path(
            "/works?filter=from_updated_date:2026-12-07,institutions.id:I136199984"
        )
        self.assertFalse(p_scoped.backfill_storm_risk)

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

        self.assertTrue(admit_openalex_dual_lock80(8000, 800, 0))
        self.assertFalse(admit_openalex_dual_lock80(8000, 795, 10))
        self.assertFalse(admit_openalex_dual_lock80(7995, 800, 1))

    def test_crossref_single_vs_asymmetric_array_pools(self) -> None:
        self.assertFalse(is_crossref_list_or_search_route("/works/10.1038/nature12373"))
        self.assertTrue(is_crossref_list_or_search_route("/works?query=combinatorics"))
        self.assertTrue(is_crossref_list_or_search_route("/journals/1476-4687/works"))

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

        ok_arr_pol_bad, pool_arr_pol, c_arr_pol, r_arr_pol = evaluate_crossref_pool_admission(
            "AlpLab-research-bot/1.3 (mailto:alpalbayrak91@gmail.com)",
            "/works?query=extremal+graph",
            in_flight=2,
            current_rps=4,
        )
        self.assertFalse(ok_arr_pol_bad)
        self.assertEqual((pool_arr_pol, c_arr_pol, r_arr_pol), ("polite-array", 3, 3))

        ok_arr_pub_bad, pool_arr_pub, c_arr_pub, r_arr_pub = evaluate_crossref_pool_admission(
            "AlpLab-research-bot/1.2",
            "/works",
            in_flight=1,
            current_rps=2,
        )
        self.assertFalse(ok_arr_pub_bad)
        self.assertEqual((pool_arr_pub, c_arr_pub, r_arr_pub), ("public-array", 1, 1))

    def test_unpaywall_410_sunset_and_epmc_poison_cache_guard(self) -> None:
        cls_s, ok_s, lim_s = classify_unpaywall_route("/v2/search?query=lean+prover&email=a@b.org")
        self.assertEqual((cls_s, ok_s, lim_s), ("SUNSET_410_GONE", False, 0))

        cls_no_em, ok_no_em, _ = classify_unpaywall_route("/v2/10.1038/nature12373")
        self.assertEqual((cls_no_em, ok_no_em), ("MISSING_EMAIL_422", False))

        cls_ok, ok_ok, lim_ok = classify_unpaywall_route(
            "/v2/10.1038/nature12373?email=alpalbayrak91@gmail.com", daily_used=79_999
        )
        self.assertEqual((cls_ok, ok_ok, lim_ok), ("SINGLETON_FREE_100K_DAY", True, 100_000))

        cls_cap, ok_cap, _ = classify_unpaywall_route(
            "/v2/10.1038/nature12373?email=alpalbayrak91@gmail.com", daily_used=80_000
        )
        self.assertEqual((cls_cap, ok_cap), ("LOCK80_THROTTLED", False))

        self.assertFalse(is_cacheable_scholarly_payload("europepmc", 200, {"version": "6.9"}))
        self.assertTrue(
            is_cacheable_scholarly_payload(
                "europepmc", 200, {"version": "6.9", "resultList": {"result": []}}
            )
        )

    def test_crn500_ablation_zero_guarded_429s_and_stalls(self) -> None:
        res = run_crn500_scholarly_hub_ablation(num_trials=500, seed=20261203)
        self.assertEqual(res["guarded_zenodo_false_stall_sec"], 0)
        self.assertGreater(res["naive_zenodo_false_stall_sec"], 150000)
        self.assertEqual(res["guarded_openalex_429s"], 0)
        self.assertGreater(res["naive_openalex_429s"], 10000)
        self.assertGreater(res["openalex_credit_saving_pct"], 50.0)
        self.assertEqual(res["guarded_hf_429s"], 0)
        self.assertGreater(res["naive_hf_429s"], 50000)
        self.assertEqual(res["guarded_crossref_429s"], 0)
        self.assertGreater(res["naive_crossref_429s"], 250)
        self.assertEqual(res["guarded_crossref_array_429s"], 0)
        self.assertEqual(res["naive_crossref_array_429s"], 500)


if __name__ == "__main__":
    unittest.main()
