# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit & red-team counterexample tests (CE-1..CE-4) for scholarly_hub_tariff_304_guard."""

from __future__ import annotations

from pathlib import Path
import unittest

from drift_watch.scholarly_hub_tariff_304_guard import (
    HF_ANON_API_QUOTA_5M,
    HF_ANON_RESOLVER_QUOTA_5M,
    HfDraft09RateLimit,
    OpenAlexRoutePlan,
    admit_openalex_dual_lock80,
    classify_and_optimize_openalex_path,
    effective_retry_after_sec,
    effective_upstream_call_units,
    evaluate_crossref_pool_admission,
    evaluate_scholarly_hub_response,
    parse_hf_draft09_headers,
    parse_rfc8941_ratelimit_list,
    resolve_cache_control_ttl_sec,
    resolve_reset_delta_sec,
    rewrite_hf_hub_route,
    run_crn500_scholarly_hub_ablation,
)


class TestScholarlyHubTariff304Guard(unittest.TestCase):  # noqa: PLR0904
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

    def test_reset_clock_epoch_ms_sec_vs_delta_disambiguation(self) -> None:
        self.assertEqual(resolve_reset_delta_sec(7688, 1796334712, cap_sec=10000), 7688)
        self.assertEqual(resolve_reset_delta_sec(7688, 1796334712, cap_sec=600), 600)
        self.assertEqual(resolve_reset_delta_sec(1796334770, 1796334710, cap_sec=600), 60)
        self.assertEqual(resolve_reset_delta_sec(1796334700, 1796334710, cap_sec=600), 0)
        # Millisecond epoch (t15 parity)
        self.assertEqual(resolve_reset_delta_sec(1796334710000, 1796334700, cap_sec=600), 10)

    def test_ce1_multi_bucket_rfc8941_weakest_link_and_duplicate_key_guard(self) -> None:
        # CE-1a: first bucket exhausted (t=12), second bucket healthy (t=3600) -> wait=12, NOT None/0 and NOT 3600
        r_1a = evaluate_scholarly_hub_response(
            "hf_hub",
            200,
            {"RateLimit": '"burst";r=0;t=12, "daily";r=450;t=3600'},
            now_epoch_sec=1796461898,
            cap_sec=600,
        )
        self.assertEqual(r_1a["action"], "BACKOFF_HF_DRAFT09")
        self.assertEqual(r_1a["wait_sec"], 12)
        self.assertEqual(r_1a["remaining"], 0)
        self.assertEqual(r_1a["bucket"], "burst")
        self.assertTrue(r_1a["budget_exhausted_paid_ops_blocked"])

        # CE-1b: first bucket healthy (r=450;t=5), second bucket exhausted (r=0;t=3600) -> wait=600 (capped)
        r_1b = evaluate_scholarly_hub_response(
            "hf_hub",
            200,
            {"RateLimit": '"burst";r=450;t=5, "daily";r=0;t=3600'},
            now_epoch_sec=1796461898,
            cap_sec=600,
        )
        self.assertEqual(r_1b["action"], "BACKOFF_HF_DRAFT09")
        self.assertEqual(r_1b["wait_sec"], 600)
        self.assertEqual(r_1b["remaining"], 0)
        self.assertEqual(r_1b["bucket"], "daily")

        # CE-1c: duplicate parameter key overwrite attack ("burst";r=0;t=12;r=450;t=5) rejected
        self.assertIsNone(parse_rfc8941_ratelimit_list('"burst";r=0;t=12;r=450;t=5'))
        self.assertIsNone(parse_hf_draft09_headers('"burst";r=0;t=12;r=450;t=5'))

    def test_ce2_rfc9111_cache_control_semicolon_quoted_smaxage_and_must_revalidate(self) -> None:
        self.assertEqual(
            resolve_cache_control_ttl_sec(200, {"cache-control": "max-age=14400"}, max_ttl_sec=14400),
            14400,
        )
        self.assertEqual(
            resolve_cache_control_ttl_sec(200, {"Cache-Control": 'public, max-age="14400"'}, max_ttl_sec=14400),
            14400,
        )
        # CE-2a..e: must never leak default_no_etag_ttl_sec=3600 when explicit 0 or bare must-revalidate is sent
        for zero_hdr in (
            "public, max-age=0; must-revalidate",
            "s-maxage=0",
            'public, max-age="0"',
            "public;max-age=0",
            "must-revalidate",
            "private, max-age=300",
            "no-store, max-age=300",
        ):
            self.assertEqual(
                resolve_cache_control_ttl_sec(
                    200, {"Cache-Control": zero_hdr}, default_no_etag_ttl_sec=3600, max_ttl_sec=14400
                ),
                0,
                msg=f"Failed zero-TTL invariant on {zero_hdr!r}",
            )
        # CE-2f: extension token x-private-hint=0 must not falsely match token 'private'
        self.assertEqual(
            resolve_cache_control_ttl_sec(
                200, {"Cache-Control": "public, max-age=7200, x-private-hint=0"}, max_ttl_sec=14400
            ),
            7200,
        )
        # Missing Cache-Control uses bounded default_no_etag_ttl_sec
        self.assertEqual(
            resolve_cache_control_ttl_sec(200, {}, default_no_etag_ttl_sec=3600, max_ttl_sec=14400),
            3600,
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

    def test_provider_304_vs_local_ttl_accounting(self) -> None:
        self.assertEqual(effective_upstream_call_units("github", False, 304), 0)
        self.assertEqual(effective_upstream_call_units("hf_hub", False, 304), 1)
        self.assertEqual(effective_upstream_call_units("zenodo", False, 200), 1)
        for prov in ("github", "hf_hub", "zenodo", "openalex", "crossref"):
            self.assertEqual(effective_upstream_call_units(prov, True, 200), 0)

    def test_ce3_openalex_case_ngrams_traversal_and_id_singleton_rewrites(self) -> None:
        # CE-3a: Case-insensitive entity root -> 0-credit SINGLETON
        p_case = classify_and_optimize_openalex_path("/Works/W2741809807?select=id,doi")
        self.assertEqual(p_case.operation_class, "SINGLETON")
        self.assertEqual(p_case.credits, 0)
        self.assertEqual(p_case.optimized_path, "/works/W2741809807?select=id%2Cdoi")

        # CE-3b: /works/W.../ngrams sub-resource is NOT a singleton (1 credit FILTER_LIST)
        p_ngrams = classify_and_optimize_openalex_path("/works/W2741809807/ngrams")
        self.assertEqual(p_ngrams.operation_class, "FILTER_LIST")
        self.assertEqual(p_ngrams.credits, 1)
        self.assertFalse(admit_openalex_dual_lock80(800, 100, p_ngrams.credits, has_api_key=False))

        # CE-3c / CE-3c+: URL-encoded path traversal rejected before Lock-80 bypass
        for trav in ("/works/..%2Fworks", "/works/..%2Fcontent%2FW2741809807", "/works/../content/W1.pdf"):
            with self.assertRaises(ValueError):
                classify_and_optimize_openalex_path(trav)

        # CE-3d & CE-3e: page=1 / per-page stripped during DOI, ORCID, PMID, OpenAlex-ID, ROR singleton rewrite
        p_doi_p1 = classify_and_optimize_openalex_path(
            "/works?filter=doi:10.5281/zenodo.24806973&page=1&select=id,title&api_key=oa_demo"
        )
        self.assertEqual(p_doi_p1.operation_class, "SINGLETON")
        self.assertEqual(p_doi_p1.credits, 0)
        self.assertTrue(p_doi_p1.rewritten)
        self.assertEqual(
            p_doi_p1.optimized_path,
            "/works/https://doi.org/10.5281/zenodo.24806973?select=id%2Ctitle&api_key=oa_demo",
        )

        p_sdoi_p1 = classify_and_optimize_openalex_path(
            "/works?search=10.5281/zenodo.24780738&page=1&rerank=true"
        )
        self.assertEqual(p_sdoi_p1.operation_class, "SINGLETON")
        self.assertEqual(p_sdoi_p1.credits, 0)

        p_orcid = classify_and_optimize_openalex_path(
            "/authors?filter=orcid:0009-0008-9737-4477&per-page=1"
        )
        self.assertEqual(p_orcid.operation_class, "SINGLETON")
        self.assertEqual(p_orcid.credits, 0)
        self.assertEqual(p_orcid.optimized_path, "/authors/https://orcid.org/0009-0008-9737-4477")

        p_pmid = classify_and_optimize_openalex_path("/works?filter=pmid:12345678")
        self.assertEqual(p_pmid.operation_class, "SINGLETON")
        self.assertEqual(p_pmid.credits, 0)
        self.assertEqual(p_pmid.optimized_path, "/works/pmid:12345678")

        p_oaid = classify_and_optimize_openalex_path("/works?filter=openalex:W2741809807")
        self.assertEqual(p_oaid.operation_class, "SINGLETON")
        self.assertEqual(p_oaid.credits, 0)
        self.assertEqual(p_oaid.optimized_path, "/works/W2741809807")

        p_ror = classify_and_optimize_openalex_path("/institutions?filter=ror:042nb2s44")
        self.assertEqual(p_ror.operation_class, "SINGLETON")
        self.assertEqual(p_ror.credits, 0)
        self.assertEqual(p_ror.optimized_path, "/institutions/https://ror.org/042nb2s44")

    def test_ce4_strict_bool_and_int_type_guards(self) -> None:
        with self.assertRaises(TypeError):
            effective_retry_after_sec(429, True, 600)
        with self.assertRaises(TypeError):
            effective_upstream_call_units("github", 1, 200)  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            classify_and_optimize_openalex_path("/works", allow_rerank=1)  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            run_crn500_scholarly_hub_ablation(num_trials=5, seed=True)
        with self.assertRaises(TypeError):
            HfDraft09RateLimit("api", remaining=False, reset_sec=10)
        with self.assertRaises(TypeError):
            OpenAlexRoutePlan("/works", "SINGLETON", credits=0, cost_micro_usd=0, rewritten=1)  # type: ignore[arg-type]

    def test_openalex_tiered_lock80_and_zero_credit_exhausted_passthrough(self) -> None:
        self.assertTrue(admit_openalex_dual_lock80(1000, 1000, 0, has_api_key=False))
        self.assertTrue(admit_openalex_dual_lock80(9999, 950, 0, has_api_key=True))
        self.assertTrue(admit_openalex_dual_lock80(799, 799, 1, has_api_key=False))
        self.assertFalse(admit_openalex_dual_lock80(800, 100, 1, has_api_key=False))
        self.assertTrue(admit_openalex_dual_lock80(7990, 790, 10, has_api_key=True))
        self.assertFalse(admit_openalex_dual_lock80(8000, 795, 10, has_api_key=True))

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

    def test_crossref_public_vs_polite_pool_and_crn500_and_kural3_hygiene(self) -> None:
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

        res = run_crn500_scholarly_hub_ablation(num_trials=500, seed=20261203)
        self.assertEqual(res["guarded_zenodo_false_stall_sec"], 0)
        self.assertEqual(res["guarded_openalex_429s"], 0)
        self.assertGreater(res["openalex_credit_saving_pct"], 55.0)
        self.assertEqual(res["guarded_hf_429s"], 0)
        self.assertEqual(res["guarded_crossref_429s"], 0)

        repo_root = Path(__file__).resolve().parents[1]
        for rel in (
            "src/drift_watch/scholarly_hub_tariff_304_guard.py",
            "tests/test_scholarly_hub_tariff_304_guard.py",
            "formal/DriftWatchScholarlyHubTariff304Soundness.lean",
        ):
            txt = (repo_root / rel).read_text(encoding="utf-8")
            self.assertEqual(txt.count(chr(36)), 0, f"ASCII-36 found in {rel}")


if __name__ == "__main__":
    unittest.main()
