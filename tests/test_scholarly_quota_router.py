# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
from __future__ import annotations

from pathlib import Path
import unittest

from drift_watch import (
    OPENALEX_CONTENT_PDF_COST_MICRO_USD,
    OPENALEX_FREE_DAILY_CAP_MICRO_USD,
    OPENALEX_LIST_FILTER_COST_MICRO_USD,
    OPENALEX_PACE_300S_CAP_MICRO_USD,
    SCHOLARLY_12_CATALOGS,
    Scholarly12CatalogRouter,
    arxiv_tou_admissible,
    counting_429_next_used,
    openalex_dual_clock_state,
    openalex_pipe_batch_plan,
    route_unpaywall_v2,
    whittle_priority_score,
    zero_cash_admissible,
)


class TestScholarly12CatalogRouter(unittest.TestCase):
    def test_catalog_inventory_and_zero_cash_invariants(self) -> None:
        expected = {
            "openalex",
            "crossref",
            "datacite",
            "zbmath_open",
            "europe_pmc",
            "semantic_scholar",
            "core_v3",
            "openaire_graph",
            "ncbi_eutils",
            "arxiv_api",
            "unpaywall_v2",
            "inspirehep",
        }
        self.assertEqual(set(SCHOLARLY_12_CATALOGS.keys()), expected)
        for cid, spec in SCHOLARLY_12_CATALOGS.items():
            self.assertEqual(spec.cash_cost_micro_usd, 0, cid)
            self.assertTrue(zero_cash_admissible(False, spec.cash_cost_micro_usd))
            self.assertTrue(spec.primary_doc_url.startswith("https://"), cid)
        self.assertFalse(zero_cash_admissible(False, OPENALEX_CONTENT_PDF_COST_MICRO_USD))
        self.assertTrue(zero_cash_admissible(True, OPENALEX_CONTENT_PDF_COST_MICRO_USD))

    def test_counting_429_livelock_vs_full_window_recovery(self) -> None:
        used = 15
        for eager_delay in (100, 1_000, 4_999):
            nxt = counting_429_next_used(used, eager_delay, 5_000)
            self.assertGreater(nxt, 15)
            self.assertGreater(nxt, used)
            used = nxt
        self.assertEqual(counting_429_next_used(used, 5_000, 5_000), 0)
        self.assertEqual(counting_429_next_used(used, 7_500, 5_000), 0)

        router = Scholarly12CatalogRouter()
        out = router.record_outcome(
            "inspirehep",
            operation="text_search",
            now_ms=10_000,
            http_status=429,
        )
        self.assertEqual(out["state"], "COUNTING_429_FULL_WINDOW_COOLDOWN")
        self.assertEqual(out["cooldown_until_ms"], 15_000)
        ok_early, reason_early = router.can_admit("inspirehep", operation="text_search", now_ms=14_999)
        self.assertFalse(ok_early)
        self.assertEqual(reason_early, "COOLDOWN_WINDOW_ACTIVE")
        ok_after, _ = router.can_admit("inspirehep", operation="text_search", now_ms=15_000)
        self.assertTrue(ok_after)

    def test_unpaywall_sept2026_410_sunset_redirect_and_email_guard(self) -> None:
        r_search = route_unpaywall_v2(True, "research@alplab.dev")
        self.assertEqual(r_search["code"], 1)
        self.assertEqual(r_search["target_catalog"], "openalex")

        r_no_email = route_unpaywall_v2(False, None)
        self.assertEqual(r_no_email["code"], 2)

        r_doi = route_unpaywall_v2(False, "research@alplab.dev")
        self.assertEqual(r_doi["code"], 0)

        router = Scholarly12CatalogRouter(polite_email="research@alplab.dev")
        sel = router.select_best_catalog(
            operation="text_search",
            now_ms=1_000,
            preferred_catalogs=["unpaywall_v2"],
        )
        self.assertTrue(sel["ok"])
        self.assertEqual(sel["redirected_from"], "unpaywall_v2")
        self.assertEqual(sel["selected_catalog"], "openalex")
        self.assertEqual(sel["rejected"]["unpaywall_v2"], "UNPAYWALL_V2_SEARCH_RETIRED_410_20260918")

    def test_openalex_false_zero_429_and_100doi_pipe_batching(self) -> None:
        self.assertEqual(
            openalex_dual_clock_state(99_900, 99_900, 100),
            (0, "ALLOW"),
        )
        self.assertEqual(
            openalex_dual_clock_state(250_000, 100_000, 100),
            (1, "PACE_WINDOW_COOLDOWN_300S"),
        )
        self.assertEqual(
            openalex_dual_clock_state(OPENALEX_FREE_DAILY_CAP_MICRO_USD, 0, 100),
            (2, "DAILY_EXHAUSTED_LOCK"),
        )

        dois = [f"https://doi.org/10.1007/s00186-023-{idx:05d}-4" for idx in range(135)]
        plan = openalex_pipe_batch_plan(dois)
        self.assertEqual(plan["unique_doi_count"], 135)
        self.assertEqual(plan["batch_count"], 2)
        self.assertEqual(plan["batch_cost_micro_usd"], 2 * OPENALEX_LIST_FILTER_COST_MICRO_USD)
        self.assertEqual(plan["naive_search_cost_micro_usd"], 135_000)
        self.assertEqual(plan["saved_micro_usd"], 134_800)

        router = Scholarly12CatalogRouter()
        r429 = router.record_outcome(
            "openalex",
            operation="text_search",
            now_ms=20_000,
            http_status=429,
        )
        self.assertEqual(r429["state"], "PACE_WINDOW_COOLDOWN_300S")
        self.assertEqual(r429["cooldown_ms"], 300_000)
        self.assertEqual(OPENALEX_PACE_300S_CAP_MICRO_USD, 100_000)

    def test_arxiv_single_conn_3s_etag_304_and_timeout_breaker(self) -> None:
        self.assertTrue(arxiv_tou_admissible(0, 3_000))
        self.assertFalse(arxiv_tou_admissible(0, 2_999))
        self.assertFalse(arxiv_tou_admissible(1, 5_000))
        self.assertLessEqual(whittle_priority_score(400, 80, 200), whittle_priority_score(500, 80, 100))

        router = Scholarly12CatalogRouter()
        out1 = router.record_outcome(
            "arxiv_api",
            operation="text_search",
            now_ms=10_000,
            http_status=200,
            resource_key="q:whittle",
            etag='"arxiv-etag-v1"',
            full_parse_tokens=1_500,
        )
        self.assertEqual(out1["parse_tokens_used"], 1_500)
        self.assertEqual(router.conditional_headers("arxiv_api", "q:whittle"), {"If-None-Match": '"arxiv-etag-v1"'})

        ok_2s, reason_2s = router.can_admit("arxiv_api", operation="text_search", now_ms=12_999)
        self.assertFalse(ok_2s)
        self.assertEqual(reason_2s, "ARXIV_TOU_3S_OR_SINGLE_CONN_BLOCK")

        ok_3s, _ = router.can_admit("arxiv_api", operation="text_search", now_ms=13_000)
        self.assertTrue(ok_3s)
        out304 = router.record_outcome(
            "arxiv_api",
            operation="text_search",
            now_ms=13_000,
            http_status=304,
            resource_key="q:whittle",
            full_parse_tokens=1_500,
        )
        self.assertTrue(out304["etag_hit"])
        self.assertEqual(out304["parse_tokens_used"], 0)

        router.record_outcome("europe_pmc", operation="text_search", now_ms=20_000, http_status=0, timed_out=True)
        self.assertTrue(router.can_admit("europe_pmc", operation="text_search", now_ms=20_100)[0])
        router.record_outcome("europe_pmc", operation="text_search", now_ms=20_200, http_status=0, timed_out=True)
        ok_epmc, reason_epmc = router.can_admit("europe_pmc", operation="text_search", now_ms=20_300)
        self.assertFalse(ok_epmc)
        self.assertEqual(reason_epmc, "TWO_STRIKE_TIMEOUT_BREAKER_OPEN")

    def test_zero_ascii36_and_strict_type_guards(self) -> None:
        repo_root = Path(__file__).resolve().parents[1]
        for rel in (
            "src/drift_watch/scholarly_quota_router.py",
            "formal/DriftWatchScholarly11CatalogSoundness.lean",
            "tests/test_scholarly_quota_router.py",
        ):
            raw = (repo_root / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), raw, rel)
        with self.assertRaises(TypeError):
            counting_429_next_used(True, 100, 5_000)
        with self.assertRaises(TypeError):
            zero_cash_admissible(1, 0)  # type: ignore[arg-type]


if __name__ == "__main__":
    unittest.main()
