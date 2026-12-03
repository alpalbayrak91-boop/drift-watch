# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for GitHub Shared-NAT HTTP 403/429, Search Cliff & ETag 304 Guard."""

from __future__ import annotations

import unittest

from drift_watch.github_nat_ratelimit_304_guard import (
    GITHUB_AUTH_CORE_LOCK80_PER_HR,
    GITHUB_SECONDARY_MIN_WAIT_SEC,
    GITHUB_UNAUTH_CORE_LOCK80_PER_HR,
    classify_github_resource,
    compute_github_403_429_wait_sec,
    compute_graphql_coalesced_savings,
    compute_primary_cost_on_status,
    compute_rest_secondary_points,
    compute_secondary_403_wait_sec,
    evaluate_github_preflight,
    lock80_allows,
    run_crn500_github_nat_304_ablation,
)


class TestGitHubNatRateLimit304Guard(unittest.TestCase):
    def test_unauth_nat_cliff_blocks_at_lock80_48_of_60(self) -> None:
        allow_47 = evaluate_github_preflight(
            "/repos/alpalbayrak91-boop/drift-watch/pulls",
            authenticated=False,
            primary_used=47,
        )
        self.assertTrue(allow_47.allowed)
        self.assertEqual(allow_47.lock80_ceiling, GITHUB_UNAUTH_CORE_LOCK80_PER_HR)

        block_48 = evaluate_github_preflight(
            "/repos/alpalbayrak91-boop/drift-watch/pulls",
            authenticated=False,
            primary_used=48,
        )
        self.assertFalse(block_48.allowed)
        self.assertEqual(block_48.action, "DEFER_PRIMARY_LOCK80_CLIFF")

    def test_code_search_strictly_requires_authentication(self) -> None:
        unauth = evaluate_github_preflight("/search/code?q=Lock80", authenticated=False)
        self.assertFalse(unauth.allowed)
        self.assertEqual(unauth.action, "REJECT_CODE_SEARCH_REQUIRES_AUTH")
        self.assertEqual(unauth.projected_primary_cost, 0)

        auth_ok = evaluate_github_preflight(
            "/search/code?q=Lock80",
            authenticated=True,
            primary_used=7,
        )
        self.assertTrue(auth_ok.allowed)
        self.assertEqual(auth_ok.lock80_ceiling, 8)

        auth_block = evaluate_github_preflight(
            "/search/code?q=Lock80",
            authenticated=True,
            primary_used=8,
        )
        self.assertFalse(auth_block.allowed)

    def test_conditional_etag_304_charges_zero_primary_units(self) -> None:
        self.assertEqual(compute_primary_cost_on_status(304, graphql_cost=1), 0)
        self.assertEqual(compute_primary_cost_on_status(200, graphql_cost=1), 1)
        dec = evaluate_github_preflight(
            "/repos/alpalbayrak91-boop/drift-watch/commits/main/status",
            authenticated=True,
            cached_etag='W/"abc123"',
            primary_used=100,
        )
        self.assertTrue(dec.allowed)
        self.assertTrue(dec.use_conditional_etag)
        self.assertEqual(dec.action, "ALLOW_CONDITIONAL_ETAG")
        self.assertEqual(dec.lock80_ceiling, GITHUB_AUTH_CORE_LOCK80_PER_HR)

    def test_403_429_precedence_retry_after_then_reset_then_secondary_60s(self) -> None:
        w_ra, src_ra = compute_github_403_429_wait_sec(
            {"Retry-After": "90", "X-RateLimit-Remaining": "0", "X-RateLimit-Reset": "2000"},
            now_utc_sec=1000,
        )
        self.assertEqual((w_ra, src_ra), (90, "RETRY_AFTER"))

        w_pri, src_pri = compute_github_403_429_wait_sec(
            {"X-RateLimit-Remaining": "0", "X-RateLimit-Reset": "1425"},
            now_utc_sec=1000,
        )
        self.assertEqual((w_pri, src_pri), (425, "PRIMARY_RESET_EPOCH"))

        w_sec0, src_sec0 = compute_github_403_429_wait_sec(
            {"X-RateLimit-Remaining": "4200"},
            now_utc_sec=1000,
            attempt=0,
        )
        self.assertEqual((w_sec0, src_sec0), (GITHUB_SECONDARY_MIN_WAIT_SEC, "SECONDARY_MIN_60S_BACKOFF"))
        self.assertLessEqual(
            compute_secondary_403_wait_sec(1, 3600),
            compute_secondary_403_wait_sec(2, 3600),
        )

    def test_secondary_points_concurrency_and_graphql_coalescing(self) -> None:
        self.assertEqual(compute_rest_secondary_points("GET"), 1)
        self.assertEqual(compute_rest_secondary_points("POST"), 5)
        self.assertEqual(compute_graphql_coalesced_savings(3, 1), 2)
        self.assertEqual(classify_github_resource("/graphql"), "graphql")

        conc_block = evaluate_github_preflight(
            "/repos/alpalbayrak91-boop/drift-watch/pulls",
            authenticated=True,
            in_flight_concurrent=80,
        )
        self.assertFalse(conc_block.allowed)
        self.assertEqual(conc_block.action, "DEFER_SECONDARY_CONCURRENCY_LOCK80")

        mut_block = evaluate_github_preflight(
            "/repos/alpalbayrak91-boop/drift-watch/issues",
            method="POST",
            authenticated=True,
            secondary_points_used_min=716,
        )
        self.assertFalse(mut_block.allowed)
        self.assertEqual(mut_block.action, "DEFER_SECONDARY_REST_POINTS_LOCK80")
        self.assertTrue(lock80_allows(720, 900))
        self.assertFalse(lock80_allows(721, 900))

    def test_crn500_shared_nat_ablation_eliminates_all_403_lockouts(self) -> None:
        res = run_crn500_github_nat_304_ablation(500)
        self.assertEqual(res["seeds"], 500)
        self.assertGreater(res["naive_403_lockouts"], 15_000)
        self.assertEqual(res["guarded_403_lockouts"], 0)
        self.assertGreater(res["naive_wasted_unauth_code_search"], 1_000)
        self.assertEqual(res["guarded_wasted_unauth_code_search"], 0)
        self.assertGreater(res["guarded_304_hits"], 5_000)
        self.assertLess(res["guarded_primary_units"], res["naive_primary_units"])


if __name__ == "__main__":
    unittest.main()
