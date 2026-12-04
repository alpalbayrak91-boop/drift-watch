# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit and differential conformance tests for citation_link_integrity_guard."""

from __future__ import annotations

import pathlib
import random
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from drift_watch.citation_link_integrity_guard import (  # noqa: E402
    SpaRegistryProbeObservation,
    UpstreamPullRequestState,
    ZenodoCitationObservation,
    build_link_integrity_merkle_audit,
    classify_upstream_pr_state,
    evaluate_release_manifest_parity,
    evaluate_spa_registry_dual_probe,
    evaluate_zenodo_citation_guard,
    extract_zenodo_record_id,
    parse_strict_semver_tuple,
)


class CitationLinkIntegrityGuardTests(unittest.TestCase):
    def test_01_blocks_cross_entity_concept_doi_misattribution(self) -> None:
        obs = ZenodoCitationObservation(
            citation_id="CIT-MISATTR-1",
            cited_doi="10.5281/zenodo.24734250",
            expected_resource_kind="software",
            expected_entity_slug="proofgate",
            http_status=200,
            resolved_record_url="https://zenodo.org/records/24735880",
            resolved_resource_kind="preprint",
            resolved_entity_slug="erdos-gyarfas-power-of-two-cycles",
            cited_record_id=24734250,
            latest_record_id=24735880,
            concept_record_id=24734250,
        )
        verdict = evaluate_zenodo_citation_guard(obs)
        self.assertFalse(verdict.allowed)
        self.assertEqual(verdict.verdict, "MISATTRIBUTED_ENTITY")
        self.assertEqual(verdict.resolved_record_id, 24735880)

    def test_02_detects_superseded_zenodo_record_drift(self) -> None:
        stale_obs = ZenodoCitationObservation(
            citation_id="CIT-STALE-1",
            cited_doi="10.5281/zenodo.24748198",
            expected_resource_kind="preprint",
            expected_entity_slug="graphs-without-cycles-divisible-by-four",
            http_status=200,
            resolved_record_url="https://zenodo.org/records/24748198",
            resolved_resource_kind="preprint",
            resolved_entity_slug="graphs-without-cycles-divisible-by-four",
            cited_record_id=24748198,
            latest_record_id=24806973,
            concept_record_id=24741650,
        )
        v_stale = evaluate_zenodo_citation_guard(stale_obs)
        self.assertFalse(v_stale.allowed)
        self.assertEqual(v_stale.verdict, "SUPERSEDED_VERSION")

        fresh_obs = ZenodoCitationObservation(
            citation_id="CIT-FRESH-1",
            cited_doi="10.5281/zenodo.24806973",
            expected_resource_kind="preprint",
            expected_entity_slug="graphs-without-cycles-divisible-by-four",
            http_status=200,
            resolved_record_url="https://zenodo.org/records/24806973",
            resolved_resource_kind="preprint",
            resolved_entity_slug="graphs-without-cycles-divisible-by-four",
            cited_record_id=24806973,
            latest_record_id=24806973,
            concept_record_id=24741650,
        )
        v_fresh = evaluate_zenodo_citation_guard(fresh_obs)
        self.assertTrue(v_fresh.allowed)
        self.assertEqual(v_fresh.verdict, "CANONICAL_OK")

    def test_03_blocks_spa_soft_404_registry_badges(self) -> None:
        ghost = SpaRegistryProbeObservation(
            entry_id="REG-2026-11-26-000062",
            html_shell_status=200,
            api_json_status=404,
            api_content_type="text/html; charset=utf-8",
            payload_entry_id="",
        )
        vg = evaluate_spa_registry_dual_probe(ghost)
        self.assertTrue(vg.naive_http200_admits)
        self.assertFalse(vg.dual_probe_valid)
        self.assertEqual(vg.verdict, "SPA_SOFT_404_BLOCKED")

        valid = SpaRegistryProbeObservation(
            entry_id="REG-2026-12-03-000062",
            html_shell_status=200,
            api_json_status=200,
            api_content_type="application/json; charset=utf-8",
            payload_entry_id="REG-2026-12-03-000062",
        )
        vv = evaluate_spa_registry_dual_probe(valid)
        self.assertTrue(vv.dual_probe_valid)
        self.assertEqual(vv.verdict, "VERIFIED_JSON_ENTRY")

    def test_04_upstream_pr_open_approved_never_conflated_with_merged(self) -> None:
        open_approved = UpstreamPullRequestState(
            repo_slug="google-deepmind/formal-conjectures",
            pr_number=8917,
            http_status=200,
            is_merged=False,
            is_closed=False,
            approving_review_count=1,
        )
        self.assertEqual(classify_upstream_pr_state(open_approved), "OPEN_REVIEW_APPROVED")

        merged_pr = UpstreamPullRequestState(
            repo_slug="teorth/erdosproblems",
            pr_number=560,
            http_status=200,
            is_merged=True,
            is_closed=True,
            approving_review_count=1,
        )
        self.assertEqual(classify_upstream_pr_state(merged_pr), "MERGED")

    def test_05_release_manifest_semver_parity_and_strict_types(self) -> None:
        self.assertEqual(parse_strict_semver_tuple("v2.9.0"), (2, 9, 0))
        drift = evaluate_release_manifest_parity("v2.9.0", "2.1.0")
        self.assertFalse(drift["aligned"])
        self.assertEqual(drift["status"], "VERSION_DRIFT")

        aligned = evaluate_release_manifest_parity("v2.0.0", "2.0.0")
        self.assertTrue(aligned["aligned"])
        self.assertEqual(extract_zenodo_record_id("https://zenodo.org/records/24729216"), 24729216)

        with self.assertRaises(TypeError):
            classify_upstream_pr_state(
                UpstreamPullRequestState("org/repo", True, 200, False, False, 0)  # type: ignore[arg-type]
            )

    def test_06_merkle_batch_audit_and_random_differential_spec_conformance(self) -> None:
        clean_audit = build_link_integrity_merkle_audit(
            zenodo_obs=[
                ZenodoCitationObservation(
                    "Z1",
                    "10.5281/zenodo.24729216",
                    "software",
                    "erdos-kucuk-degerler",
                    200,
                    "https://zenodo.org/records/24729216",
                    "software",
                    "erdos-kucuk-degerler",
                    24729216,
                    24729216,
                    24457109,
                )
            ],
            spa_obs=[
                SpaRegistryProbeObservation(
                    "ENTRY-1",
                    200,
                    200,
                    "application/json",
                    "ENTRY-1",
                )
            ],
            pr_obs=[
                UpstreamPullRequestState("alpalbayrak91-boop/drift-watch", 16, 200, True, True, 1)
            ],
            version_pairs=[("wheelcap", "v2.0.0", "2.0.0")],
        )
        self.assertTrue(clean_audit["approved"])
        self.assertEqual(clean_audit["leaf_count"], 4)
        self.assertEqual(len(clean_audit["merkle_root_hex"]), 64)

        rng = random.Random(20261204)
        kinds = ["software", "dataset", "preprint"]
        slugs = ["alpha-tool", "beta-paper"]
        for i in range(500):
            st = rng.choice([200, 404, 503])
            ek = rng.choice(kinds)
            rk = rng.choice(kinds)
            es = rng.choice(slugs)
            rs = rng.choice(slugs)
            latest = rng.randint(1000, 1010)
            cited = rng.randint(995, latest)
            obs = ZenodoCitationObservation(
                citation_id=f"R-{i}",
                cited_doi=f"10.5281/zenodo.{cited}",
                expected_resource_kind=ek,
                expected_entity_slug=es,
                http_status=st,
                resolved_record_url=f"https://zenodo.org/records/{cited}",
                resolved_resource_kind=rk,
                resolved_entity_slug=rs,
                cited_record_id=cited,
                latest_record_id=latest,
                concept_record_id=900,
            )
            res = evaluate_zenodo_citation_guard(obs)
            spec_ok = (st == 200) and (ek == rk) and (es == rs) and (cited == latest)
            self.assertEqual(res.allowed, spec_ok)


if __name__ == "__main__":
    unittest.main()
