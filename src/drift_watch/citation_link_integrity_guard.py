# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Citation, Archival DOI & Registry Link-Integrity Drift Guard for Research Repositories.

Detects four real-world reproducibility link-drift failure modes missed by naive HTTP-200 checks:
1. Cross-entity or resource-type DOI misattribution (e.g., a concept DOI redirecting to a
   publication preprint when a software repository archive was cited).
2. Superseded Zenodo version drift (pinned record ID strictly older than the latest version
   resolved under the parent concept DOI).
3. SPA soft-404 registry drift (an HTML shell endpoint returning HTTP 200 text/html while
   the backing JSON entry endpoint returns HTTP 404 or mismatched entry metadata).
4. Release-tag vs. repository manifest SemVer drift and unmerged upstream PR state drift.
"""

from __future__ import annotations

from dataclasses import dataclass
import re
from typing import Any, Dict, List, Sequence, Tuple

from .merkle_transparency import Rfc6962MerkleAccumulator, jcs_canonical_str
from .weyl_scheduler import require_strict_int

_SEMVER_RE = re.compile(r"^v?(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)(?:\Z)")
_ZENODO_RECORD_RE = re.compile(r"^https://zenodo\.org/records/([1-9][0-9]*)(?:/(?:\Z)|(?:\Z))")


@dataclass(frozen=True)
class ZenodoCitationObservation:
    citation_id: str
    cited_doi: str
    expected_resource_kind: str  # "software" | "dataset" | "preprint"
    expected_entity_slug: str
    http_status: int
    resolved_record_url: str
    resolved_resource_kind: str
    resolved_entity_slug: str
    cited_record_id: int
    latest_record_id: int
    concept_record_id: int


@dataclass(frozen=True)
class ZenodoCitationVerdict:
    citation_id: str
    allowed: bool
    verdict: str  # "CANONICAL_OK" | "HTTP_BROKEN" | "MISATTRIBUTED_ENTITY" | "SUPERSEDED_VERSION"
    resolved_record_id: int
    latest_record_id: int


@dataclass(frozen=True)
class SpaRegistryProbeObservation:
    entry_id: str
    html_shell_status: int
    api_json_status: int
    api_content_type: str
    payload_entry_id: str


@dataclass(frozen=True)
class SpaRegistryProbeVerdict:
    entry_id: str
    naive_http200_admits: bool
    dual_probe_valid: bool
    verdict: str  # "VERIFIED_JSON_ENTRY" | "SPA_SOFT_404_BLOCKED" | "HTTP_ERROR_BLOCKED"


@dataclass(frozen=True)
class UpstreamPullRequestState:
    repo_slug: str
    pr_number: int
    http_status: int
    is_merged: bool
    is_closed: bool
    approving_review_count: int


def parse_strict_semver_tuple(version_text: str) -> Tuple[int, int, int]:
    """Parse 'vX.Y.Z' or 'X.Y.Z' into an exact integer triple (major, minor, patch)."""
    if not isinstance(version_text, str):
        raise TypeError("version_text must be str")
    m = _SEMVER_RE.match(version_text.strip())
    if m is None:
        raise ValueError(f"Invalid strict SemVer string: {version_text!r}")
    return (int(m.group(1)), int(m.group(2)), int(m.group(3)))


def extract_zenodo_record_id(resolved_url: str) -> int:
    """Extract numeric Zenodo record ID from a canonical https://zenodo.org/records/<id> URL."""
    if not isinstance(resolved_url, str):
        raise TypeError("resolved_url must be str")
    m = _ZENODO_RECORD_RE.match(resolved_url.strip())
    if m is None:
        raise ValueError(f"Invalid Zenodo record URL: {resolved_url!r}")
    return int(m.group(1))


def evaluate_zenodo_citation_guard(obs: ZenodoCitationObservation) -> ZenodoCitationVerdict:
    """Fail-closed Zenodo DOI citation evaluator preventing concept-DOI misattribution & stale versions."""
    status = require_strict_int(obs.http_status, "http_status")
    cited_id = require_strict_int(obs.cited_record_id, "cited_record_id")
    latest_id = require_strict_int(obs.latest_record_id, "latest_record_id")
    _ = require_strict_int(obs.concept_record_id, "concept_record_id")
    if cited_id <= 0 or latest_id <= 0:
        raise ValueError("Zenodo record IDs must be positive integers")

    if status != 200:
        return ZenodoCitationVerdict(
            citation_id=obs.citation_id,
            allowed=False,
            verdict="HTTP_BROKEN",
            resolved_record_id=cited_id,
            latest_record_id=latest_id,
        )

    url_record_id = extract_zenodo_record_id(obs.resolved_record_url)
    slug_ok = (
        bool(obs.expected_entity_slug.strip())
        and obs.expected_entity_slug.strip().lower() == obs.resolved_entity_slug.strip().lower()
    )
    kind_ok = obs.expected_resource_kind.strip().lower() == obs.resolved_resource_kind.strip().lower()

    if not kind_ok or not slug_ok:
        return ZenodoCitationVerdict(
            citation_id=obs.citation_id,
            allowed=False,
            verdict="MISATTRIBUTED_ENTITY",
            resolved_record_id=url_record_id,
            latest_record_id=latest_id,
        )

    if cited_id != latest_id or url_record_id != latest_id:
        return ZenodoCitationVerdict(
            citation_id=obs.citation_id,
            allowed=False,
            verdict="SUPERSEDED_VERSION",
            resolved_record_id=url_record_id,
            latest_record_id=latest_id,
        )

    return ZenodoCitationVerdict(
        citation_id=obs.citation_id,
        allowed=True,
        verdict="CANONICAL_OK",
        resolved_record_id=url_record_id,
        latest_record_id=latest_id,
    )


def evaluate_spa_registry_dual_probe(obs: SpaRegistryProbeObservation) -> SpaRegistryProbeVerdict:
    """Detect SPA-masked 404 badges where static HTML returns 200 but JSON API returns 404/mismatch."""
    html_st = require_strict_int(obs.html_shell_status, "html_shell_status")
    json_st = require_strict_int(obs.api_json_status, "api_json_status")
    naive_ok = html_st == 200
    ctype = obs.api_content_type.split(";")[0].strip().lower()
    is_json_ctype = ctype == "application/json"
    id_matches = bool(obs.entry_id.strip()) and (obs.entry_id.strip() == obs.payload_entry_id.strip())

    if html_st == 200 and json_st == 200 and is_json_ctype and id_matches:
        return SpaRegistryProbeVerdict(
            entry_id=obs.entry_id,
            naive_http200_admits=naive_ok,
            dual_probe_valid=True,
            verdict="VERIFIED_JSON_ENTRY",
        )

    if html_st == 200:
        return SpaRegistryProbeVerdict(
            entry_id=obs.entry_id,
            naive_http200_admits=True,
            dual_probe_valid=False,
            verdict="SPA_SOFT_404_BLOCKED",
        )

    return SpaRegistryProbeVerdict(
        entry_id=obs.entry_id,
        naive_http200_admits=False,
        dual_probe_valid=False,
        verdict="HTTP_ERROR_BLOCKED",
    )


def classify_upstream_pr_state(state: UpstreamPullRequestState) -> str:
    """Classify upstream PR status without conflating reviewer-approved open PRs with merged PRs."""
    http_st = require_strict_int(state.http_status, "http_status")
    pr_num = require_strict_int(state.pr_number, "pr_number")
    approvals = require_strict_int(state.approving_review_count, "approving_review_count")
    if pr_num <= 0 or approvals < 0:
        raise ValueError("Invalid PR number or review count")
    if not isinstance(state.is_merged, bool) or not isinstance(state.is_closed, bool):
        raise TypeError("is_merged and is_closed must be strict bool")

    if http_st != 200:
        return "PR_UNREACHABLE"
    if state.is_merged:
        return "MERGED"
    if state.is_closed:
        return "CLOSED_UNMERGED"
    if approvals >= 1:
        return "OPEN_REVIEW_APPROVED"
    return "OPEN_PENDING_REVIEW"


def evaluate_release_manifest_parity(release_tag: str, manifest_version: str) -> Dict[str, Any]:
    """Compare GitHub latest release tag against pyproject.toml / CITATION.cff version string."""
    rel_tuple = parse_strict_semver_tuple(release_tag)
    man_tuple = parse_strict_semver_tuple(manifest_version)
    aligned = rel_tuple == man_tuple
    return {
        "aligned": aligned,
        "release_semver": rel_tuple,
        "manifest_semver": man_tuple,
        "status": "ALIGNED" if aligned else "VERSION_DRIFT",
    }


def build_link_integrity_merkle_audit(
    zenodo_obs: Sequence[ZenodoCitationObservation],
    spa_obs: Sequence[SpaRegistryProbeObservation],
    pr_obs: Sequence[UpstreamPullRequestState],
    version_pairs: Sequence[Tuple[str, str, str]],
) -> Dict[str, Any]:
    """Evaluate a repository citation manifest and seal an RFC 6962 Merkle audit summary."""
    acc = Rfc6962MerkleAccumulator()
    misattributed = 0
    superseded = 0
    http_broken = 0
    spa_soft_404 = 0
    version_drift = 0

    zenodo_verdicts: List[Dict[str, Any]] = []
    for z in zenodo_obs:
        zv = evaluate_zenodo_citation_guard(z)
        if zv.verdict == "MISATTRIBUTED_ENTITY":
            misattributed += 1
        elif zv.verdict == "SUPERSEDED_VERSION":
            superseded += 1
        elif zv.verdict == "HTTP_BROKEN":
            http_broken += 1
        row = {
            "kind": "zenodo",
            "id": zv.citation_id,
            "allowed": zv.allowed,
            "verdict": zv.verdict,
            "resolved_record_id": zv.resolved_record_id,
            "latest_record_id": zv.latest_record_id,
        }
        zenodo_verdicts.append(row)
        acc.append_jcs(row)

    spa_verdicts: List[Dict[str, Any]] = []
    for s in spa_obs:
        sv = evaluate_spa_registry_dual_probe(s)
        if sv.verdict == "SPA_SOFT_404_BLOCKED":
            spa_soft_404 += 1
        elif sv.verdict == "HTTP_ERROR_BLOCKED":
            http_broken += 1
        row = {
            "kind": "spa_registry",
            "id": sv.entry_id,
            "naive_http200_admits": sv.naive_http200_admits,
            "dual_probe_valid": sv.dual_probe_valid,
            "verdict": sv.verdict,
        }
        spa_verdicts.append(row)
        acc.append_jcs(row)

    pr_verdicts: List[Dict[str, Any]] = []
    for p in pr_obs:
        cls = classify_upstream_pr_state(p)
        if cls == "PR_UNREACHABLE":
            http_broken += 1
        row = {
            "kind": "upstream_pr",
            "repo": p.repo_slug,
            "pr": p.pr_number,
            "classification": cls,
        }
        pr_verdicts.append(row)
        acc.append_jcs(row)

    parity_verdicts: List[Dict[str, Any]] = []
    for repo_slug, rel_tag, man_ver in version_pairs:
        pv = evaluate_release_manifest_parity(rel_tag, man_ver)
        if not pv["aligned"]:
            version_drift += 1
        row = {
            "kind": "release_manifest_parity",
            "repo": repo_slug,
            "aligned": pv["aligned"],
            "status": pv["status"],
        }
        parity_verdicts.append(row)
        acc.append_jcs(row)

    approved = (
        misattributed == 0
        and superseded == 0
        and http_broken == 0
        and spa_soft_404 == 0
        and version_drift == 0
    )
    root_hex = acc.root_hash().hex()
    summary = {
        "approved": approved,
        "counts": {
            "misattributed_entity": misattributed,
            "superseded_version": superseded,
            "http_broken": http_broken,
            "spa_soft_404": spa_soft_404,
            "version_drift": version_drift,
        },
        "leaf_count": acc.size,
        "merkle_root_hex": root_hex,
        "zenodo_verdicts": zenodo_verdicts,
        "spa_verdicts": spa_verdicts,
        "pr_verdicts": pr_verdicts,
        "parity_verdicts": parity_verdicts,
    }
    summary["jcs_canonical"] = jcs_canonical_str(
        {
            "approved": approved,
            "counts": summary["counts"],
            "leaf_count": acc.size,
            "merkle_root_hex": root_hex,
        }
    )
    return summary
