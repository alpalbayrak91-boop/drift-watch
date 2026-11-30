# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
r"""12-catalog zero-cash scholarly API quota router, counting-429 guard, and ETag cache.

Extends multi-catalog scholarly API routing across 12 verified open-science endpoints
(OpenAlex, Crossref, DataCite, zbMATH Open, Europe PMC, Semantic Scholar Academic Graph,
CORE v3, OpenAIRE Graph, NCBI E-utilities, arXiv Legacy API/OAI-PMH, Unpaywall v2, and
INSPIRE-HEP REST API) with:

1. Counting-429 sliding-window livelock prevention (INSPIRE-HEP 15 req/5s and OpenAIRE
   1h sliding window where blocked HTTP 429 calls still increment window usage).
2. Unpaywall Sept 18, 2026 ``/v2/search`` HTTP 410 Gone sunset redirect to OpenAlex
   list+filter or zero-cash Crossref/Europe PMC.
3. OpenAlex post-2026-11-03 dual-clock accounting (1,000,000 micro-USD/day free key cap
   separated from 100,000 micro-USD/300s first-dollar pace window to prevent false-zero
   ``X-RateLimit-Remaining: 0`` eternal lockouts) and 100-DOI pipe-batch planning.
4. arXiv Terms of Use single-connection exclusivity and >= 3,000 ms spacing guard.
5. RFC 9110 strong ETag ``If-None-Match`` ``304 Not Modified`` zero-parse-token cache,
   2-strike consecutive timeout circuit breaker, discrete Whittle priority index, and
   RFC 8785 JCS SHA-256 deterministic audit receipts.

Backed by 12 Pure-Init Lean 4 theorems in ``formal/DriftWatchScholarly11CatalogSoundness.lean``.
"""
from __future__ import annotations

import hashlib
import re
from dataclasses import dataclass
from typing import Any

from .merkle_transparency import jcs_canonical_bytes
from .weyl_scheduler import validate_rfc9110_etag

EMAIL_SIMPLE_RE = re.compile(r"\A[A-Za-z0-9._%+\-]+@[A-Za-z0-9.\-]+\.[A-Za-z]{2,24}\Z")
DOI_NORM_RE = re.compile(r"\A10\.[0-9]{4,9}/[^\s" + "|\"<>]{1,200}\Z")

OPENALEX_FREE_DAILY_CAP_MICRO_USD = 1_000_000
OPENALEX_NOKEY_DAILY_CAP_MICRO_USD = 100_000
OPENALEX_PACE_300S_CAP_MICRO_USD = 100_000
OPENALEX_LIST_FILTER_COST_MICRO_USD = 100
OPENALEX_SEARCH_COST_MICRO_USD = 1_000
OPENALEX_CONTENT_PDF_COST_MICRO_USD = 10_000
ARXIV_MIN_INTERVAL_MS = 3_000


def _exact_int(value: Any, name: str) -> int:
    if type(value) is not int:
        raise TypeError(f"{name} must be an exact int, got {type(value).__name__}")
    return value


def _exact_bool(value: Any, name: str) -> bool:
    if type(value) is not bool:
        raise TypeError(f"{name} must be an exact bool, got {type(value).__name__}")
    return value


@dataclass(frozen=True)
class ScholarlyCatalogSpec:
    catalog_id: str
    display_name: str
    base_url: str
    auth_mode: str
    window_ms: int
    max_requests_per_window: int
    max_concurrency: int
    min_interval_ms: int
    counting_429: bool
    cash_cost_micro_usd: int
    credit_cost_micro_usd: int
    supports_doi_lookup: bool
    supports_text_search: bool
    supports_oa_pdf_locator: bool
    retired_search_410: bool
    license_tag: str
    primary_doc_url: str


SCHOLARLY_12_CATALOGS: dict[str, ScholarlyCatalogSpec] = {
    "openalex": ScholarlyCatalogSpec(
        catalog_id="openalex",
        display_name="OpenAlex REST API (Free Key Polite Tier)",
        base_url="https://api.openalex.org",
        auth_mode="api_key_free_1usd_daily_credit",
        window_ms=1_000,
        max_requests_per_window=30,
        max_concurrency=8,
        min_interval_ms=0,
        counting_429=False,
        cash_cost_micro_usd=0,
        credit_cost_micro_usd=OPENALEX_LIST_FILTER_COST_MICRO_USD,
        supports_doi_lookup=True,
        supports_text_search=True,
        supports_oa_pdf_locator=True,
        retired_search_410=False,
        license_tag="CC0-1.0",
        primary_doc_url="https://help.openalex.org/access/pricing/",
    ),
    "crossref": ScholarlyCatalogSpec(
        catalog_id="crossref",
        display_name="Crossref REST API (Polite Pool mailto)",
        base_url="https://api.crossref.org",
        auth_mode="polite_mailto",
        window_ms=1_000,
        max_requests_per_window=10,
        max_concurrency=3,
        min_interval_ms=0,
        counting_429=False,
        cash_cost_micro_usd=0,
        credit_cost_micro_usd=0,
        supports_doi_lookup=True,
        supports_text_search=True,
        supports_oa_pdf_locator=False,
        retired_search_410=False,
        license_tag="CC0-1.0-metadata",
        primary_doc_url="https://www.crossref.org/blog/announcing-changes-to-rest-api-rate-limits/",
    ),
    "datacite": ScholarlyCatalogSpec(
        catalog_id="datacite",
        display_name="DataCite REST API (Identified Polite Pool)",
        base_url="https://api.datacite.org",
        auth_mode="polite_user_agent_mailto",
        window_ms=300_000,
        max_requests_per_window=1_000,
        max_concurrency=4,
        min_interval_ms=0,
        counting_429=False,
        cash_cost_micro_usd=0,
        credit_cost_micro_usd=0,
        supports_doi_lookup=True,
        supports_text_search=True,
        supports_oa_pdf_locator=True,
        retired_search_410=False,
        license_tag="CC0-1.0",
        primary_doc_url="https://support.datacite.org/docs/rate-limit",
    ),
    "zbmath_open": ScholarlyCatalogSpec(
        catalog_id="zbmath_open",
        display_name="zbMATH Open REST API",
        base_url="https://api.zbmath.org/v1",
        auth_mode="public_cc_by_sa",
        window_ms=1_000,
        max_requests_per_window=1,
        max_concurrency=1,
        min_interval_ms=1_000,
        counting_429=False,
        cash_cost_micro_usd=0,
        credit_cost_micro_usd=0,
        supports_doi_lookup=True,
        supports_text_search=True,
        supports_oa_pdf_locator=False,
        retired_search_410=False,
        license_tag="CC-BY-SA-4.0",
        primary_doc_url="https://api.zbmath.org/static/terms-and-conditions.html",
    ),
    "europe_pmc": ScholarlyCatalogSpec(
        catalog_id="europe_pmc",
        display_name="Europe PMC RESTful Web Service",
        base_url="https://www.ebi.ac.uk/europepmc/webservices/rest",
        auth_mode="public_cursor_paging",
        window_ms=1_000,
        max_requests_per_window=5,
        max_concurrency=2,
        min_interval_ms=0,
        counting_429=False,
        cash_cost_micro_usd=0,
        credit_cost_micro_usd=0,
        supports_doi_lookup=True,
        supports_text_search=True,
        supports_oa_pdf_locator=True,
        retired_search_410=False,
        license_tag="CC0-1.0-metadata",
        primary_doc_url="https://europepmc.org/RestfulWebService",
    ),
    "semantic_scholar": ScholarlyCatalogSpec(
        catalog_id="semantic_scholar",
        display_name="Semantic Scholar Academic Graph API (S2AG)",
        base_url="https://api.semanticscholar.org/graph/v1",
        auth_mode="x_api_key_1rps_dedicated",
        window_ms=1_000,
        max_requests_per_window=1,
        max_concurrency=1,
        min_interval_ms=1_000,
        counting_429=False,
        cash_cost_micro_usd=0,
        credit_cost_micro_usd=0,
        supports_doi_lookup=True,
        supports_text_search=True,
        supports_oa_pdf_locator=True,
        retired_search_410=False,
        license_tag="S2-API-License",
        primary_doc_url="https://www.semanticscholar.org/product/api",
    ),
    "core_v3": ScholarlyCatalogSpec(
        catalog_id="core_v3",
        display_name="CORE API (Single-Query Method Window)",
        base_url="https://api.core.ac.uk/v3",
        auth_mode="bearer_free_api_key",
        window_ms=10_000,
        max_requests_per_window=5,
        max_concurrency=1,
        min_interval_ms=0,
        counting_429=False,
        cash_cost_micro_usd=0,
        credit_cost_micro_usd=0,
        supports_doi_lookup=True,
        supports_text_search=True,
        supports_oa_pdf_locator=True,
        retired_search_410=False,
        license_tag="CORE-Free-Academic",
        primary_doc_url="https://core.ac.uk/documentation/api",
    ),
    "openaire_graph": ScholarlyCatalogSpec(
        catalog_id="openaire_graph",
        display_name="OpenAIRE Graph API v3/v4",
        base_url="https://api.openaire.eu/graph",
        auth_mode="oidc_bearer_7200_per_hour",
        window_ms=3_600_000,
        max_requests_per_window=7_200,
        max_concurrency=2,
        min_interval_ms=0,
        counting_429=True,
        cash_cost_micro_usd=0,
        credit_cost_micro_usd=0,
        supports_doi_lookup=True,
        supports_text_search=True,
        supports_oa_pdf_locator=True,
        retired_search_410=False,
        license_tag="CC-BY-4.0",
        primary_doc_url="https://graph.openaire.eu/docs/apis/terms/",
    ),
    "ncbi_eutils": ScholarlyCatalogSpec(
        catalog_id="ncbi_eutils",
        display_name="NCBI Entrez E-utilities API",
        base_url="https://eutils.ncbi.nlm.nih.gov/entrez/eutils",
        auth_mode="ncbi_api_key_10rps",
        window_ms=1_000,
        max_requests_per_window=10,
        max_concurrency=3,
        min_interval_ms=0,
        counting_429=False,
        cash_cost_micro_usd=0,
        credit_cost_micro_usd=0,
        supports_doi_lookup=True,
        supports_text_search=True,
        supports_oa_pdf_locator=False,
        retired_search_410=False,
        license_tag="NLM-Public-Domain",
        primary_doc_url="https://support.nlm.nih.gov/kbArticle/?pn=KA-05317",
    ),
    "arxiv_api": ScholarlyCatalogSpec(
        catalog_id="arxiv_api",
        display_name="arXiv Legacy API & OAI-PMH",
        base_url="https://export.arxiv.org/api/query",
        auth_mode="public_single_conn_3s_tou",
        window_ms=3_000,
        max_requests_per_window=1,
        max_concurrency=1,
        min_interval_ms=ARXIV_MIN_INTERVAL_MS,
        counting_429=False,
        cash_cost_micro_usd=0,
        credit_cost_micro_usd=0,
        supports_doi_lookup=False,
        supports_text_search=True,
        supports_oa_pdf_locator=True,
        retired_search_410=False,
        license_tag="arXiv-ToU-Metadata-CC0",
        primary_doc_url="https://info.arxiv.org/help/api/tou.html",
    ),
    "unpaywall_v2": ScholarlyCatalogSpec(
        catalog_id="unpaywall_v2",
        display_name="Unpaywall REST API v2 (DOI Lookup Only post-2026-09-18)",
        base_url="https://api.unpaywall.org/v2",
        auth_mode="query_email_100k_per_day",
        window_ms=86_400_000,
        max_requests_per_window=100_000,
        max_concurrency=4,
        min_interval_ms=0,
        counting_429=False,
        cash_cost_micro_usd=0,
        credit_cost_micro_usd=0,
        supports_doi_lookup=True,
        supports_text_search=False,
        supports_oa_pdf_locator=True,
        retired_search_410=True,
        license_tag="Unpaywall-Open-Data",
        primary_doc_url="https://unpaywall.org/products/api",
    ),
    "inspirehep": ScholarlyCatalogSpec(
        catalog_id="inspirehep",
        display_name="INSPIRE-HEP REST API",
        base_url="https://inspirehep.net/api",
        auth_mode="public_ip_15req_5s_counting429",
        window_ms=5_000,
        max_requests_per_window=15,
        max_concurrency=2,
        min_interval_ms=0,
        counting_429=True,
        cash_cost_micro_usd=0,
        credit_cost_micro_usd=0,
        supports_doi_lookup=True,
        supports_text_search=True,
        supports_oa_pdf_locator=True,
        retired_search_410=False,
        license_tag="CC0-1.0",
        primary_doc_url="https://github.com/inspirehep/rest-api-doc/blob/master/README.md",
    ),
}


def counting_429_next_used(used_before: int, retry_delay_ms: int, window_ms: int) -> int:
    """Exact mirror of Lean ``counting429NextUsed`` (S01, S02)."""
    u = _exact_int(used_before, "used_before")
    d = _exact_int(retry_delay_ms, "retry_delay_ms")
    w = _exact_int(window_ms, "window_ms")
    if u < 0 or d < 0 or w <= 0:
        raise ValueError("counting_429_next_used requires non-negative u, d and positive w")
    if w <= d:
        return 0
    return u + 1


def route_unpaywall_v2(is_search_endpoint: bool, email: str | None) -> dict[str, Any]:
    """Exact mirror of Lean ``routeUnpaywallV2`` (S03) closing Sept 18, 2026 HTTP 410 Gone."""
    is_search = _exact_bool(is_search_endpoint, "is_search_endpoint")
    has_valid_email = isinstance(email, str) and bool(EMAIL_SIMPLE_RE.match(email))
    if is_search:
        return {
            "code": 1,
            "action": "REDIRECT_SEARCH_TO_OPENALEX_FILTER",
            "target_catalog": "openalex",
            "reason": "UNPAYWALL_V2_SEARCH_RETIRED_410_20260918",
        }
    if has_valid_email:
        return {
            "code": 0,
            "action": "DIRECT_DOI_OK",
            "target_catalog": "unpaywall_v2",
            "reason": "OK",
        }
    return {
        "code": 2,
        "action": "BLOCK_MISSING_EMAIL",
        "target_catalog": None,
        "reason": "UNPAYWALL_EMAIL_QUERY_REQUIRED",
    }


def openalex_dual_clock_state(
    daily_spent_micro_usd: int,
    pace_spent_micro_usd: int,
    item_cost_micro_usd: int,
    daily_cap_micro_usd: int = OPENALEX_FREE_DAILY_CAP_MICRO_USD,
    pace_cap_micro_usd: int = OPENALEX_PACE_300S_CAP_MICRO_USD,
) -> tuple[int, str]:
    """Exact mirror of Lean ``openAlexDualClockState`` (S04)."""
    ds = _exact_int(daily_spent_micro_usd, "daily_spent_micro_usd")
    ps = _exact_int(pace_spent_micro_usd, "pace_spent_micro_usd")
    ic = _exact_int(item_cost_micro_usd, "item_cost_micro_usd")
    dc = _exact_int(daily_cap_micro_usd, "daily_cap_micro_usd")
    pc = _exact_int(pace_cap_micro_usd, "pace_cap_micro_usd")
    if ds < 0 or ps < 0 or ic < 0 or dc <= 0 or pc <= 0:
        raise ValueError("OpenAlex dual-clock budgets must be non-negative with positive caps")
    if dc < ds + ic:
        return (2, "DAILY_EXHAUSTED_LOCK")
    if pc < ps + ic:
        return (1, "PACE_WINDOW_COOLDOWN_300S")
    return (0, "ALLOW")


def openalex_pipe_batch_plan(dois: list[str]) -> dict[str, Any]:
    """Batch up to 100 DOIs per OpenAlex ``filter=doi:...`` query (S05)."""
    if not isinstance(dois, list) or len(dois) == 0:
        raise ValueError("dois must be a non-empty list of DOI strings")
    cleaned: list[str] = []
    seen: set[str] = set()
    for raw in dois:
        if type(raw) is not str:
            raise TypeError("Each DOI must be a str")
        norm = raw.strip().lower()
        for prefix in ("https://doi.org/", "http://doi.org/", "doi:"):
            if norm.startswith(prefix):
                norm = norm[len(prefix):]
        if not DOI_NORM_RE.match(norm):
            raise ValueError(f"Invalid DOI syntax: {raw}")
        if norm not in seen:
            seen.add(norm)
            cleaned.append(norm)
    batches: list[list[str]] = [
        cleaned[idx : idx + 100] for idx in range(0, len(cleaned), 100)
    ]
    batch_cost = len(batches) * OPENALEX_LIST_FILTER_COST_MICRO_USD
    naive_search_cost = len(cleaned) * OPENALEX_SEARCH_COST_MICRO_USD
    return {
        "unique_doi_count": len(cleaned),
        "batch_count": len(batches),
        "batch_queries": [
            f"/works?filter=doi:{'|'.join(chunk)}&per-page={len(chunk)}" for chunk in batches
        ],
        "batch_cost_micro_usd": batch_cost,
        "naive_search_cost_micro_usd": naive_search_cost,
        "saved_micro_usd": naive_search_cost - batch_cost,
    }


def arxiv_tou_admissible(active_conns: int, elapsed_ms: int) -> bool:
    """Exact mirror of Lean ``arxivTouAdmissible`` (S07)."""
    ac = _exact_int(active_conns, "active_conns")
    el = _exact_int(elapsed_ms, "elapsed_ms")
    if ac < 0 or el < 0:
        raise ValueError("active_conns and elapsed_ms must be non-negative")
    return (ac == 0) and (ARXIV_MIN_INTERVAL_MS <= el)


def whittle_priority_score(aoi_urgency: int, freshness_bonus: int, penalty_429: int) -> int:
    """Exact mirror of Lean ``whittlePriority`` (S08)."""
    u = _exact_int(aoi_urgency, "aoi_urgency")
    b = _exact_int(freshness_bonus, "freshness_bonus")
    p = _exact_int(penalty_429, "penalty_429")
    return u + b - p


def zero_cash_admissible(paid_override: bool, cash_cost_micro_usd: int) -> bool:
    """Exact mirror of Lean ``zeroCashAdmissible`` (S09)."""
    po = _exact_bool(paid_override, "paid_override")
    cc = _exact_int(cash_cost_micro_usd, "cash_cost_micro_usd")
    if cc < 0:
        raise ValueError("cash_cost_micro_usd must be non-negative")
    return True if po else (cc == 0)


class Scholarly12CatalogRouter:
    """Deterministic zero-cash 12-catalog scholarly router with Whittle failover and ETag cache."""

    def __init__(
        self,
        *,
        polite_email: str | None = "research@alplab.dev",
        has_openalex_free_key: bool = True,
        has_openaire_token: bool = True,
        has_ncbi_api_key: bool = True,
        paid_override: bool = False,
    ) -> None:
        self.polite_email = polite_email
        self.has_openalex_free_key = _exact_bool(has_openalex_free_key, "has_openalex_free_key")
        self.has_openaire_token = _exact_bool(has_openaire_token, "has_openaire_token")
        self.has_ncbi_api_key = _exact_bool(has_ncbi_api_key, "has_ncbi_api_key")
        self.paid_override = _exact_bool(paid_override, "paid_override")

        self.openalex_daily_cap = (
            OPENALEX_FREE_DAILY_CAP_MICRO_USD
            if self.has_openalex_free_key
            else OPENALEX_NOKEY_DAILY_CAP_MICRO_USD
        )
        self.openalex_daily_spent = 0
        self._openalex_pace_events: list[tuple[int, int]] = []
        self._window_timestamps_ms: dict[str, list[int]] = {cid: [] for cid in SCHOLARLY_12_CATALOGS}
        self._last_request_ms: dict[str, int | None] = {cid: None for cid in SCHOLARLY_12_CATALOGS}
        self._cooldown_until_ms: dict[str, int] = {cid: 0 for cid in SCHOLARLY_12_CATALOGS}
        self._active_conns: dict[str, int] = {cid: 0 for cid in SCHOLARLY_12_CATALOGS}
        self._consec_timeouts: dict[str, int] = {cid: 0 for cid in SCHOLARLY_12_CATALOGS}
        self._etag_store: dict[str, str] = {}

    def _effective_window_cap(self, catalog_id: str) -> int:
        spec = SCHOLARLY_12_CATALOGS[catalog_id]
        if catalog_id == "openaire_graph" and not self.has_openaire_token:
            return 60
        if catalog_id == "ncbi_eutils" and not self.has_ncbi_api_key:
            return 3
        if catalog_id == "openalex" and not self.has_openalex_free_key:
            return 10
        if catalog_id == "crossref" and not (isinstance(self.polite_email, str) and EMAIL_SIMPLE_RE.match(self.polite_email)):
            return 5
        if catalog_id == "datacite" and not (isinstance(self.polite_email, str) and EMAIL_SIMPLE_RE.match(self.polite_email)):
            return 500
        return spec.max_requests_per_window

    def _prune_windows(self, catalog_id: str, now_ms: int) -> None:
        spec = SCHOLARLY_12_CATALOGS[catalog_id]
        cutoff = now_ms - spec.window_ms
        self._window_timestamps_ms[catalog_id] = [
            t for t in self._window_timestamps_ms[catalog_id] if t > cutoff
        ]
        if catalog_id == "openalex":
            pace_cutoff = now_ms - 300_000
            self._openalex_pace_events = [
                (t, c) for (t, c) in self._openalex_pace_events if t > pace_cutoff
            ]

    def can_admit(
        self,
        catalog_id: str,
        *,
        operation: str,
        now_ms: int,
        cash_cost_micro_usd: int | None = None,
        openalex_credit_micro_usd: int | None = None,
    ) -> tuple[bool, str]:
        ts = _exact_int(now_ms, "now_ms")
        if catalog_id not in SCHOLARLY_12_CATALOGS:
            return (False, "UNKNOWN_CATALOG")
        if operation not in ("doi_lookup", "text_search", "oa_pdf_locator"):
            return (False, "UNSUPPORTED_OPERATION_KIND")

        spec = SCHOLARLY_12_CATALOGS[catalog_id]
        effective_cash = spec.cash_cost_micro_usd if cash_cost_micro_usd is None else _exact_int(cash_cost_micro_usd, "cash_cost_micro_usd")
        if not zero_cash_admissible(self.paid_override, effective_cash):
            return (False, "ZERO_CASH_LOCK_REJECTED")

        if catalog_id == "unpaywall_v2":
            up = route_unpaywall_v2(operation == "text_search", self.polite_email)
            if up["code"] != 0:
                return (False, str(up["reason"]))

        if operation == "doi_lookup" and not spec.supports_doi_lookup:
            return (False, "CATALOG_NO_DOI_LOOKUP")
        if operation == "text_search" and not spec.supports_text_search:
            return (False, "CATALOG_NO_TEXT_SEARCH")
        if operation == "oa_pdf_locator" and not spec.supports_oa_pdf_locator:
            return (False, "CATALOG_NO_OA_PDF")

        if self._consec_timeouts[catalog_id] >= 2:
            return (False, "TWO_STRIKE_TIMEOUT_BREAKER_OPEN")
        if ts < self._cooldown_until_ms[catalog_id]:
            return (False, "COOLDOWN_WINDOW_ACTIVE")
        if self._active_conns[catalog_id] >= spec.max_concurrency:
            return (False, "MAX_CONCURRENCY_REACHED")

        last_ms = self._last_request_ms[catalog_id]
        if catalog_id == "arxiv_api":
            elapsed = ARXIV_MIN_INTERVAL_MS if last_ms is None else max(0, ts - last_ms)
            if not arxiv_tou_admissible(self._active_conns[catalog_id], elapsed):
                return (False, "ARXIV_TOU_3S_OR_SINGLE_CONN_BLOCK")
        elif spec.min_interval_ms > 0 and last_ms is not None and (ts - last_ms) < spec.min_interval_ms:
            return (False, "MIN_INTERVAL_NOT_ELAPSED")

        self._prune_windows(catalog_id, ts)
        cap = self._effective_window_cap(catalog_id)
        if len(self._window_timestamps_ms[catalog_id]) >= cap:
            return (False, "SLIDING_WINDOW_QUOTA_FULL")

        if catalog_id == "openalex":
            if openalex_credit_micro_usd is not None:
                item_credit = _exact_int(openalex_credit_micro_usd, "openalex_credit_micro_usd")
            elif operation == "doi_lookup":
                item_credit = 0
            else:
                item_credit = OPENALEX_LIST_FILTER_COST_MICRO_USD
            pace_spent = sum(c for (_, c) in self._openalex_pace_events)
            code, label = openalex_dual_clock_state(
                self.openalex_daily_spent,
                pace_spent,
                item_credit,
                self.openalex_daily_cap,
                OPENALEX_PACE_300S_CAP_MICRO_USD,
            )
            if code != 0:
                return (False, label)

        return (True, "ALLOW")

    def select_best_catalog(
        self,
        *,
        operation: str,
        now_ms: int,
        aoi_urgency_by_catalog: dict[str, int] | None = None,
        preferred_catalogs: list[str] | None = None,
    ) -> dict[str, Any]:
        ts = _exact_int(now_ms, "now_ms")
        candidates = list(preferred_catalogs) if preferred_catalogs is not None else list(SCHOLARLY_12_CATALOGS.keys())
        urgency_map = aoi_urgency_by_catalog or {}

        redirected_from: str | None = None
        if "unpaywall_v2" in candidates and operation == "text_search":
            redirected_from = "unpaywall_v2"
            if "openalex" not in candidates:
                candidates.append("openalex")

        scored: list[tuple[int, str]] = []
        rejected: dict[str, str] = {}
        for cid in candidates:
            ok, reason = self.can_admit(cid, operation=operation, now_ms=ts)
            if not ok:
                rejected[cid] = reason
                continue
            spec = SCHOLARLY_12_CATALOGS[cid]
            cap = self._effective_window_cap(cid)
            used = len(self._window_timestamps_ms[cid])
            util_permille = (used * 1000) // max(1, cap)
            counting_penalty = 150 if spec.counting_429 and used * 2 >= cap else 0
            credit_penalty = 25 if cid == "openalex" and operation != "doi_lookup" else 0
            penalty_429 = util_permille + counting_penalty + credit_penalty
            freshness_bonus = 120 if spec.license_tag.startswith("CC0") else 80
            urgency = _exact_int(urgency_map.get(cid, 500), f"urgency[{cid}]")
            score = whittle_priority_score(urgency, freshness_bonus, penalty_429)
            scored.append((score, cid))

        scored.sort(key=lambda item: (-item[0], item[1]))
        selected = scored[0][1] if scored else None
        selected_score = scored[0][0] if scored else None
        receipt_payload = {
            "now_ms": ts,
            "operation": operation,
            "redirected_from": redirected_from,
            "rejected": rejected,
            "selected_catalog": selected,
            "selected_whittle_score": selected_score,
        }
        receipt_sha256 = hashlib.sha256(jcs_canonical_bytes(receipt_payload)).hexdigest()
        return {
            "ok": selected is not None,
            "selected_catalog": selected,
            "selected_whittle_score": selected_score,
            "redirected_from": redirected_from,
            "rejected": rejected,
            "jcs_sha256": receipt_sha256,
        }

    def record_outcome(
        self,
        catalog_id: str,
        *,
        operation: str,
        now_ms: int,
        http_status: int,
        resource_key: str = "default",
        etag: str | None = None,
        retry_after_ms: int | None = None,
        full_parse_tokens: int = 1_200,
        timed_out: bool = False,
    ) -> dict[str, Any]:
        ts = _exact_int(now_ms, "now_ms")
        status = _exact_int(http_status, "http_status")
        parse_tokens = _exact_int(full_parse_tokens, "full_parse_tokens")
        is_timeout = _exact_bool(timed_out, "timed_out")
        if catalog_id not in SCHOLARLY_12_CATALOGS:
            raise ValueError(f"Unknown catalog_id: {catalog_id}")
        spec = SCHOLARLY_12_CATALOGS[catalog_id]
        self._prune_windows(catalog_id, ts)
        self._last_request_ms[catalog_id] = ts

        if is_timeout:
            self._consec_timeouts[catalog_id] += 1
            if self._consec_timeouts[catalog_id] >= 2:
                self._cooldown_until_ms[catalog_id] = ts + max(spec.window_ms, 60_000)
            return {
                "catalog_id": catalog_id,
                "breaker_open": self._consec_timeouts[catalog_id] >= 2,
                "consec_timeouts": self._consec_timeouts[catalog_id],
                "parse_tokens_used": 0,
            }

        self._consec_timeouts[catalog_id] = 0

        if status == 429:
            if spec.counting_429:
                self._window_timestamps_ms[catalog_id].append(ts)
            wait_ms = spec.window_ms
            if retry_after_ms is not None:
                wait_ms = max(wait_ms, _exact_int(retry_after_ms, "retry_after_ms"))
            if catalog_id == "openalex":
                pace_spent = sum(c for (_, c) in self._openalex_pace_events)
                item_credit = 0 if operation == "doi_lookup" else OPENALEX_LIST_FILTER_COST_MICRO_USD
                code, state_label = openalex_dual_clock_state(
                    self.openalex_daily_spent,
                    pace_spent,
                    item_credit,
                    self.openalex_daily_cap,
                    OPENALEX_PACE_300S_CAP_MICRO_USD,
                )
                if code == 2:
                    wait_ms = max(wait_ms, 86_400_000)
                else:
                    state_label = "PACE_WINDOW_COOLDOWN_300S"
                    wait_ms = max(wait_ms, 300_000)
            else:
                state_label = "COUNTING_429_FULL_WINDOW_COOLDOWN" if spec.counting_429 else "STANDARD_429_COOLDOWN"
            self._cooldown_until_ms[catalog_id] = max(self._cooldown_until_ms[catalog_id], ts + wait_ms)
            return {
                "catalog_id": catalog_id,
                "cooldown_until_ms": self._cooldown_until_ms[catalog_id],
                "cooldown_ms": wait_ms,
                "state": state_label,
                "parse_tokens_used": 0,
            }

        self._window_timestamps_ms[catalog_id].append(ts)
        if catalog_id == "openalex":
            credit = 0 if operation == "doi_lookup" else OPENALEX_LIST_FILTER_COST_MICRO_USD
            self.openalex_daily_spent += credit
            if credit > 0:
                self._openalex_pace_events.append((ts, credit))

        cache_key = f"{catalog_id}:{resource_key}"
        if status == 304:
            return {
                "catalog_id": catalog_id,
                "etag_hit": True,
                "parse_tokens_used": 0,
                "cached_etag": self._etag_store.get(cache_key),
            }

        if etag is not None:
            validated = validate_rfc9110_etag(etag)
            if validated and not validated.startswith("W/"):
                self._etag_store[cache_key] = validated

        return {
            "catalog_id": catalog_id,
            "etag_hit": False,
            "parse_tokens_used": parse_tokens,
            "cached_etag": self._etag_store.get(cache_key),
        }

    def conditional_headers(self, catalog_id: str, resource_key: str) -> dict[str, str]:
        cached = self._etag_store.get(f"{catalog_id}:{resource_key}")
        return {"If-None-Match": cached} if cached is not None else {}
