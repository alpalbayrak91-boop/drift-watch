# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Cardless Web-Search Endpoint Sunset Guard, Result-Count-Aware Tariff Accounting,
Positive-Reserve Workload Failover Router, and Exact Rational Lock-80 Pareto Selector.

Provides four zero-dependency guards for multi-provider search and extraction pipelines:
1. `check_search_endpoint_sunset`: RFC 3986 URL/path/symbolic canonicalization, Google
   Custom Search JSON API closed-onboarding and 2027-01-01 shutdown guard, Firecrawl
   legacy `/v1/*` and `/extract` fail-closed block, and card-gated endpoint rejection.
2. `compute_search_call_cost`: Result-count-aware tariff accounting for Firecrawl
   `/v2/search` (`ceil(num_results / 10) * 2` credits), Exa tiered USD brackets
   (`1..10`, `11..25`, `26..100`), Jina Reader OCR multiplier, and Tavily basic/advanced.
3. `route_cardless_workload`: Positive-reserve failover router enforcing
   `min_agent_run_credits >= 1` and `reserve_credits >= min_agent_run_credits` to
   eliminate `/v2/agent` post-free-run `0 >= 0` zero-credit leaks, with RPM guards.
4. `select_pareto_lock80_frontier`: Exact `fractions.Fraction` Lock-80 `(quality, cost,
   latency)` Pareto frontier selector free of IEEE-754 rounding drift.

Dependencies: Python standard library only. Monetary values use USD / micro-USD only.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
from typing import Dict, Final, List, Mapping, Optional, Sequence, Tuple, Union
from urllib.parse import unquote, urlsplit

DEFAULT_REF_EPOCH_UTC: Final[int] = 1797033600          # 2026-12-12T00:00:00Z
FIRECRAWL_V1_SUNSET_EPOCH_UTC: Final[int] = 1796914800  # 2026-12-10T15:00:00Z
GOOGLE_CSE_SUNSET_EPOCH_UTC: Final[int] = 1798761600    # 2027-01-01T00:00:00Z

FIRECRAWL_SEARCH_CREDITS_PER_10_RESULTS: Final[int] = 2
FIRECRAWL_SEARCH_ZDR_CREDITS_PER_10_RESULTS: Final[int] = 10
FIRECRAWL_AGENT_FREE_DAILY_RUNS: Final[int] = 5
FIRECRAWL_AGENT_FREE_MAX_CREDITS: Final[int] = 2_500
FIRECRAWL_SHADOW_USD_PER_CREDIT: Final[Fraction] = Fraction(8, 1_000)

EXA_MAX_SEARCH_RESULTS: Final[int] = 100
EXA_TIER_1_10_USD: Final[Fraction] = Fraction(5, 1_000)
EXA_TIER_11_25_USD: Final[Fraction] = Fraction(10, 1_000)
EXA_TIER_26_100_USD: Final[Fraction] = Fraction(25, 1_000)
EXA_CONTENT_VIEW_USD_PER_PAGE: Final[Fraction] = Fraction(1, 1_000)

JINA_DEFAULT_BASE_TOKENS_PER_PAGE: Final[int] = 1_000
JINA_DEFAULT_OCR_MULTIPLIER: Final[Fraction] = Fraction(40, 1)
JINA_USD_PER_MILLION_TOKENS: Final[Fraction] = Fraction(2, 100)

TAVILY_MAX_SEARCH_RESULTS: Final[int] = 20
TAVILY_BASIC_SEARCH_CREDITS: Final[int] = 1
TAVILY_ADVANCED_SEARCH_CREDITS: Final[int] = 2
TAVILY_SHADOW_USD_PER_CREDIT: Final[Fraction] = Fraction(8, 1_000)

LOCK80_BUDGET_RATIO: Final[Fraction] = Fraction(4, 5)

RationalInput = Union[int, float, Fraction, str]

_SYMBOLIC_SCHEMES: Final[frozenset[str]] = frozenset({
    "ep", "firecrawl", "google", "google_cse", "cse", "customsearch",
    "exa", "tavily", "jina", "serper", "decodo", "brave", "perplexity",
    "parallel", "bing", "serpapi",
})
_GOOGLE_CSE_SYMBOLIC_KEYS: Final[frozenset[str]] = frozenset({
    "google_cse", "google_custom_search", "google_cse_json",
    "google_cse_siterestrict", "cse", "customsearch", "custom_search",
})
_CARD_GATED_HOSTS: Final[Dict[str, str]] = {
    "api.search.brave.com": "brave",
    "api.perplexity.ai": "perplexity",
    "api.parallel.ai": "parallel",
    "api.bing.microsoft.com": "bing",
    "unblocker.decodo.com": "decodo_unblocker",
    "serpapi.com": "serpapi",
    "api.openai.com": "openai",
    "api.anthropic.com": "anthropic",
    "api.x.ai": "xai",
}
_CARD_GATED_SYMBOLIC: Final[frozenset[str]] = frozenset({
    "brave", "brave_search", "perplexity", "perplexity_sonar",
    "parallel", "parallel_build", "bing", "bing_search", "bing_web_search",
    "decodo_unblocker", "decodo_site_unblocker", "serpapi",
    "openai_web_search", "anthropic_web_search", "xai_web_search",
})
_FIRECRAWL_ZERO_CREDIT_PATHS: Final[frozenset[str]] = frozenset({
    "/v2/search/research/papers",
    "/v2/search/research/papers/details",
    "/v2/search/research/proteins",
    "/v2/search/gov",
})
_FIRECRAWL_ALLOWED_V2_PATHS: Final[frozenset[str]] = frozenset({
    "/v2/search", "/v2/scrape", "/v2/map", "/v2/crawl",
    "/v2/batch/scrape", "/v2/agent", "/v2/interact",
}) | _FIRECRAWL_ZERO_CREDIT_PATHS
_EXA_ALLOWED_PATHS: Final[frozenset[str]] = frozenset({
    "/search", "/contents", "/findsimilar", "/answer", "/agent",
})
_TAVILY_ALLOWED_PATHS: Final[frozenset[str]] = frozenset({
    "/search", "/extract", "/map", "/crawl", "/research",
})


def _require_strict_bool(value: object, name: str) -> bool:
    if type(value) is not bool:
        raise ValueError(f"{name} must be a strict bool, got {type(value).__name__}")
    return value


def _require_strict_int(value: object, name: str) -> int:
    if isinstance(value, bool):
        raise ValueError(f"{name} must be an exact int, got bool")
    if isinstance(value, float):
        if not math.isfinite(value):
            raise ValueError(f"{name} must be finite, got {value!r}")
        raise ValueError(f"{name} must be an exact int, got float {value!r}")
    if type(value) is not int:
        raise ValueError(f"{name} must be an exact int, got {type(value).__name__}")
    return value


def _require_nonneg_int(value: object, name: str) -> int:
    parsed = _require_strict_int(value, name)
    if parsed < 0:
        raise ValueError(f"{name} must be >= 0, got {parsed}")
    return parsed


def _require_pos_int(value: object, name: str) -> int:
    parsed = _require_strict_int(value, name)
    if parsed < 1:
        raise ValueError(f"{name} must be >= 1, got {parsed}")
    return parsed


def _to_exact_fraction(value: RationalInput, name: str, *, allow_zero: bool = True) -> Fraction:
    if isinstance(value, bool):
        raise ValueError(f"{name} must be numeric, got bool")
    if isinstance(value, Fraction):
        frac = value
    elif type(value) is int:
        frac = Fraction(value, 1)
    elif isinstance(value, float):
        if not math.isfinite(value):
            raise ValueError(f"{name} must be finite, got {value!r}")
        frac = Fraction(value)
    elif isinstance(value, str):
        cleaned = value.strip()
        if not cleaned:
            raise ValueError(f"{name} string must be non-empty")
        if cleaned.lower() in (
            "nan", "+nan", "-nan", "inf", "+inf", "-inf", "infinity", "+infinity", "-infinity"
        ):
            raise ValueError(f"{name} must be finite, got {value!r}")
        try:
            frac = Fraction(cleaned)
        except (ValueError, ZeroDivisionError) as exc:
            raise ValueError(f"{name} is not a valid rational literal: {value!r}") from exc
    else:
        raise ValueError(f"{name} must be int, float, Fraction, or str, got {type(value).__name__}")

    if (allow_zero and frac < 0) or (not allow_zero and frac <= 0):
        op = ">= 0" if allow_zero else "> 0"
        raise ValueError(f"{name} must be {op}, got {frac}")
    return frac


def _ceil_fraction_to_int(value: Fraction) -> int:
    if value <= 0:
        return 0
    return (value.numerator + value.denominator - 1) // value.denominator


def _iterative_percent_decode(raw: str, max_passes: int = 4) -> str:
    current = raw
    for _ in range(max_passes):
        decoded = unquote(current)
        for ch in decoded:
            if ord(ch) < 0x20 or ord(ch) == 0x7F:
                raise ValueError("Control characters are not permitted in endpoint")
        if decoded == current:
            return decoded
        current = decoded
    if unquote(current) != current:
        raise ValueError("Excessive nested percent-encoding in endpoint")
    return current


def _normalize_url_path(raw_path: str) -> str:
    if not raw_path:
        return "/"
    if "\\" in raw_path:
        raise ValueError("Backslash characters are not permitted in endpoint path")
    decoded = _iterative_percent_decode(raw_path)
    if "\\" in decoded:
        raise ValueError("Encoded backslash characters are not permitted in endpoint path")
    segments: List[str] = []
    for part in decoded.split("/"):
        if part == "" or part == ".":
            continue
        if part == "..":
            if not segments:
                raise ValueError("Path traversal above root is not permitted in endpoint path")
            segments.pop()
        else:
            segments.append(part.lower())
    return "/" + "/".join(segments)


@dataclass(frozen=True)
class CanonicalEndpoint:
    """Normalized representation of an HTTP(S) URL, root path, or symbolic endpoint key."""

    scheme: str
    host: str
    port: Optional[int]
    path: str
    symbolic_provider: str
    canonical_key: str


@dataclass(frozen=True)
class EndpointSunsetVerdict:
    """Result of evaluating an endpoint against retirement, sunset, and cardless policies."""

    allowed: bool
    status_code: int
    reason_code: str
    provider: str
    canonical_host: str
    canonical_path: str
    canonical_endpoint: str
    sunset_date_iso: Optional[str] = None
    requires_card: bool = False


def _verdict(
    canon: CanonicalEndpoint,
    allowed: bool,
    status_code: int,
    reason_code: str,
    provider: str,
    *,
    host_override: Optional[str] = None,
    path_override: Optional[str] = None,
    sunset_date_iso: Optional[str] = None,
    requires_card: bool = False,
) -> EndpointSunsetVerdict:
    return EndpointSunsetVerdict(
        allowed=allowed,
        status_code=status_code,
        reason_code=reason_code,
        provider=provider,
        canonical_host=canon.host if host_override is None else host_override,
        canonical_path=canon.path if path_override is None else path_override,
        canonical_endpoint=canon.canonical_key,
        sunset_date_iso=sunset_date_iso,
        requires_card=requires_card,
    )


def _parse_url_with_authority(url_text: str, implied_scheme: bool = False) -> CanonicalEndpoint:
    try:
        parsed = urlsplit(url_text)
    except ValueError as exc:
        raise ValueError(f"Malformed endpoint URL: {url_text!r}") from exc

    if parsed.username is not None or parsed.password is not None or "@" in (parsed.netloc or ""):
        raise ValueError("Userinfo credentials are not permitted in endpoint URL")

    scheme = parsed.scheme.lower()
    try:
        port = parsed.port
    except ValueError as exc:
        raise ValueError(f"Invalid port in endpoint URL: {url_text!r}") from exc

    raw_host = _iterative_percent_decode(parsed.hostname or "").strip().lower().rstrip(".")
    if not raw_host:
        raise ValueError(f"Missing host in endpoint URL: {url_text!r}")

    norm_scheme = scheme.replace("-", "_")
    if norm_scheme in _SYMBOLIC_SCHEMES:
        if port is not None:
            raise ValueError("Explicit ports are not supported on symbolic endpoints")
        if norm_scheme == "ep":
            sym_prov = raw_host.replace("-", "_")
            norm_path = _normalize_url_path(parsed.path or "/")
        elif "." not in raw_host:
            sym_prov = norm_scheme
            norm_path = _normalize_url_path("/" + raw_host + "/" + (parsed.path or ""))
        else:
            sym_prov = norm_scheme
            norm_path = _normalize_url_path(parsed.path or "/")
        return CanonicalEndpoint("symbolic", "", None, norm_path, sym_prov, f"{sym_prov}:{norm_path}")

    if scheme not in ("https", "http"):
        raise ValueError(f"Unsupported URI scheme: {scheme!r}")

    norm_port = None if ((scheme == "https" and port == 443) or (scheme == "http" and port == 80)) else port
    norm_path = _normalize_url_path(parsed.path or "/")
    eff_scheme = "https" if implied_scheme else scheme
    port_suffix = f":{norm_port}" if norm_port is not None else ""
    return CanonicalEndpoint(
        scheme=eff_scheme,
        host=raw_host,
        port=norm_port,
        path=norm_path,
        symbolic_provider="",
        canonical_key=f"{eff_scheme}://{raw_host}{port_suffix}{norm_path}",
    )


def canonicalize_search_endpoint(endpoint: str) -> CanonicalEndpoint:
    """Canonicalize full URLs, scheme-relative URLs, paths, and symbolic provider keys."""
    if not isinstance(endpoint, str):
        raise ValueError(f"endpoint must be str, got {type(endpoint).__name__}")
    trimmed = endpoint.strip()
    if not trimmed:
        raise ValueError("endpoint must be non-empty")
    for ch in trimmed:
        if ch.isspace() or ord(ch) < 0x20 or ord(ch) == 0x7F:
            raise ValueError("endpoint must not contain whitespace or control characters")

    if "://" in trimmed:
        return _parse_url_with_authority(trimmed, implied_scheme=False)

    if trimmed.startswith("/"):
        if trimmed.startswith("//"):
            after_slashes = trimmed.lstrip("/")
            first_seg = after_slashes.split("/", 1)[0].split("?", 1)[0].split("#", 1)[0]
            if "@" in first_seg:
                raise ValueError("Userinfo credentials are not permitted in endpoint")
            if "." in first_seg:
                return _parse_url_with_authority("https://" + after_slashes, implied_scheme=True)
        norm_path = _normalize_url_path(trimmed.split("#", 1)[0].split("?", 1)[0])
        return CanonicalEndpoint("path", "", None, norm_path, "", norm_path)

    if ":" in trimmed:
        left, right = trimmed.split(":", 1)
        if "." in left:
            return _parse_url_with_authority("https://" + trimmed, implied_scheme=True)
        sym_prov = _iterative_percent_decode(left).strip().lower().replace("-", "_")
        if not sym_prov:
            raise ValueError(f"Invalid symbolic provider in endpoint: {endpoint!r}")
        norm_path = _normalize_url_path("/" + right.split("#", 1)[0].split("?", 1)[0])
        return CanonicalEndpoint("symbolic", "", None, norm_path, sym_prov, f"{sym_prov}:{norm_path}")

    first_token = trimmed.split("/", 1)[0].split("?", 1)[0].split("#", 1)[0]
    if "." in first_token:
        return _parse_url_with_authority("https://" + trimmed, implied_scheme=True)

    base_clean = trimmed.split("#", 1)[0].split("?", 1)[0]
    if "/" in base_clean:
        prov_part, rest_path = base_clean.split("/", 1)
        sym_prov = _iterative_percent_decode(prov_part).strip().lower().replace("-", "_")
        norm_path = _normalize_url_path("/" + rest_path)
        return CanonicalEndpoint("symbolic", "", None, norm_path, sym_prov, f"{sym_prov}:{norm_path}")

    sym_token = _iterative_percent_decode(base_clean).strip().lower().replace("-", "_")
    return CanonicalEndpoint("symbolic", "", None, "/", sym_token, f"{sym_token}:/")


def _is_google_cse_target(canon: CanonicalEndpoint) -> bool:
    if (
        canon.host in ("customsearch.googleapis.com", "content-customsearch.googleapis.com")
        or canon.host.endswith(".customsearch.googleapis.com")
    ):
        return True
    if (canon.host == "googleapis.com" or canon.host.endswith(".googleapis.com")) and (
        canon.path == "/customsearch" or canon.path.startswith("/customsearch/")
    ):
        return True
    if canon.host == "" and (canon.path == "/customsearch" or canon.path.startswith("/customsearch/")):
        return True
    if canon.symbolic_provider in _GOOGLE_CSE_SYMBOLIC_KEYS:
        return True
    if canon.symbolic_provider in ("google", "googleapis") and (
        canon.path in ("/cse", "/customsearch", "/siterestrict")
        or canon.path.startswith("/customsearch/")
        or canon.path.startswith("/cse/")
    ):
        return True
    return False


def _is_firecrawl_legacy_v1_or_extract(canon: CanonicalEndpoint) -> Tuple[bool, str]:
    is_fc_scope = (
        canon.host in ("api.firecrawl.dev", "firecrawl.dev")
        or canon.symbolic_provider == "firecrawl"
        or canon.symbolic_provider.startswith("firecrawl_")
        or (canon.host == "" and canon.symbolic_provider == "")
    )
    if not is_fc_scope:
        return False, ""
    if canon.symbolic_provider in (
        "firecrawl_v1", "firecrawl_v1_scrape", "firecrawl_v1_search", "firecrawl_v1_crawl"
    ) or canon.path == "/v1" or canon.path.startswith("/v1/"):
        return True, "BLOCKED_FIRECRAWL_V1_LEGACY_SUNSET"
    if (
        canon.symbolic_provider in ("firecrawl_extract", "firecrawl_v2_extract")
        or canon.path in ("/extract", "/v2/extract", "/tools/extract")
        or canon.path.startswith("/extract/")
        or canon.path.startswith("/v2/extract/")
    ):
        return True, "BLOCKED_FIRECRAWL_EXTRACT_SUNSET"
    return False, ""


def check_search_endpoint_sunset(
    endpoint: str,
    now_epoch_utc: int = DEFAULT_REF_EPOCH_UTC,
    is_existing_google_cse_customer: bool = False,
    allow_card_gated: bool = False,
) -> EndpointSunsetVerdict:
    """Evaluate an endpoint URL, path, or symbolic key against sunset and cardless rules."""
    epoch = _require_nonneg_int(now_epoch_utc, "now_epoch_utc")
    existing_cse = _require_strict_bool(is_existing_google_cse_customer, "is_existing_google_cse_customer")
    card_ok = _require_strict_bool(allow_card_gated, "allow_card_gated")
    canon = canonicalize_search_endpoint(endpoint)

    if _is_google_cse_target(canon):
        if epoch >= GOOGLE_CSE_SUNSET_EPOCH_UTC:
            return _verdict(
                canon, False, 410, "BLOCKED_GOOGLE_CSE_SUNSET_20270101", "google_cse",
                sunset_date_iso="2027-01-01", requires_card=True,
            )
        if not existing_cse:
            return _verdict(
                canon, False, 403, "BLOCKED_GOOGLE_CSE_CLOSED_TO_NEW_CUSTOMERS", "google_cse",
                sunset_date_iso="2027-01-01", requires_card=True,
            )
        if canon.scheme == "http":
            return _verdict(
                canon, False, 400, "BLOCKED_INSECURE_HTTP_SCHEME", "google_cse",
                sunset_date_iso="2027-01-01", requires_card=True,
            )
        if canon.port is not None:
            return _verdict(
                canon, False, 400, "BLOCKED_NON_STANDARD_PORT", "google_cse",
                sunset_date_iso="2027-01-01", requires_card=True,
            )
        if not card_ok:
            return _verdict(
                canon, False, 402, "BLOCKED_CARD_GATED_ENDPOINT", "google_cse",
                sunset_date_iso="2027-01-01", requires_card=True,
            )
        return _verdict(
            canon, True, 200, "OK_GOOGLE_CSE_EXISTING_CUSTOMER_PRE_SUNSET", "google_cse",
            sunset_date_iso="2027-01-01", requires_card=True,
        )

    is_fc_retired, fc_reason = _is_firecrawl_legacy_v1_or_extract(canon)
    if is_fc_retired:
        return _verdict(canon, False, 410, fc_reason, "firecrawl", sunset_date_iso="2026-12-10")

    if (canon.host == "api.exa.ai" or canon.symbolic_provider == "exa") and (
        canon.path == "/research" or canon.path.startswith("/research/")
    ):
        return _verdict(
            canon, False, 410, "BLOCKED_EXA_RESEARCH_RETIRED", "exa", sunset_date_iso="2026-04-01"
        )

    card_provider: Optional[str] = None
    if canon.host in _CARD_GATED_HOSTS:
        card_provider = _CARD_GATED_HOSTS[canon.host]
    elif canon.symbolic_provider in _CARD_GATED_SYMBOLIC:
        card_provider = canon.symbolic_provider
    elif canon.symbolic_provider == "decodo" and (
        canon.path == "/unblocker" or canon.path.startswith("/unblocker/")
    ):
        card_provider = "decodo_unblocker"

    if card_provider is not None:
        if card_provider in ("bing", "bing_search", "bing_web_search"):
            return _verdict(
                canon, False, 410, "BLOCKED_BING_SEARCH_RETIRED", "bing",
                sunset_date_iso="2025-08-11", requires_card=True,
            )
        if canon.scheme == "http":
            return _verdict(canon, False, 400, "BLOCKED_INSECURE_HTTP_SCHEME", card_provider, requires_card=True)
        if canon.port is not None:
            return _verdict(canon, False, 400, "BLOCKED_NON_STANDARD_PORT", card_provider, requires_card=True)
        if not card_ok:
            return _verdict(canon, False, 402, "BLOCKED_CARD_GATED_ENDPOINT", card_provider, requires_card=True)
        return _verdict(canon, True, 200, "OK_CARD_GATED_EXPLICITLY_ALLOWED", card_provider, requires_card=True)

    fallback_prov = canon.symbolic_provider or canon.host or "unknown"
    if canon.scheme == "http":
        return _verdict(canon, False, 400, "BLOCKED_INSECURE_HTTP_SCHEME", fallback_prov)
    if canon.port is not None:
        return _verdict(canon, False, 400, "BLOCKED_NON_STANDARD_PORT", fallback_prov)

    if (
        canon.host == "api.firecrawl.dev"
        or canon.symbolic_provider == "firecrawl"
        or (canon.host == "" and canon.symbolic_provider == "" and canon.path.startswith("/v2/"))
    ):
        fc_host = canon.host or "api.firecrawl.dev"
        if canon.path in _FIRECRAWL_ALLOWED_V2_PATHS:
            return _verdict(canon, True, 200, "OK_FIRECRAWL_V2_CARDLESS", "firecrawl", host_override=fc_host)
        return _verdict(
            canon, False, 404, "BLOCKED_UNSUPPORTED_FIRECRAWL_PATH", "firecrawl", host_override=fc_host
        )

    if canon.host == "api.exa.ai" or canon.symbolic_provider == "exa":
        eff_path = "/search" if (canon.symbolic_provider == "exa" and canon.path == "/") else canon.path
        exa_host = canon.host or "api.exa.ai"
        if eff_path in _EXA_ALLOWED_PATHS:
            return _verdict(
                canon, True, 200, "OK_EXA_CARDLESS", "exa", host_override=exa_host, path_override=eff_path
            )
        return _verdict(canon, False, 404, "BLOCKED_UNSUPPORTED_EXA_PATH", "exa", host_override=exa_host)

    if canon.host == "api.tavily.com" or canon.symbolic_provider == "tavily":
        eff_path = "/search" if (canon.symbolic_provider == "tavily" and canon.path == "/") else canon.path
        tav_host = canon.host or "api.tavily.com"
        if eff_path in _TAVILY_ALLOWED_PATHS:
            return _verdict(
                canon, True, 200, "OK_TAVILY_CARDLESS", "tavily", host_override=tav_host, path_override=eff_path
            )
        return _verdict(canon, False, 404, "BLOCKED_UNSUPPORTED_TAVILY_PATH", "tavily", host_override=tav_host)

    if canon.host in ("r.jina.ai", "s.jina.ai", "api.jina.ai") or canon.symbolic_provider in (
        "jina", "jina_reader", "jina_search"
    ):
        return _verdict(canon, True, 200, "OK_JINA_CARDLESS", "jina", host_override=canon.host or "r.jina.ai")

    if canon.host == "google.serper.dev" or canon.symbolic_provider in ("serper", "serper_dev"):
        return _verdict(
            canon, True, 200, "OK_SERPER_CARDLESS", "serper", host_override=canon.host or "google.serper.dev"
        )

    if canon.host == "scraper-api.decodo.com" or canon.symbolic_provider in (
        "decodo", "decodo_webdata", "decodo_serp"
    ):
        return _verdict(
            canon, True, 200, "OK_DECODO_WEBDATA_CARDLESS", "decodo",
            host_override=canon.host or "scraper-api.decodo.com",
        )

    if canon.host in ("api.openalex.org", "api.crossref.org", "export.arxiv.org"):
        return _verdict(canon, True, 200, "OK_OPEN_SCHOLARLY_CARDLESS", canon.host.split(".")[1])

    return _verdict(canon, False, 403, "BLOCKED_UNVERIFIED_ENDPOINT_FAIL_CLOSED", fallback_prov)


@dataclass(frozen=True)
class SearchCallCost:
    """Exact credit, token, and rational USD cost breakdown for a search or reader call."""

    provider: str
    endpoint: str
    num_results: int
    billed_credits: int
    billed_tokens: int
    cost_usd: Fraction
    cost_usd_float: float
    cost_micro_usd: int
    tier_label: str


def compute_search_call_cost(
    provider: str,
    num_results: int = 10,
    *,
    endpoint: Optional[str] = None,
    search_depth: str = "basic",
    ocr_enabled: bool = False,
    ocr_multiplier: Union[int, float, Fraction] = JINA_DEFAULT_OCR_MULTIPLIER,
    base_tokens_per_result: int = JINA_DEFAULT_BASE_TOKENS_PER_PAGE,
    scrape_per_result: bool = False,
    json_extraction_addons: int = 0,
    zdr_e2e: bool = False,
    exa_content_views: int = 0,
    exa_tier_rates_usd: Optional[
        Tuple[Union[int, float, Fraction], Union[int, float, Fraction], Union[int, float, Fraction]]
    ] = None,
    unit_credit_usd: Optional[Union[int, float, Fraction]] = None,
) -> SearchCallCost:
    """Compute result-count-aware credits, tokens, and exact rational USD cost."""
    if not isinstance(provider, str) or not provider.strip():
        raise ValueError("provider must be a non-empty str")
    norm_provider = provider.strip().lower().replace("-", "_")
    n_res = _require_pos_int(num_results, "num_results")
    _require_strict_bool(ocr_enabled, "ocr_enabled")
    _require_strict_bool(scrape_per_result, "scrape_per_result")
    _require_strict_bool(zdr_e2e, "zdr_e2e")
    addons = _require_nonneg_int(json_extraction_addons, "json_extraction_addons")
    views = _require_nonneg_int(exa_content_views, "exa_content_views")
    base_tokens = _require_pos_int(base_tokens_per_result, "base_tokens_per_result")
    mult_frac = _to_exact_fraction(ocr_multiplier, "ocr_multiplier", allow_zero=False)
    if ocr_enabled and mult_frac < 1:
        raise ValueError(f"ocr_multiplier must be >= 1 when ocr_enabled=True, got {mult_frac}")

    override_usd = (
        _to_exact_fraction(unit_credit_usd, "unit_credit_usd", allow_zero=True)
        if unit_credit_usd is not None else None
    )
    if endpoint is not None:
        verdict = check_search_endpoint_sunset(endpoint)
        if not verdict.allowed:
            raise ValueError(f"Endpoint {endpoint!r} rejected: {verdict.reason_code}")
        eff_endpoint = verdict.canonical_path
    else:
        eff_endpoint = ""

    if norm_provider == "firecrawl":
        ep_path = eff_endpoint or "/v2/search"
        if ep_path in _FIRECRAWL_ZERO_CREDIT_PATHS:
            credits, tier = 0, "firecrawl_v2_zero_credit_index"
        elif ep_path == "/v2/search":
            batches = (n_res + 9) // 10
            per_10 = (
                FIRECRAWL_SEARCH_ZDR_CREDITS_PER_10_RESULTS
                if zdr_e2e else FIRECRAWL_SEARCH_CREDITS_PER_10_RESULTS
            )
            scrape_cr = n_res * (1 + 4 * addons) if scrape_per_result else 0
            credits, tier = batches * per_10 + scrape_cr, f"firecrawl_v2_search_{batches}x10"
        else:
            raise ValueError(f"Unsupported Firecrawl search cost path: {ep_path!r}")
        rate = override_usd if override_usd is not None else FIRECRAWL_SHADOW_USD_PER_CREDIT
        usd_frac = Fraction(credits, 1) * rate
        return SearchCallCost(
            "firecrawl", ep_path, n_res, credits, 0, usd_frac,
            float(usd_frac), _ceil_fraction_to_int(usd_frac * 1_000_000), tier,
        )

    if norm_provider == "exa":
        if n_res > EXA_MAX_SEARCH_RESULTS:
            raise ValueError(f"Exa num_results cannot exceed {EXA_MAX_SEARCH_RESULTS}, got {n_res}")
        if exa_tier_rates_usd is not None:
            if not isinstance(exa_tier_rates_usd, tuple) or len(exa_tier_rates_usd) != 3:
                raise ValueError("exa_tier_rates_usd must be a 3-tuple of (t1_10, t11_25, t26_100)")
            t1 = _to_exact_fraction(exa_tier_rates_usd[0], "exa_tier_1_10", allow_zero=False)
            t2 = _to_exact_fraction(exa_tier_rates_usd[1], "exa_tier_11_25", allow_zero=False)
            t3 = _to_exact_fraction(exa_tier_rates_usd[2], "exa_tier_26_100", allow_zero=False)
            if not (t1 <= t2 <= t3):
                raise ValueError("exa_tier_rates_usd must be non-decreasing across brackets")
        else:
            t1, t2, t3 = EXA_TIER_1_10_USD, EXA_TIER_11_25_USD, EXA_TIER_26_100_USD

        if n_res <= 10:
            base_usd, tier = t1, "exa_tier_1_10"
        elif n_res <= 25:
            base_usd, tier = t2, "exa_tier_11_25"
        else:
            base_usd, tier = t3, "exa_tier_26_100"
        total_usd = base_usd + Fraction(n_res * views, 1) * EXA_CONTENT_VIEW_USD_PER_PAGE
        return SearchCallCost(
            "exa", eff_endpoint or "/search", n_res, 0, 0, total_usd,
            float(total_usd), _ceil_fraction_to_int(total_usd * 1_000_000), tier,
        )

    if norm_provider in ("jina", "jina_reader", "jina_search"):
        eff_mult = mult_frac if ocr_enabled else Fraction(1, 1)
        billed_tok = _ceil_fraction_to_int(Fraction(n_res * base_tokens, 1) * eff_mult)
        rate_tok = (
            override_usd if override_usd is not None
            else Fraction(JINA_USD_PER_MILLION_TOKENS, 1_000_000)
        )
        usd_frac = Fraction(billed_tok, 1) * rate_tok
        ep_path = eff_endpoint or ("/reader" if norm_provider != "jina_search" else "/search")
        tier = "jina_reader_ocr" if ocr_enabled else "jina_reader_standard"
        return SearchCallCost(
            "jina", ep_path, n_res, 0, billed_tok, usd_frac,
            float(usd_frac), _ceil_fraction_to_int(usd_frac * 1_000_000), tier,
        )

    if norm_provider == "tavily":
        if not isinstance(search_depth, str):
            raise ValueError("search_depth must be str")
        if n_res > TAVILY_MAX_SEARCH_RESULTS:
            raise ValueError(f"Tavily num_results cannot exceed {TAVILY_MAX_SEARCH_RESULTS}, got {n_res}")
        depth = search_depth.strip().lower()
        if depth in ("basic", "fast", "ultra-fast", "ultrafast"):
            credits, tier = TAVILY_BASIC_SEARCH_CREDITS, "tavily_search_basic"
        elif depth == "advanced":
            credits, tier = TAVILY_ADVANCED_SEARCH_CREDITS, "tavily_search_advanced"
        else:
            raise ValueError(f"Unsupported Tavily search_depth: {search_depth!r}")
        rate = override_usd if override_usd is not None else TAVILY_SHADOW_USD_PER_CREDIT
        usd_frac = Fraction(credits, 1) * rate
        return SearchCallCost(
            "tavily", eff_endpoint or "/search", n_res, credits, 0, usd_frac,
            float(usd_frac), _ceil_fraction_to_int(usd_frac * 1_000_000), tier,
        )

    raise ValueError(f"Unsupported search provider: {provider!r}")


@dataclass(frozen=True)
class CardlessPoolCandidate:
    """Candidate provider pool entry for deterministic cardless workload routing."""

    provider: str
    endpoint: str
    remaining_credits: int
    rpm_used: int = 0
    rpm_limit: int = 60
    pool_reserve_credits: Optional[int] = None
    agent_free_runs_used: int = 0
    agent_free_runs_limit: int = FIRECRAWL_AGENT_FREE_DAILY_RUNS
    explicit_call_credits: Optional[int] = None
    requires_card: bool = False
    priority: int = 0

    def __post_init__(self) -> None:
        if not isinstance(self.provider, str) or not self.provider.strip():
            raise ValueError("CardlessPoolCandidate.provider must be non-empty str")
        if not isinstance(self.endpoint, str) or not self.endpoint.strip():
            raise ValueError("CardlessPoolCandidate.endpoint must be non-empty str")
        _require_nonneg_int(self.remaining_credits, "remaining_credits")
        _require_nonneg_int(self.rpm_used, "rpm_used")
        _require_pos_int(self.rpm_limit, "rpm_limit")
        if self.pool_reserve_credits is not None:
            _require_pos_int(self.pool_reserve_credits, "pool_reserve_credits")
        _require_nonneg_int(self.agent_free_runs_used, "agent_free_runs_used")
        _require_nonneg_int(self.agent_free_runs_limit, "agent_free_runs_limit")
        if self.explicit_call_credits is not None:
            _require_pos_int(self.explicit_call_credits, "explicit_call_credits")
        _require_strict_bool(self.requires_card, "requires_card")
        _require_strict_int(self.priority, "priority")


@dataclass(frozen=True)
class WorkloadRouteDecision:
    """Audit-ready decision returned by `route_cardless_workload`."""

    routed: bool
    selected_provider: Optional[str]
    selected_endpoint: Optional[str]
    billed_credits: int
    effective_reserve_credits: int
    remaining_after_call: int
    used_free_daily_agent_run: bool
    failover_index: Optional[int]
    reason_code: str
    rejected_reasons: Tuple[Tuple[str, str], ...]


def _demand_credits_for_candidate(
    cand: CardlessPoolCandidate,
    canonical_path: str,
    num_results: int,
    search_depth: str,
    ocr_enabled: bool,
) -> int:
    if cand.explicit_call_credits is not None:
        return cand.explicit_call_credits
    prov = cand.provider.strip().lower().replace("-", "_")
    if prov == "firecrawl":
        if canonical_path == "/v2/search":
            return compute_search_call_cost("firecrawl", num_results, endpoint=cand.endpoint).billed_credits
        if canonical_path in _FIRECRAWL_ZERO_CREDIT_PATHS:
            return 1
        return max(1, num_results)
    if prov == "tavily":
        capped = min(num_results, TAVILY_MAX_SEARCH_RESULTS)
        return compute_search_call_cost("tavily", capped, endpoint=cand.endpoint, search_depth=search_depth).billed_credits
    if prov == "exa":
        capped = min(num_results, EXA_MAX_SEARCH_RESULTS)
        cost_obj = compute_search_call_cost("exa", capped, endpoint=cand.endpoint)
        return max(1, (cost_obj.cost_micro_usd + 999) // 1_000)
    if prov in ("jina", "jina_reader", "jina_search"):
        cost_obj = compute_search_call_cost("jina", num_results, endpoint=cand.endpoint, ocr_enabled=ocr_enabled)
        return max(1, (cost_obj.billed_tokens + 999) // 1_000)
    return max(1, (num_results + 9) // 10)


def route_cardless_workload(
    candidates: Sequence[CardlessPoolCandidate],
    *,
    workload_kind: str = "search",
    num_results: int = 10,
    min_agent_run_credits: int = 10,
    reserve_credits: int = 50,
    agent_max_credits: Optional[int] = None,
    search_depth: str = "basic",
    ocr_enabled: bool = False,
    now_epoch_utc: int = DEFAULT_REF_EPOCH_UTC,
) -> WorkloadRouteDecision:
    """Route a search or `/v2/agent` workload across a deterministic cardless failover chain."""
    if not isinstance(workload_kind, str) or not workload_kind.strip():
        raise ValueError("workload_kind must be a non-empty str")
    if workload_kind.strip().lower() not in ("search", "agent", "reader", "scrape"):
        raise ValueError(f"Unsupported workload_kind: {workload_kind!r}")

    n_res = _require_pos_int(num_results, "num_results")
    min_agent_cr = _require_pos_int(min_agent_run_credits, "min_agent_run_credits")
    res_cr = _require_pos_int(reserve_credits, "reserve_credits")
    if res_cr < min_agent_cr:
        raise ValueError(f"reserve_credits ({res_cr}) must be >= min_agent_run_credits ({min_agent_cr})")
    req_agent_cap = _require_pos_int(agent_max_credits, "agent_max_credits") if agent_max_credits is not None else min_agent_cr
    _require_strict_bool(ocr_enabled, "ocr_enabled")
    epoch = _require_nonneg_int(now_epoch_utc, "now_epoch_utc")

    if not isinstance(candidates, Sequence) or isinstance(candidates, (str, bytes)):
        raise ValueError("candidates must be a Sequence of CardlessPoolCandidate")

    indexed: List[Tuple[int, int, CardlessPoolCandidate]] = []
    for idx, item in enumerate(candidates):
        if not isinstance(item, CardlessPoolCandidate):
            raise ValueError(f"candidates[{idx}] must be CardlessPoolCandidate")
        if item.pool_reserve_credits is not None and item.pool_reserve_credits < min_agent_cr:
            raise ValueError(
                f"candidates[{idx}].pool_reserve_credits ({item.pool_reserve_credits}) "
                f"must be >= min_agent_run_credits ({min_agent_cr})"
            )
        indexed.append((item.priority, idx, item))
    indexed.sort(key=lambda entry: (entry[0], entry[1]))

    rejected: List[Tuple[str, str]] = []
    for step_idx, (_, _, cand) in enumerate(indexed):
        label = f"{cand.provider}:{cand.endpoint}"
        eff_reserve = cand.pool_reserve_credits if cand.pool_reserve_credits is not None else res_cr

        if cand.requires_card:
            rejected.append((label, "REJECTED_CARD_GATED_CANDIDATE"))
            continue
        sunset_verdict = check_search_endpoint_sunset(cand.endpoint, now_epoch_utc=epoch)
        if not sunset_verdict.allowed:
            rejected.append((label, sunset_verdict.reason_code))
            continue
        if cand.rpm_used >= cand.rpm_limit:
            rejected.append((label, "REJECTED_RPM_WINDOW_EXHAUSTED"))
            continue

        if sunset_verdict.canonical_path == "/v2/agent":
            if req_agent_cap > FIRECRAWL_AGENT_FREE_MAX_CREDITS:
                rejected.append((label, "REJECTED_AGENT_MAX_CREDITS_EXCEEDS_2500_FREE_CEILING"))
                continue
            if cand.agent_free_runs_used < cand.agent_free_runs_limit:
                return WorkloadRouteDecision(
                    True, sunset_verdict.provider, sunset_verdict.canonical_endpoint,
                    0, eff_reserve, cand.remaining_credits, True, step_idx,
                    "ROUTED_AGENT_FREE_DAILY_RUN", tuple(rejected),
                )
            post_free_demand = max(min_agent_cr, req_agent_cap)
            if cand.remaining_credits < eff_reserve + post_free_demand:
                rejected.append((label, "REJECTED_AGENT_POST_FREE_POSITIVE_RESERVE_FLOOR"))
                continue
            return WorkloadRouteDecision(
                True, sunset_verdict.provider, sunset_verdict.canonical_endpoint,
                post_free_demand, eff_reserve, cand.remaining_credits - post_free_demand,
                False, step_idx, "ROUTED_AGENT_ABOVE_POSITIVE_RESERVE", tuple(rejected),
            )

        demand = _demand_credits_for_candidate(cand, sunset_verdict.canonical_path, n_res, search_depth, ocr_enabled)
        if cand.remaining_credits < eff_reserve + demand:
            rejected.append((label, "REJECTED_INSUFFICIENT_CREDITS_ABOVE_POSITIVE_RESERVE"))
            continue
        code = "ROUTED_PRIMARY_CARDLESS" if step_idx == 0 else "ROUTED_DETERMINISTIC_FAILOVER"
        return WorkloadRouteDecision(
            True, sunset_verdict.provider, sunset_verdict.canonical_endpoint,
            demand, eff_reserve, cand.remaining_credits - demand,
            False, step_idx, code, tuple(rejected),
        )

    return WorkloadRouteDecision(
        False, None, None, 0, res_cr, 0, False, None,
        "DEFERRED_ALL_CARDLESS_POOLS_BLOCKED", tuple(rejected),
    )


@dataclass(frozen=True)
class ParetoCandidate:
    """Exact rational candidate for Lock-80 multi-objective `(quality, cost, latency)` selection."""

    candidate_id: str
    provider: str
    endpoint: str
    quality: Fraction
    cost_usd: Fraction
    latency_ms: Fraction
    quota_used: Fraction = Fraction(0, 1)
    quota_cost: Fraction = Fraction(0, 1)
    quota_limit: Fraction = Fraction(1, 1)
    requires_card: bool = False

    def __init__(
        self,
        candidate_id: str,
        provider: str,
        endpoint: str,
        quality: RationalInput,
        cost_usd: RationalInput,
        latency_ms: RationalInput,
        quota_used: RationalInput = Fraction(0, 1),
        quota_cost: RationalInput = Fraction(0, 1),
        quota_limit: RationalInput = Fraction(1, 1),
        requires_card: bool = False,
    ) -> None:
        if not isinstance(candidate_id, str) or not candidate_id.strip():
            raise ValueError("candidate_id must be a non-empty str")
        if not isinstance(provider, str) or not provider.strip():
            raise ValueError("provider must be a non-empty str")
        if not isinstance(endpoint, str) or not endpoint.strip():
            raise ValueError("endpoint must be a non-empty str")
        _require_strict_bool(requires_card, "requires_card")

        object.__setattr__(self, "candidate_id", candidate_id.strip())
        object.__setattr__(self, "provider", provider.strip())
        object.__setattr__(self, "endpoint", endpoint.strip())
        object.__setattr__(self, "quality", _to_exact_fraction(quality, "quality", allow_zero=True))
        object.__setattr__(self, "cost_usd", _to_exact_fraction(cost_usd, "cost_usd", allow_zero=True))
        object.__setattr__(self, "latency_ms", _to_exact_fraction(latency_ms, "latency_ms", allow_zero=False))
        object.__setattr__(self, "quota_used", _to_exact_fraction(quota_used, "quota_used", allow_zero=True))
        object.__setattr__(self, "quota_cost", _to_exact_fraction(quota_cost, "quota_cost", allow_zero=True))
        object.__setattr__(self, "quota_limit", _to_exact_fraction(quota_limit, "quota_limit", allow_zero=False))
        object.__setattr__(self, "requires_card", requires_card)

    @property
    def quality_score(self) -> Fraction:
        return self.quality


def pareto_dominates(incumbent: ParetoCandidate, challenger: ParetoCandidate) -> bool:
    """Return True iff `incumbent` strictly Pareto-dominates `challenger` in exact `Fraction` order."""
    if not isinstance(incumbent, ParetoCandidate) or not isinstance(challenger, ParetoCandidate):
        raise ValueError("pareto_dominates requires ParetoCandidate arguments")
    no_worse = (
        incumbent.quality >= challenger.quality
        and incumbent.cost_usd <= challenger.cost_usd
        and incumbent.latency_ms <= challenger.latency_ms
    )
    if not no_worse:
        return False
    return (
        incumbent.quality > challenger.quality
        or incumbent.cost_usd < challenger.cost_usd
        or incumbent.latency_ms < challenger.latency_ms
    )


def _coerce_pareto_candidate(item: Union[ParetoCandidate, Mapping[str, object]]) -> ParetoCandidate:
    if isinstance(item, ParetoCandidate):
        return item
    if isinstance(item, Mapping):
        q_val = item["quality"] if "quality" in item else item.get("quality_score")
        if q_val is None:
            raise ValueError("Mapping candidate must provide 'quality' or 'quality_score'")
        return ParetoCandidate(
            candidate_id=item["candidate_id"],  # type: ignore[arg-type]
            provider=item.get("provider", "generic"),  # type: ignore[arg-type]
            endpoint=item.get("endpoint", "https://api.firecrawl.dev/v2/search"),  # type: ignore[arg-type]
            quality=q_val,  # type: ignore[arg-type]
            cost_usd=item["cost_usd"],  # type: ignore[arg-type]
            latency_ms=item["latency_ms"],  # type: ignore[arg-type]
            quota_used=item.get("quota_used", Fraction(0, 1)),  # type: ignore[arg-type]
            quota_cost=item.get("quota_cost", Fraction(0, 1)),  # type: ignore[arg-type]
            quota_limit=item.get("quota_limit", Fraction(1, 1)),  # type: ignore[arg-type]
            requires_card=item.get("requires_card", False),  # type: ignore[arg-type]
        )
    raise ValueError(f"Expected ParetoCandidate or Mapping, got {type(item).__name__}")


def select_pareto_lock80_frontier(
    candidates: Sequence[Union[ParetoCandidate, Mapping[str, object]]],
    budget_limit_usd: Optional[RationalInput] = None,
    budget_used_usd: RationalInput = Fraction(0, 1),
    *,
    lock_ratio: RationalInput = LOCK80_BUDGET_RATIO,
    now_epoch_utc: int = DEFAULT_REF_EPOCH_UTC,
    enforce_endpoint_sunset: bool = True,
) -> Tuple[ParetoCandidate, ...]:
    """Select the exact rational Pareto-optimal frontier under an 80-percent budget lock."""
    if not isinstance(candidates, Sequence) or isinstance(candidates, (str, bytes)):
        raise ValueError("candidates must be a Sequence")
    ratio = _to_exact_fraction(lock_ratio, "lock_ratio", allow_zero=False)
    if ratio > 1:
        raise ValueError(f"lock_ratio must be in (0, 1], got {ratio}")
    used_usd = _to_exact_fraction(budget_used_usd, "budget_used_usd", allow_zero=True)
    global_lock_cap = (
        _to_exact_fraction(budget_limit_usd, "budget_limit_usd", allow_zero=False) * ratio
        if budget_limit_usd is not None else None
    )
    epoch = _require_nonneg_int(now_epoch_utc, "now_epoch_utc")
    check_sunset = _require_strict_bool(enforce_endpoint_sunset, "enforce_endpoint_sunset")

    coerced = [_coerce_pareto_candidate(raw_item) for raw_item in candidates]
    seen_ids: set[str] = set()
    for cand in coerced:
        if cand.candidate_id in seen_ids:
            raise ValueError(f"Duplicate candidate_id in Pareto pool: {cand.candidate_id!r}")
        seen_ids.add(cand.candidate_id)

    admissible: List[ParetoCandidate] = []
    for cand in coerced:
        if cand.requires_card:
            continue
        if check_sunset and not check_search_endpoint_sunset(cand.endpoint, now_epoch_utc=epoch).allowed:
            continue
        if cand.quota_used + cand.quota_cost > cand.quota_limit * ratio:
            continue
        if global_lock_cap is not None and (used_usd + cand.cost_usd > global_lock_cap):
            continue
        admissible.append(cand)

    frontier = [
        cand for cand in admissible
        if not any(
            other.candidate_id != cand.candidate_id and pareto_dominates(other, cand)
            for other in admissible
        )
    ]
    frontier.sort(key=lambda c: (-c.quality, c.cost_usd, c.latency_ms, c.candidate_id))
    return tuple(frontier)


__all__ = [
    "CardlessPoolCandidate",
    "CanonicalEndpoint",
    "DEFAULT_REF_EPOCH_UTC",
    "EXA_CONTENT_VIEW_USD_PER_PAGE",
    "EXA_MAX_SEARCH_RESULTS",
    "EXA_TIER_11_25_USD",
    "EXA_TIER_1_10_USD",
    "EXA_TIER_26_100_USD",
    "EndpointSunsetVerdict",
    "FIRECRAWL_AGENT_FREE_DAILY_RUNS",
    "FIRECRAWL_AGENT_FREE_MAX_CREDITS",
    "FIRECRAWL_SEARCH_CREDITS_PER_10_RESULTS",
    "FIRECRAWL_SEARCH_ZDR_CREDITS_PER_10_RESULTS",
    "FIRECRAWL_SHADOW_USD_PER_CREDIT",
    "FIRECRAWL_V1_SUNSET_EPOCH_UTC",
    "GOOGLE_CSE_SUNSET_EPOCH_UTC",
    "JINA_DEFAULT_BASE_TOKENS_PER_PAGE",
    "JINA_DEFAULT_OCR_MULTIPLIER",
    "JINA_USD_PER_MILLION_TOKENS",
    "LOCK80_BUDGET_RATIO",
    "ParetoCandidate",
    "SearchCallCost",
    "TAVILY_ADVANCED_SEARCH_CREDITS",
    "TAVILY_BASIC_SEARCH_CREDITS",
    "TAVILY_MAX_SEARCH_RESULTS",
    "TAVILY_SHADOW_USD_PER_CREDIT",
    "WorkloadRouteDecision",
    "canonicalize_search_endpoint",
    "check_search_endpoint_sunset",
    "compute_search_call_cost",
    "pareto_dominates",
    "route_cardless_workload",
    "select_pareto_lock80_frontier",
]
