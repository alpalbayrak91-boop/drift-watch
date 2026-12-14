"""Hardened Cardless Search & Extract Pareto Router (BLG-51A19FA3 + IS-BLG-83277B4C).

Production drift-watch module integrating the COI=0 hardened cardless search/extract
Pareto router (CE-1..CE-6 from BLG-51A19FA3, CE-8327-1..CE-8327-6 from IS-BLG-83277B4C)
plus transport-layer SSRF/userinfo/HTTP-scheme/non-443-port hardening and Firecrawl
/v2/extract deprecation guarding.

Key invariants:
  - Lock-80 shared-pool Pareto frontier (Exa 10.00 USD/mo -> 8.00 USD; Tavily 1,000 cr/mo
    -> 800 cr; Firecrawl v2 1,000 cr/mo -> 800 cr) verified by two independent methods
    (Method 1 integer milli-USD/credit ceiling vs Method 2 exact fractions.Fraction).
  - Fail-closed endpoint guard blocking Google Custom Search JSON API (HTTP 410 sunset
    2027-01-01, including siterestrict and *.googleapis.com/customsearch*), all Firecrawl
    /v1* paths/keys (with multi-round percent-decoding, backslash normalization, and
    posixpath.normpath), Jina s.jina.ai / jina-ocr-v1 traps, Brave card-required endpoints,
    plaintext http://, URL userinfo (@), and non-443 ports.
  - Zero-credit /v2/agent escape closed via 1 <= min_agent_run_credits <= agent_credit_reserve.
  - Strict input validation rejecting bool, float, NaN, Inf, and negative integers.
  - Zero ASCII-36 characters (USD only) and zero ast.Assert statements (python -O safe).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import hashlib
import ipaddress
import json
import math
import posixpath
import re
from typing import Dict, Final, Optional, Tuple
from urllib.parse import unquote, urlparse

LOCK80_RATIO: Final[Fraction] = Fraction(4, 5)
MIN_AGENT_RUN_CREDITS_FLOOR: Final[int] = 1

EXA_RATES_MILLIS: Final[Dict[str, int]] = {
    "lite": 4,
    "auto": 7,
    "deep": 12,
    "deep-reasoning": 15,
}
EXA_EXTRA_RESULT_MILLIS: Final[int] = 1

EXA_RATES_USD: Final[Dict[str, Fraction]] = {
    mode: Fraction(millis, 1000) for mode, millis in EXA_RATES_MILLIS.items()
}
EXA_EXTRA_RESULT_USD: Final[Fraction] = Fraction(EXA_EXTRA_RESULT_MILLIS, 1000)
BRAVE_SEARCH_RATE_USD: Final[Fraction] = Fraction(5, 1000)

ALLOWED_CARDLESS_HTTP_HOSTS: Final[frozenset[str]] = frozenset(
    {
        "api.exa.ai",
        "api.tavily.com",
        "api.firecrawl.dev",
        "r.jina.ai",
    }
)

ALLOWED_SYMBOLIC_PREFIXES: Final[Tuple[str, ...]] = (
    "exa:/",
    "tavily:/",
    "firecrawl:/v2",
    "jina:r.jina.ai",
)

_MULTI_SLASH_RE: Final[re.Pattern[str]] = re.compile(r"/+")
_PERCENT_ENCODED_RE: Final[re.Pattern[str]] = re.compile(r"%[0-9a-fA-F]{2}")
_BLOCKED_INTERNAL_HOST_SUFFIXES: Final[Tuple[str, ...]] = (
    ".localhost",
    ".local",
    ".internal",
    ".arpa",
)
_BLOCKED_INTERNAL_HOSTS: Final[frozenset[str]] = frozenset(
    {"localhost", "metadata", "metadata.google.internal", "instance-data"}
)


def verify_zero_ascii36(text: str) -> bool:
    """Returns True iff ASCII-36 character does not appear anywhere in text."""
    if not isinstance(text, str):
        raise ValueError("text must be a string")
    return chr(36) not in text


def _require_strict_int(value: object, name: str) -> int:
    """Rejects bool, float, NaN, Inf, str, and non-int objects explicitly (-O safe)."""
    if isinstance(value, bool) or not isinstance(value, int):
        raise ValueError(f"{name} must be a strict int (got {type(value).__name__})")
    return value


def _require_nonneg_int(value: object, name: str) -> int:
    iv = _require_strict_int(value, name)
    if iv < 0:
        raise ValueError(f"{name} must be >= 0 (got {iv})")
    return iv


def _require_pos_int(value: object, name: str) -> int:
    iv = _require_strict_int(value, name)
    if iv <= 0:
        raise ValueError(f"{name} must be >= 1 (got {iv})")
    return iv


def _require_strict_bool(value: object, name: str) -> bool:
    if not isinstance(value, bool):
        raise ValueError(f"{name} must be a bool (got {type(value).__name__})")
    return value


def _coerce_nonneg_rational_usd(value: object, name: str) -> Fraction:
    """Coerces strict int or Fraction to non-negative Fraction; rejects bool, float, NaN, Inf, <0."""
    if isinstance(value, bool):
        raise ValueError(f"{name} cannot be bool")
    if isinstance(value, float):
        if math.isnan(value) or math.isinf(value):
            raise ValueError(f"{name} cannot be NaN or Inf")
        raise ValueError(f"{name} must be exact Fraction or int, not float")
    if isinstance(value, Fraction):
        if value < 0:
            raise ValueError(f"{name} must be >= 0 USD (got {value})")
        return value
    if isinstance(value, int):
        if value < 0:
            raise ValueError(f"{name} must be >= 0 USD (got {value})")
        return Fraction(value, 1)
    raise ValueError(f"{name} must be non-negative Fraction or int (got {type(value).__name__})")


def _ceil_fraction(q: Fraction) -> int:
    """Exact algebraic ceiling of a Fraction without float conversion."""
    if not isinstance(q, Fraction):
        raise ValueError("q must be a Fraction")
    num = q.numerator
    den = q.denominator
    k = -((-num) // den)
    if not (Fraction(k - 1, 1) < q <= Fraction(k, 1)):
        raise ValueError("Rational ceiling postcondition failed")
    return k


@dataclass(frozen=True)
class HardenedProviderSpecV2:
    provider_id: str
    name: str
    pricing_url: str
    card_required: bool
    recurring_monthly: bool
    shared_credit_pool: bool
    monthly_nominal_credits: int
    monthly_nominal_usd_millis: int
    search_rpm_limit: int
    agent_rpm_limit: int
    free_daily_agent_runs: int
    commercial_free_tier_allowed: bool
    notes: str

    def __post_init__(self) -> None:
        _require_nonneg_int(self.monthly_nominal_credits, "monthly_nominal_credits")
        _require_nonneg_int(self.monthly_nominal_usd_millis, "monthly_nominal_usd_millis")
        _require_nonneg_int(self.search_rpm_limit, "search_rpm_limit")
        _require_nonneg_int(self.agent_rpm_limit, "agent_rpm_limit")
        _require_nonneg_int(self.free_daily_agent_runs, "free_daily_agent_runs")

    def lock80_credits(self) -> int:
        return (self.monthly_nominal_credits * 80) // 100

    def lock80_usd(self) -> Fraction:
        return Fraction(self.monthly_nominal_usd_millis, 1000) * LOCK80_RATIO


PROVIDERS_V2_DEC12_2026: Final[Dict[str, HardenedProviderSpecV2]] = {
    "exa": HardenedProviderSpecV2(
        provider_id="exa",
        name="Exa API Free (10.00 USD/mo recurring)",
        pricing_url="https://exa.ai/pricing",
        card_required=False,
        recurring_monthly=True,
        shared_credit_pool=False,
        monthly_nominal_credits=0,
        monthly_nominal_usd_millis=10_000,
        search_rpm_limit=600,
        agent_rpm_limit=0,
        free_daily_agent_runs=0,
        commercial_free_tier_allowed=True,
        notes="10.00 USD/mo cardless (Lite 0.004 USD/search <=10 results = 2,500 nominal / 2,000 Lock-80); +0.001 USD/extra result >10.",
    ),
    "tavily": HardenedProviderSpecV2(
        provider_id="tavily",
        name="Tavily Researcher Free (1,000 shared credits/mo)",
        pricing_url="https://docs.tavily.com/documentation/api-credits",
        card_required=False,
        recurring_monthly=True,
        shared_credit_pool=True,
        monthly_nominal_credits=1000,
        monthly_nominal_usd_millis=0,
        search_rpm_limit=100,
        agent_rpm_limit=0,
        free_daily_agent_runs=0,
        commercial_free_tier_allowed=True,
        notes="1,000 shared credits/mo (800 Lock-80); basic search=1 cr, adv=2 cr; basic extract=1 cr/5 ok URLs (adv=2 cr/5 ok URLs).",
    ),
    "firecrawl_v2": HardenedProviderSpecV2(
        provider_id="firecrawl_v2",
        name="Firecrawl v2 Free (1,000 shared credits/mo)",
        pricing_url="https://docs.firecrawl.dev/rate-limits",
        card_required=False,
        recurring_monthly=True,
        shared_credit_pool=True,
        monthly_nominal_credits=1000,
        monthly_nominal_usd_millis=0,
        search_rpm_limit=10,
        agent_rpm_limit=2,
        free_daily_agent_runs=5,
        commercial_free_tier_allowed=True,
        notes="1,000 shared credits/mo (800 Lock-80), 10 RPM scrape/search/map, 2 RPM crawl/agent, 5 free daily /v2/agent runs.",
    ),
    "jina_reader": HardenedProviderSpecV2(
        provider_id="jina_reader",
        name="Jina Reader r.jina.ai Keyless",
        pricing_url="https://jina.ai/reader/",
        card_required=False,
        recurring_monthly=True,
        shared_credit_pool=False,
        monthly_nominal_credits=0,
        monthly_nominal_usd_millis=0,
        search_rpm_limit=20,
        agent_rpm_limit=0,
        free_daily_agent_runs=0,
        commercial_free_tier_allowed=False,
        notes="20 RPM keyless per IP; s.jina.ai keyless blocked; jina-ocr-v1 40x blocked; free 10M token key is CC-BY-NC.",
    ),
    "brave": HardenedProviderSpecV2(
        provider_id="brave",
        name="Brave Search API Prepaid (5.00 USD/mo credit, card required)",
        pricing_url="https://api-dashboard.search.brave.com/documentation/pricing",
        card_required=True,
        recurring_monthly=True,
        shared_credit_pool=False,
        monthly_nominal_credits=0,
        monthly_nominal_usd_millis=5_000,
        search_rpm_limit=3000,
        agent_rpm_limit=0,
        free_daily_agent_runs=0,
        commercial_free_tier_allowed=True,
        notes="Requires payment card; excluded when cardless_only=True.",
    ),
    "serper": HardenedProviderSpecV2(
        provider_id="serper",
        name="Serper One-Time Signup (2,500 queries)",
        pricing_url="https://exa.ai/blog/best-free-web-search-apis",
        card_required=False,
        recurring_monthly=False,
        shared_credit_pool=False,
        monthly_nominal_credits=0,
        monthly_nominal_usd_millis=0,
        search_rpm_limit=60,
        agent_rpm_limit=0,
        free_daily_agent_runs=0,
        commercial_free_tier_allowed=True,
        notes="One-time 2,500 queries; does not reset monthly.",
    ),
}

PROVIDERS_HARDENED_DEC11_2026: Final[Dict[str, HardenedProviderSpecV2]] = PROVIDERS_V2_DEC12_2026


@dataclass(frozen=True)
class QuotaSnapshot:
    exa_usd_remaining: Fraction = Fraction(8, 1)
    tavily_credits_remaining: int = 800
    firecrawl_credits_remaining: int = 800
    brave_usd_remaining: Fraction = Fraction(4, 1)
    firecrawl_daily_agent_runs_used: int = 0
    exa_rpm_used: int = 0
    tavily_rpm_used: int = 0
    firecrawl_search_rpm_used: int = 0
    firecrawl_agent_rpm_used: int = 0
    jina_rpm_used: int = 0
    brave_rpm_used: int = 0

    def __post_init__(self) -> None:
        exa_val = _coerce_nonneg_rational_usd(self.exa_usd_remaining, "exa_usd_remaining")
        brave_val = _coerce_nonneg_rational_usd(self.brave_usd_remaining, "brave_usd_remaining")
        object.__setattr__(self, "exa_usd_remaining", exa_val)
        object.__setattr__(self, "brave_usd_remaining", brave_val)
        _require_nonneg_int(self.tavily_credits_remaining, "tavily_credits_remaining")
        _require_nonneg_int(self.firecrawl_credits_remaining, "firecrawl_credits_remaining")
        _require_nonneg_int(self.firecrawl_daily_agent_runs_used, "firecrawl_daily_agent_runs_used")
        _require_nonneg_int(self.exa_rpm_used, "exa_rpm_used")
        _require_nonneg_int(self.tavily_rpm_used, "tavily_rpm_used")
        _require_nonneg_int(self.firecrawl_search_rpm_used, "firecrawl_search_rpm_used")
        _require_nonneg_int(self.firecrawl_agent_rpm_used, "firecrawl_agent_rpm_used")
        _require_nonneg_int(self.jina_rpm_used, "jina_rpm_used")
        _require_nonneg_int(self.brave_rpm_used, "brave_rpm_used")


def _multi_unquote(raw: str, max_rounds: int = 3) -> str:
    cur = raw
    for _ in range(max_rounds):
        nxt = unquote(cur)
        if nxt == cur:
            break
        cur = nxt
    return cur


def normalize_url_path(raw_path: str) -> str:
    """Canonicalizes URL/symbolic paths via unquoting, semicolon stripping, slash collapsing, and normpath."""
    if not isinstance(raw_path, str):
        raise ValueError("raw_path must be a string")
    decoded = _multi_unquote(raw_path).replace("\\", "/").strip()
    if not decoded:
        return "/"
    if not decoded.startswith("/"):
        decoded = "/" + decoded
    collapsed = _MULTI_SLASH_RE.sub("/", decoded)
    stripped_params = "/".join(seg.split(";", 1)[0] for seg in collapsed.split("/"))
    collapsed_clean = _MULTI_SLASH_RE.sub("/", stripped_params)
    normed = posixpath.normpath(collapsed_clean)
    normed = _MULTI_SLASH_RE.sub("/", normed)
    if not normed.startswith("/"):
        normed = "/" + normed
    return normed.lower()


def _is_blocked_internal_host(host: str) -> bool:
    """Returns True iff host is loopback, RFC1918/private, link-local, metadata, or obfuscated numeric IP."""
    h = host.strip().lower().rstrip(".")
    if not h:
        return True
    if h in _BLOCKED_INTERNAL_HOSTS or any(h.endswith(suf) for suf in _BLOCKED_INTERNAL_HOST_SUFFIXES):
        return True
    try:
        ip_obj = ipaddress.ip_address(h)
        if (
            ip_obj.is_private
            or ip_obj.is_loopback
            or ip_obj.is_link_local
            or ip_obj.is_multicast
            or ip_obj.is_reserved
            or ip_obj.is_unspecified
            or not ip_obj.is_global
        ):
            return True
        return False
    except ValueError:
        pass
    # Reject single-label integer/hex IPv4 obfuscation (e.g. 2130706433, 0x7f000001) and octal dotted quads
    if h.isdigit() or h.startswith("0x"):
        return True
    parts = h.split(".")
    if len(parts) == 4 and all(p.isdigit() for p in parts):
        if any(len(p) > 1 and p.startswith("0") for p in parts):
            return True
    return False


def _check_jina_reader_embedded_target(target_raw: str) -> Tuple[bool, str]:
    """Validates the embedded target URL passed to r.jina.ai/<target> against SSRF and non-HTTP schemes."""
    target = target_raw.strip().lstrip("/")
    if not target:
        return True, "ALLOWED"
    if "://" in target:
        t_parsed = urlparse(target)
        t_scheme = (t_parsed.scheme or "").lower()
        if t_scheme not in ("http", "https"):
            return False, f"BLOCKED_JINA_TARGET_SCHEME:{t_scheme}"
    else:
        t_first = target.split("/", 1)[0]
        if ":" in t_first and not t_first.startswith("["):
            maybe_scheme, maybe_rest = t_first.split(":", 1)
            if maybe_scheme.isalpha() and not maybe_rest.isdigit():
                return False, f"BLOCKED_JINA_TARGET_SCHEME:{maybe_scheme}"
        t_parsed = urlparse(f"https://{target}")
    if t_parsed.username is not None or t_parsed.password is not None or "@" in (t_parsed.netloc or ""):
        return False, "BLOCKED_JINA_TARGET_USERINFO"
    t_host = (t_parsed.hostname or "").lower().rstrip(".")
    if not t_host:
        return False, "BLOCKED_JINA_SSRF_TARGET:empty"
    if _is_blocked_internal_host(t_host):
        return False, f"BLOCKED_JINA_SSRF_TARGET:{t_host}"
    return True, "ALLOWED"


def check_endpoint_allowed(
    endpoint_or_url: str,
    *,
    allow_deprecated_firecrawl_v2_extract: bool = False,
) -> Tuple[bool, str]:
    """Fail-closed endpoint guard blocking Google CSE, Firecrawl v1, traps, HTTP, userinfo, and non-443 ports."""
    if not isinstance(endpoint_or_url, str):
        raise ValueError("endpoint_or_url must be a string")
    _require_strict_bool(
        allow_deprecated_firecrawl_v2_extract,
        "allow_deprecated_firecrawl_v2_extract",
    )
    stripped = endpoint_or_url.strip()
    if not stripped:
        return False, "INVALID_EMPTY_ENDPOINT"
    if any(ord(ch) < 32 or ord(ch) == 127 for ch in stripped):
        return False, "INVALID_CONTROL_CHAR_ENDPOINT"

    decoded_full = _multi_unquote(stripped).replace("\\", "/").strip().lower()
    if any(ord(ch) < 32 or ord(ch) == 127 for ch in decoded_full):
        return False, "INVALID_CONTROL_CHAR_ENDPOINT"

    if "jina-ocr-v1" in decoded_full:
        return False, "BLOCKED_COST_OR_AUTH_TRAP:jina-ocr-v1"

    base_no_qf = decoded_full.split("?", 1)[0].split("#", 1)[0].strip()
    if not base_no_qf:
        return False, "INVALID_EMPTY_ENDPOINT"
    if _PERCENT_ENCODED_RE.search(base_no_qf):
        return False, "BLOCKED_RESIDUAL_PERCENT_ENCODING"

    symbolic_namespaces = ("firecrawl", "google", "jina", "brave", "exa", "tavily", "serper")
    for ns in symbolic_namespaces:
        if base_no_qf == ns or base_no_qf.startswith(f"{ns}:"):
            if base_no_qf.startswith(f"{ns}://"):
                rest = base_no_qf[len(ns) + 3 :]
            elif base_no_qf.startswith(f"{ns}:"):
                rest = base_no_qf[len(ns) + 1 :]
            else:
                rest = ""
            rest_clean = rest.strip()
            if ns == "google":
                if (
                    not rest_clean
                    or "custom-search" in rest_clean
                    or "customsearch" in rest_clean
                    or rest_clean.startswith("cse")
                    or "/cse" in rest_clean
                ):
                    return False, "RETIRED_HTTP_410:google:custom-search-json-2027-01-01"
                return False, f"BLOCKED_UNVERIFIED_SYMBOLIC:google:{rest_clean}"
            if ns == "firecrawl":
                norm_sym_path = normalize_url_path(rest_clean)
                if norm_sym_path == "/v1" or norm_sym_path.startswith("/v1/"):
                    return False, f"RETIRED_HTTP_410:firecrawl:{norm_sym_path}"
                if (
                    not allow_deprecated_firecrawl_v2_extract
                    and (norm_sym_path == "/v2/extract" or norm_sym_path.startswith("/v2/extract/"))
                ):
                    return False, "DEPRECATED_USE_AGENT:firecrawl:/v2/agent"
                if norm_sym_path == "/v2" or norm_sym_path.startswith("/v2/"):
                    return True, "ALLOWED"
                return False, f"BLOCKED_UNVERIFIED_FIRECRAWL_PATH:{norm_sym_path}"
            if ns == "jina":
                if "s.jina.ai" in rest_clean:
                    return False, "BLOCKED_COST_OR_AUTH_TRAP:jina:s.jina.ai"
                if rest_clean == "r.jina.ai":
                    return True, "ALLOWED"
                if rest_clean.startswith("r.jina.ai/"):
                    embedded = rest_clean[len("r.jina.ai/") :]
                    return _check_jina_reader_embedded_target(embedded)
                return False, f"BLOCKED_UNVERIFIED_JINA_KEY:{rest_clean}"
            if ns == "brave":
                return False, "BLOCKED_CARD_REQUIRED:brave"
            if ns in ("exa", "tavily"):
                norm_sym_path = normalize_url_path(rest_clean)
                canonical_sym = f"{ns}:{norm_sym_path}"
                if any(canonical_sym.startswith(pref) for pref in ALLOWED_SYMBOLIC_PREFIXES):
                    return True, "ALLOWED"
                return False, f"BLOCKED_UNVERIFIED_SYMBOLIC:{canonical_sym}"
            if ns == "serper":
                return False, "BLOCKED_ONE_TIME_NON_RECURRING:serper"

    if "://" in decoded_full:
        parsed = urlparse(decoded_full)
        scheme = (parsed.scheme or "").lower()
        if scheme != "https":
            return False, f"BLOCKED_NON_HTTPS_SCHEME:{scheme}"
    else:
        authority_candidate = base_no_qf.split("/", 1)[0]
        if "@" in authority_candidate:
            return False, "BLOCKED_URL_USERINFO"
        if ":" in authority_candidate:
            host_candidate, port_candidate = authority_candidate.rsplit(":", 1)
            if not port_candidate.isdigit() or not host_candidate:
                return False, f"BLOCKED_UNSUPPORTED_SCHEME_OR_KEY:{base_no_qf}"
        parsed = urlparse(f"https://{decoded_full}")

    if parsed.username is not None or parsed.password is not None or "@" in (parsed.netloc or ""):
        return False, "BLOCKED_URL_USERINFO"

    try:
        port = parsed.port
    except ValueError:
        return False, "INVALID_URL_PORT"
    if port is not None and port != 443:
        return False, f"BLOCKED_NON_443_PORT:{port}"

    host = (parsed.hostname or "").lower().rstrip(".")
    if not host:
        return False, "INVALID_EMPTY_HOST"
    norm_path = normalize_url_path(parsed.path or "/")

    if (
        host == "googleapis.com"
        or host.endswith(".googleapis.com")
    ) and (
        norm_path == "/customsearch"
        or norm_path.startswith("/customsearch/")
    ):
        return False, "RETIRED_HTTP_410:google:custom-search-json-2027-01-01"

    if host == "api.firecrawl.dev" or host.endswith(".firecrawl.dev"):
        if norm_path == "/v1" or norm_path.startswith("/v1/"):
            return False, f"RETIRED_HTTP_410:firecrawl:{norm_path}"
        if (
            not allow_deprecated_firecrawl_v2_extract
            and (norm_path == "/v2/extract" or norm_path.startswith("/v2/extract/"))
        ):
            return False, "DEPRECATED_USE_AGENT:firecrawl:/v2/agent"
        if host == "api.firecrawl.dev" and (norm_path == "/v2" or norm_path.startswith("/v2/")):
            return True, "ALLOWED"
        return False, f"BLOCKED_UNVERIFIED_FIRECRAWL_ENDPOINT:{host}{norm_path}"

    if host == "s.jina.ai" or host.endswith(".s.jina.ai"):
        return False, "BLOCKED_COST_OR_AUTH_TRAP:jina:s.jina.ai"

    if host == "api.search.brave.com" or host.endswith(".search.brave.com"):
        return False, "BLOCKED_CARD_REQUIRED:brave"

    if host == "r.jina.ai":
        return _check_jina_reader_embedded_target(parsed.path or "")

    if host in ALLOWED_CARDLESS_HTTP_HOSTS:
        return True, "ALLOWED"

    return False, f"BLOCKED_UNVERIFIED_HOST:{host}"


def exa_search_cost_usd(mode: str = "lite", num_results: int = 10) -> Fraction:
    if not isinstance(mode, str) or mode not in EXA_RATES_USD:
        raise ValueError(f"Unsupported Exa mode: {mode!r}")
    n_res = _require_pos_int(num_results, "num_results")
    extra = max(0, n_res - 10)
    return EXA_RATES_USD[mode] + EXA_EXTRA_RESULT_USD * Fraction(extra, 1)


def tavily_search_credits(depth: str = "basic") -> int:
    if depth == "basic":
        return 1
    if depth == "advanced":
        return 2
    raise ValueError(f"Unsupported Tavily search depth: {depth!r}")


def tavily_extract_credits(successful_urls: int, advanced: bool = False) -> int:
    urls = _require_nonneg_int(successful_urls, "successful_urls")
    adv = _require_strict_bool(advanced, "advanced")
    if urls == 0:
        return 0
    chunks_m1 = (urls + 4) // 5
    chunks_m2 = _ceil_fraction(Fraction(urls, 5))
    if chunks_m1 != chunks_m2:
        raise ValueError("Tavily extract ceiling parity mismatch")
    return chunks_m1 * (2 if adv else 1)


def firecrawl_v2_search_credits(result_count: int) -> int:
    n_res = _require_pos_int(result_count, "result_count")
    credits_m1 = ((n_res + 9) // 10) * 2
    credits_m2 = _ceil_fraction(Fraction(n_res, 10)) * 2
    if credits_m1 != credits_m2:
        raise ValueError("Firecrawl search ceiling parity mismatch")
    return credits_m1


def pareto_lock80_method2_fraction(
    exa_searches: int,
    tavily_searches: int,
    tavily_extract_urls: int,
    firecrawl_searches: int,
    firecrawl_scrape_urls: int,
    *,
    num_results: int = 10,
    exa_num_results: Optional[int] = None,
    firecrawl_num_results: Optional[int] = None,
    exa_mode: str = "lite",
    tavily_depth: str = "basic",
    tavily_advanced_extract: bool = False,
    firecrawl_paid_agent_credits: int = 0,
) -> Tuple[bool, Dict[str, Fraction]]:
    """Method-2 independent rational verification using pure fractions.Fraction against 4/5 Lock-80."""
    s_exa = _require_nonneg_int(exa_searches, "exa_searches")
    s_tav = _require_nonneg_int(tavily_searches, "tavily_searches")
    e_tav = _require_nonneg_int(tavily_extract_urls, "tavily_extract_urls")
    s_fc = _require_nonneg_int(firecrawl_searches, "firecrawl_searches")
    e_fc = _require_nonneg_int(firecrawl_scrape_urls, "firecrawl_scrape_urls")
    a_fc = _require_nonneg_int(firecrawl_paid_agent_credits, "firecrawl_paid_agent_credits")
    base_n = _require_pos_int(num_results, "num_results")
    n_exa = _require_pos_int(exa_num_results, "exa_num_results") if exa_num_results is not None else base_n
    n_fc = _require_pos_int(firecrawl_num_results, "firecrawl_num_results") if firecrawl_num_results is not None else base_n
    adv_ext = _require_strict_bool(tavily_advanced_extract, "tavily_advanced_extract")

    exa_unit_usd = exa_search_cost_usd(exa_mode, n_exa)
    exa_total_usd = Fraction(s_exa, 1) * exa_unit_usd
    exa_nominal_usd = Fraction(PROVIDERS_V2_DEC12_2026["exa"].monthly_nominal_usd_millis, 1000)
    exa_ratio = exa_total_usd / exa_nominal_usd

    tav_unit_cr = Fraction(tavily_search_credits(tavily_depth), 1)
    tav_ext_chunks = 0 if e_tav == 0 else _ceil_fraction(Fraction(e_tav, 5))
    tav_ext_cr = Fraction(tav_ext_chunks * (2 if adv_ext else 1), 1)
    tav_total_cr = Fraction(s_tav, 1) * tav_unit_cr + tav_ext_cr
    tav_nominal_cr = Fraction(PROVIDERS_V2_DEC12_2026["tavily"].monthly_nominal_credits, 1)
    tav_ratio = tav_total_cr / tav_nominal_cr

    fc_unit_cr = Fraction(_ceil_fraction(Fraction(n_fc, 10)) * 2, 1)
    fc_total_cr = Fraction(s_fc, 1) * fc_unit_cr + Fraction(e_fc + a_fc, 1)
    fc_nominal_cr = Fraction(PROVIDERS_V2_DEC12_2026["firecrawl_v2"].monthly_nominal_credits, 1)
    fc_ratio = fc_total_cr / fc_nominal_cr

    feasible = (exa_ratio <= LOCK80_RATIO) and (tav_ratio <= LOCK80_RATIO) and (fc_ratio <= LOCK80_RATIO)
    ratios: Dict[str, Fraction] = {
        "exa_ratio": exa_ratio,
        "tavily_ratio": tav_ratio,
        "firecrawl_ratio": fc_ratio,
        "exa_usd": exa_total_usd,
        "tavily_credits": tav_total_cr,
        "firecrawl_credits": fc_total_cr,
    }
    return feasible, ratios


def is_pareto_feasible_lock80(
    exa_searches: int,
    tavily_searches: int,
    tavily_extract_urls: int,
    firecrawl_searches: int,
    firecrawl_scrape_urls: int,
    *,
    num_results: int = 10,
    exa_num_results: Optional[int] = None,
    firecrawl_num_results: Optional[int] = None,
    exa_mode: str = "lite",
    tavily_depth: str = "basic",
    tavily_advanced_extract: bool = False,
    firecrawl_paid_agent_credits: int = 0,
) -> bool:
    """Dynamic result-count & depth-aware Lock-80 feasibility check with Method-1/Method-2 cross-check."""
    s_exa = _require_nonneg_int(exa_searches, "exa_searches")
    s_tav = _require_nonneg_int(tavily_searches, "tavily_searches")
    e_tav = _require_nonneg_int(tavily_extract_urls, "tavily_extract_urls")
    s_fc = _require_nonneg_int(firecrawl_searches, "firecrawl_searches")
    e_fc = _require_nonneg_int(firecrawl_scrape_urls, "firecrawl_scrape_urls")
    a_fc = _require_nonneg_int(firecrawl_paid_agent_credits, "firecrawl_paid_agent_credits")
    base_n = _require_pos_int(num_results, "num_results")
    n_exa = _require_pos_int(exa_num_results, "exa_num_results") if exa_num_results is not None else base_n
    n_fc = _require_pos_int(firecrawl_num_results, "firecrawl_num_results") if firecrawl_num_results is not None else base_n
    adv_ext = _require_strict_bool(tavily_advanced_extract, "tavily_advanced_extract")
    if not isinstance(exa_mode, str) or exa_mode not in EXA_RATES_MILLIS:
        raise ValueError(f"Unsupported Exa mode: {exa_mode!r}")

    exa_unit_millis = EXA_RATES_MILLIS[exa_mode] + max(0, n_exa - 10) * EXA_EXTRA_RESULT_MILLIS
    exa_lock80_millis = (PROVIDERS_V2_DEC12_2026["exa"].monthly_nominal_usd_millis * 80) // 100
    exa_ok_m1 = (s_exa * exa_unit_millis) <= exa_lock80_millis

    tav_search_cr = s_tav * tavily_search_credits(tavily_depth)
    tav_ext_cr = tavily_extract_credits(e_tav, advanced=adv_ext)
    tav_ok_m1 = (tav_search_cr + tav_ext_cr) <= PROVIDERS_V2_DEC12_2026["tavily"].lock80_credits()

    fc_search_cr = s_fc * firecrawl_v2_search_credits(n_fc)
    fc_ok_m1 = (fc_search_cr + e_fc + a_fc) <= PROVIDERS_V2_DEC12_2026["firecrawl_v2"].lock80_credits()
    feasible_m1 = exa_ok_m1 and tav_ok_m1 and fc_ok_m1

    feasible_m2, _ = pareto_lock80_method2_fraction(
        s_exa,
        s_tav,
        e_tav,
        s_fc,
        e_fc,
        num_results=base_n,
        exa_num_results=n_exa,
        firecrawl_num_results=n_fc,
        exa_mode=exa_mode,
        tavily_depth=tavily_depth,
        tavily_advanced_extract=adv_ext,
        firecrawl_paid_agent_credits=a_fc,
    )
    if feasible_m1 != feasible_m2:
        raise ValueError("Method-1 integer vs Method-2 Fraction Lock-80 feasibility mismatch")
    return feasible_m1


def pareto_dominates_lock80(
    candidate: Tuple[int, int, int, int, int],
    baseline: Tuple[int, int, int, int, int],
    *,
    num_results: int = 10,
    exa_mode: str = "lite",
    tavily_depth: str = "basic",
    tavily_advanced_extract: bool = False,
) -> bool:
    """Returns True iff both allocations are Lock-80 feasible and candidate Pareto-dominates baseline."""
    if len(candidate) != 5 or len(baseline) != 5:
        raise ValueError("candidate and baseline must be 5-tuples (s_exa, s_tav, e_tav, s_fc, e_fc)")
    cand_ok = is_pareto_feasible_lock80(
        *candidate,
        num_results=num_results,
        exa_mode=exa_mode,
        tavily_depth=tavily_depth,
        tavily_advanced_extract=tavily_advanced_extract,
    )
    base_ok = is_pareto_feasible_lock80(
        *baseline,
        num_results=num_results,
        exa_mode=exa_mode,
        tavily_depth=tavily_depth,
        tavily_advanced_extract=tavily_advanced_extract,
    )
    if not (cand_ok and base_ok):
        return False
    cand_searches = candidate[0] + candidate[1] + candidate[3]
    cand_extracts = candidate[2] + candidate[4]
    base_searches = baseline[0] + baseline[1] + baseline[3]
    base_extracts = baseline[2] + baseline[4]
    return (
        cand_searches >= base_searches
        and cand_extracts >= base_extracts
        and (cand_searches > base_searches or cand_extracts > base_extracts)
    )


def max_pareto_extract_urls_for_searches_lock80(
    total_searches: int,
    *,
    num_results: int = 10,
) -> int:
    """Exact maximum Lock-80 shared-pool extract URLs achievable for a target monthly search count."""
    target_s = _require_nonneg_int(total_searches, "total_searches")
    n_res = _require_pos_int(num_results, "num_results")
    exa_unit_millis = EXA_RATES_MILLIS["lite"] + max(0, n_res - 10) * EXA_EXTRA_RESULT_MILLIS
    s_exa_max = 8000 // exa_unit_millis
    fc_unit_cr = firecrawl_v2_search_credits(n_res)
    s_fc_max = 800 // fc_unit_cr
    s_tav_max = 800
    if target_s > s_exa_max + s_fc_max + s_tav_max:
        raise ValueError(f"total_searches={target_s} exceeds Lock-80 maximum {s_exa_max + s_fc_max + s_tav_max}")

    rem_s = max(0, target_s - s_exa_max)
    if fc_unit_cr <= 5:
        use_fc = min(rem_s, s_fc_max)
        use_tav = rem_s - use_fc
    else:
        use_tav = min(rem_s, s_tav_max)
        use_fc = rem_s - use_tav
    e_tav = (800 - use_tav) * 5
    e_fc = 800 - use_fc * fc_unit_cr
    return e_tav + e_fc


def can_route_agent_v2(
    daily_used: int,
    daily_cap: int,
    credits_remaining: int,
    reserve: int,
    min_agent_run_credits: int = MIN_AGENT_RUN_CREDITS_FLOOR,
    rpm_used: int = 0,
    rpm_cap: int = 2,
) -> bool:
    """Pure boolean mirror of Lean canRouteAgentV2 enforcing 1 <= min_agent_run_credits <= reserve."""
    d_used = _require_nonneg_int(daily_used, "daily_used")
    d_cap = _require_nonneg_int(daily_cap, "daily_cap")
    rem = _require_nonneg_int(credits_remaining, "credits_remaining")
    res = _require_strict_int(reserve, "reserve")
    min_cr = _require_strict_int(min_agent_run_credits, "min_agent_run_credits")
    r_used = _require_nonneg_int(rpm_used, "rpm_used")
    r_cap = _require_nonneg_int(rpm_cap, "rpm_cap")
    return (
        min_cr >= 1
        and res >= min_cr
        and r_used < r_cap
        and (d_used < d_cap or rem >= res)
    )


def route_workload_hardened(
    operation: str,
    snapshot: Optional[QuotaSnapshot] = None,
    *,
    num_results: int = 10,
    extract_urls: int = 1,
    exa_mode: str = "lite",
    tavily_depth: str = "basic",
    tavily_advanced_extract: bool = False,
    needs_js_render: bool = False,
    cardless_only: bool = True,
    commercial_only: bool = False,
    min_agent_run_credits: int = MIN_AGENT_RUN_CREDITS_FLOOR,
    agent_credit_reserve: int = 10,
) -> Tuple[str, str]:
    """Hardened cost-aware, burst-RPM-aware, cardless-safe router returning (provider_id, reason)."""
    if not isinstance(operation, str):
        raise ValueError("operation must be a string")
    if snapshot is not None and not isinstance(snapshot, QuotaSnapshot):
        raise ValueError("snapshot must be a QuotaSnapshot or None")
    snap = snapshot if snapshot is not None else QuotaSnapshot()

    _require_strict_bool(tavily_advanced_extract, "tavily_advanced_extract")
    _require_strict_bool(needs_js_render, "needs_js_render")
    _require_strict_bool(cardless_only, "cardless_only")
    _require_strict_bool(commercial_only, "commercial_only")

    min_ag_cr = _require_pos_int(min_agent_run_credits, "min_agent_run_credits")
    ag_reserve = _require_strict_int(agent_credit_reserve, "agent_credit_reserve")
    if ag_reserve < min_ag_cr:
        raise ValueError(
            f"agent_credit_reserve ({ag_reserve}) must be >= min_agent_run_credits ({min_ag_cr})"
        )

    if operation == "search":
        n_res = _require_pos_int(num_results, "num_results")
        exa_cost = exa_search_cost_usd(exa_mode, n_res)
        exa_spec = PROVIDERS_V2_DEC12_2026["exa"]
        if snap.exa_usd_remaining >= exa_cost and snap.exa_rpm_used + 1 <= exa_spec.search_rpm_limit:
            return "exa", "OK_EXA_CARDLESS"

        tav_cost = tavily_search_credits(tavily_depth)
        tav_spec = PROVIDERS_V2_DEC12_2026["tavily"]
        if snap.tavily_credits_remaining >= tav_cost and snap.tavily_rpm_used + 1 <= tav_spec.search_rpm_limit:
            return "tavily", "OK_TAVILY_CARDLESS"

        fc_cost = firecrawl_v2_search_credits(n_res)
        fc_spec = PROVIDERS_V2_DEC12_2026["firecrawl_v2"]
        if (
            snap.firecrawl_credits_remaining >= fc_cost
            and snap.firecrawl_search_rpm_used + 1 <= fc_spec.search_rpm_limit
        ):
            return "firecrawl_v2", "OK_FIRECRAWL_V2_CARDLESS"

        if not cardless_only:
            brave_spec = PROVIDERS_V2_DEC12_2026["brave"]
            brave_pages = _ceil_fraction(Fraction(n_res, 20))
            brave_cost = BRAVE_SEARCH_RATE_USD * Fraction(brave_pages, 1)
            if (
                snap.brave_usd_remaining >= brave_cost
                and snap.brave_rpm_used + brave_pages <= brave_spec.search_rpm_limit
            ):
                return "brave", "OK_BRAVE_CARD_FALLBACK"

        return "EXHAUSTED_WAIT_RESET", "ERR_INSUFFICIENT_CREDITS_OR_RPM"

    if operation == "extract":
        n_urls = _require_pos_int(extract_urls, "extract_urls")
        fc_spec = PROVIDERS_V2_DEC12_2026["firecrawl_v2"]
        tav_spec = PROVIDERS_V2_DEC12_2026["tavily"]
        jina_spec = PROVIDERS_V2_DEC12_2026["jina_reader"]
        jina_allowed = (not commercial_only) or jina_spec.commercial_free_tier_allowed

        if needs_js_render:
            if (
                snap.firecrawl_credits_remaining >= n_urls
                and snap.firecrawl_search_rpm_used + n_urls <= fc_spec.search_rpm_limit
            ):
                return "firecrawl_v2", "OK_FIRECRAWL_V2_JS"
            if jina_allowed and snap.jina_rpm_used + n_urls <= jina_spec.search_rpm_limit:
                return "jina_reader", "OK_JINA_KEYLESS_FALLBACK"
            return "EXHAUSTED_WAIT_RESET", "ERR_EXTRACT_JS_RPM_OR_CREDITS"

        tav_cost = tavily_extract_credits(n_urls, advanced=tavily_advanced_extract)
        tav_requests = _ceil_fraction(Fraction(n_urls, 20))
        if (
            snap.tavily_credits_remaining >= tav_cost
            and snap.tavily_rpm_used + tav_requests <= tav_spec.search_rpm_limit
        ):
            return "tavily", "OK_TAVILY_STATIC_EXTRACT"

        if (
            snap.firecrawl_credits_remaining >= n_urls
            and snap.firecrawl_search_rpm_used + n_urls <= fc_spec.search_rpm_limit
        ):
            return "firecrawl_v2", "OK_FIRECRAWL_V2_STATIC_FALLBACK"

        if jina_allowed and snap.jina_rpm_used + n_urls <= jina_spec.search_rpm_limit:
            return "jina_reader", "OK_JINA_KEYLESS_FALLBACK"

        return "EXHAUSTED_WAIT_RESET", "ERR_ALL_EXTRACT_POOLS_EXHAUSTED"

    if operation == "agent_research":
        fc_spec = PROVIDERS_V2_DEC12_2026["firecrawl_v2"]
        if snap.firecrawl_agent_rpm_used >= fc_spec.agent_rpm_limit:
            return "EXHAUSTED_WAIT_RESET", "ERR_FIRECRAWL_AGENT_2RPM_CAP"
        if not can_route_agent_v2(
            daily_used=snap.firecrawl_daily_agent_runs_used,
            daily_cap=fc_spec.free_daily_agent_runs,
            credits_remaining=snap.firecrawl_credits_remaining,
            reserve=ag_reserve,
            min_agent_run_credits=min_ag_cr,
            rpm_used=snap.firecrawl_agent_rpm_used,
            rpm_cap=fc_spec.agent_rpm_limit,
        ):
            return "EXHAUSTED_WAIT_RESET", "ERR_FIRECRAWL_AGENT_DAILY_AND_CREDITS_EXHAUSTED"
        if snap.firecrawl_daily_agent_runs_used < fc_spec.free_daily_agent_runs:
            return "firecrawl_v2", "OK_FIRECRAWL_AGENT_FREE_DAILY_SLOT"
        return "firecrawl_v2", "OK_FIRECRAWL_AGENT_CREDIT_FALLBACK"

    raise ValueError(f"Unsupported operation: {operation!r}")


def build_pareto_capacity_receipt_v2() -> Dict[str, object]:
    """Builds deterministic Lock-80 Pareto & remediation receipt (zero ast.Assert, zero chr(36))."""
    legacy_50_50 = (2000, 400, 2000, 200, 400)
    comparative_2600 = (2000, 200, 3000, 400, 0)
    payload: Dict[str, object] = {
        "schema_version": "drift_watch.cardless_search_pareto_router.v2",
        "upstream_findings": ["BLG-51A19FA3", "IS-BLG-83277B4C"],
        "pareto_corners_lock80_num_results_10": {
            "search_max_corner": {
                "allocation": list((2000, 800, 0, 400, 0)),
                "searches_per_month": 3200,
                "extract_urls_per_month": 0,
                "feasible": is_pareto_feasible_lock80(2000, 800, 0, 400, 0, num_results=10),
            },
            "comparative_knee_corner": {
                "allocation": list((2000, 0, 4000, 400, 0)),
                "searches_per_month": 2400,
                "extract_urls_per_month": 4000,
                "feasible": is_pareto_feasible_lock80(2000, 0, 4000, 400, 0, num_results=10),
            },
            "comparative_2600_dominating_point": {
                "allocation": list(comparative_2600),
                "searches_per_month": 2600,
                "extract_urls_per_month": 3000,
                "feasible": is_pareto_feasible_lock80(*comparative_2600, num_results=10),
                "dominates_legacy_50_50": pareto_dominates_lock80(
                    comparative_2600, legacy_50_50, num_results=10
                ),
            },
            "legacy_50_50_interior_point": {
                "allocation": list(legacy_50_50),
                "searches_per_month": 2600,
                "extract_urls_per_month": 2400,
                "feasible": is_pareto_feasible_lock80(*legacy_50_50, num_results=10),
            },
            "extract_max_corner": {
                "allocation": list((2000, 0, 4000, 0, 800)),
                "searches_per_month": 2000,
                "extract_urls_per_month": 4800,
                "feasible": is_pareto_feasible_lock80(2000, 0, 4000, 0, 800, num_results=10),
            },
            "simultaneous_3200_and_4800_claim": {
                "feasible": is_pareto_feasible_lock80(2000, 800, 4000, 400, 800, num_results=10),
            },
        },
        "dynamic_num_results_20_regression": {
            "legacy_3200_corner_at_20_results_feasible": is_pareto_feasible_lock80(
                2000, 800, 0, 400, 0, num_results=20
            ),
            "recalibrated_20_results_corner_feasible": is_pareto_feasible_lock80(
                571, 800, 0, 200, 0, num_results=20
            ),
        },
        "min_agent_run_credits_floor": MIN_AGENT_RUN_CREDITS_FLOOR,
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    if not verify_zero_ascii36(canonical):
        raise ValueError("ASCII-36 character detected in v2 receipt")
    payload["sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    return payload


__all__ = [
    "ALLOWED_CARDLESS_HTTP_HOSTS",
    "ALLOWED_SYMBOLIC_PREFIXES",
    "BRAVE_SEARCH_RATE_USD",
    "EXA_EXTRA_RESULT_MILLIS",
    "EXA_EXTRA_RESULT_USD",
    "EXA_RATES_MILLIS",
    "EXA_RATES_USD",
    "HardenedProviderSpecV2",
    "LOCK80_RATIO",
    "MIN_AGENT_RUN_CREDITS_FLOOR",
    "PROVIDERS_HARDENED_DEC11_2026",
    "PROVIDERS_V2_DEC12_2026",
    "QuotaSnapshot",
    "build_pareto_capacity_receipt_v2",
    "can_route_agent_v2",
    "check_endpoint_allowed",
    "exa_search_cost_usd",
    "firecrawl_v2_search_credits",
    "is_pareto_feasible_lock80",
    "max_pareto_extract_urls_for_searches_lock80",
    "normalize_url_path",
    "pareto_dominates_lock80",
    "pareto_lock80_method2_fraction",
    "route_workload_hardened",
    "tavily_extract_credits",
    "tavily_search_credits",
    "verify_zero_ascii36",
]
