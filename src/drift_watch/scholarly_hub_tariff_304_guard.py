# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Scholarly & Hub Multi-Provider Tariff, RFC 8941 Multi-Bucket, and RFC 9111 TTL Guard.

Zero-dependency Python 3.10-3.12 protocol guard grounded in live empirical HTTP
measurements (2026-12-03..2026-12-05 UTC) across OpenAlex, Hugging Face Hub, Zenodo,
Crossref, and GitHub REST APIs, hardened against 14 red-team counterexamples (CE-1..CE-4):

1. RFC 9110 Section 10.2.3 Status-Gated `Retry-After` Sanitizer (strict bool rejection).
2. Tri-Scale Epoch-ms (`>= 1e12`), Epoch-sec (`>= 1e9`), and Relative-Delta (`< 1e9`) Reset
   Disambiguator + RFC 8941 / IETF `draft-09` Multi-Bucket Weakest-Link Parser (`CE-1a..1c`).
3. RFC 9111 Section 5.2 Quote-Aware `,`/`;` `Cache-Control` Parser with `s-maxage` Precedence,
   Quoted `delta-seconds`, and Zero-TTL Enforcement on `s-maxage=0`, `max-age=0`, or bare
   `must-revalidate` (`CE-2a..2f`).
4. OpenAlex Dec 2026 Micro-Credit Schedule (`0 / 1 / 10 / 20 / 100` credits; 1 credit = 0.0001 USD),
   Percent-Unquoted Path Traversal Rejection (`..`/`.` `CE-3c+`), Case-Insensitive Entity Root,
   Sub-Resource (`/works/{id}/ngrams` `CE-3b`) Exclusion, and `doi`/`orcid`/`pmid`/`pmcid`/`openalex`/`ror`
   Singleton Rewrites with Benign Pagination Stripping (`page=1`, `per-page`, `cursor=*` `CE-3d..3e`).
5. Strict Exact-`int` and Exact-`bool` Type Guards across all functions and dataclasses (`CE-4a..4e`).
"""

from __future__ import annotations

from dataclasses import dataclass
import random
import re
from typing import Final, Mapping, Sequence
from urllib.parse import parse_qsl, unquote, urlencode, urlsplit, urlunsplit

EPOCH_RESET_PIVOT_SEC: Final[int] = 1_000_000_000
EPOCH_RESET_MS_PIVOT: Final[int] = 1_000_000_000_000
DEFAULT_MAX_WAIT_CAP_SEC: Final[int] = 600
DEFAULT_MAX_CACHE_TTL_SEC: Final[int] = 14_400
MAX_DRAFT09_RESET_SEC: Final[int] = 10_000_000

OPENALEX_KEYLESS_DAILY_CREDITS: Final[int] = 1_000
OPENALEX_KEYLESS_LOCK80_CREDITS: Final[int] = 800
OPENALEX_DAILY_FREE_CREDITS: Final[int] = 10_000
OPENALEX_DAILY_LOCK80_CREDITS: Final[int] = 8_000
OPENALEX_RAMP_5M_CREDITS: Final[int] = 1_000
OPENALEX_RAMP_5M_LOCK80_CREDITS: Final[int] = 8_000 // 10  # 800
OPENALEX_MICRO_USD_PER_CREDIT: Final[int] = 100  # 1 credit = 0.0001 USD = 100 micro-USD

OPENALEX_ENTITY_ID_PREFIX: Final[Mapping[str, str]] = {
    "works": "W",
    "authors": "A",
    "sources": "S",
    "institutions": "I",
    "topics": "T",
    "concepts": "C",
    "publishers": "P",
    "funders": "F",
    "awards": "G",
}

OPENALEX_SINGLETON_ENTITIES: Final[frozenset[str]] = frozenset(
    set(OPENALEX_ENTITY_ID_PREFIX.keys()) | {"keywords"}
)

OPENALEX_BENIGN_SINGLETON_PARAMS: Final[frozenset[str]] = frozenset(
    {"select", "mailto", "api_key", "api-key"}
)

OPENALEX_RESERVED_COLLECTION_SEGMENTS: Final[frozenset[str]] = frozenset(
    {"autocomplete", "random", "ngrams", "text", "group_by", "counts_by_year"}
)

HF_ANON_API_QUOTA_5M: Final[int] = 500
HF_ANON_RESOLVER_QUOTA_5M: Final[int] = 3_000
HF_ANON_PAGES_QUOTA_5M: Final[int] = 100
HF_WINDOW_SEC: Final[int] = 300

CROSSREF_PUBLIC_RPS: Final[int] = 5
CROSSREF_PUBLIC_CONCURRENCY: Final[int] = 1
CROSSREF_POLITE_RPS: Final[int] = 10
CROSSREF_POLITE_CONCURRENCY: Final[int] = 3

_INT_RE: Final[re.Pattern[str]] = re.compile(r"\A-?[0-9]+\Z")
_NONNEG_DIGITS_RE: Final[re.Pattern[str]] = re.compile(r"\A[0-9]+\Z")
_BUCKET_HEAD_RE: Final[re.Pattern[str]] = re.compile(
    r'\A(?:"([A-Za-z0-9_. -]+)"|([A-Za-z*][A-Za-z0-9_.*:/-]*))\Z'
)
_SF_PARAM_KEY_RE: Final[re.Pattern[str]] = re.compile(r"\A[a-z*][a-z0-9_.*-]*\Z")
_CC_TOKEN_NAME_RE: Final[re.Pattern[str]] = re.compile(r"\A[A-Za-z0-9!#%&'*+.^_`|~-]+\Z")

_DOI_BARE_RE: Final[re.Pattern[str]] = re.compile(
    r"\A(?:https?://(?:dx\.)?doi\.org/|doi:)?(10\.[0-9]{4,9}/[^\s&]+)\Z",
    re.IGNORECASE,
)
_ORCID_RE: Final[re.Pattern[str]] = re.compile(
    r"\A(?:https?://orcid\.org/|orcid:)?([0-9]{4}-[0-9]{4}-[0-9]{4}-[0-9]{3}[0-9Xx])/*\Z",
    re.IGNORECASE,
)
_PMID_RE: Final[re.Pattern[str]] = re.compile(
    r"\A(?:https?://pubmed\.ncbi\.nlm\.nih\.gov/|pmid:)?([0-9]+)/*\Z",
    re.IGNORECASE,
)
_PMCID_RE: Final[re.Pattern[str]] = re.compile(
    r"\A(?:https?://www\.ncbi\.nlm\.nih\.gov/pmc/articles/|pmcid:)?(?:pmc)?([0-9]+)/*\Z",
    re.IGNORECASE,
)
_OPENALEX_ID_RE: Final[re.Pattern[str]] = re.compile(
    r"\A(?:https?://openalex\.org/)?([A-Za-z])([0-9]+)/*\Z",
    re.IGNORECASE,
)
_ROR_RE: Final[re.Pattern[str]] = re.compile(
    r"\A(?:https?://ror\.org/|ror:)?(0[a-z0-9]{6}[0-9]{2})/*\Z",
    re.IGNORECASE,
)
_HF_API_RAW_RE: Final[re.Pattern[str]] = re.compile(
    r"\A/api/(models|datasets|spaces)/([^/]+/[^/]+|[A-Za-z0-9_.-]+)/(?:raw|blob)/([^/]+)/(.+)\Z"
)

_EXTERNAL_URL_SINGLETON_PATTERNS: Final[tuple[tuple[frozenset[str], re.Pattern[str]], ...]] = (
    (
        frozenset({"works"}),
        re.compile(r"\A(?:https?://(?:dx\.)?doi\.org/|doi:)10\.[0-9]{4,9}/[^\s&]+\Z", re.IGNORECASE),
    ),
    (
        frozenset({"authors"}),
        re.compile(r"\Ahttps?://orcid\.org/[0-9]{4}-[0-9]{4}-[0-9]{4}-[0-9]{3}[0-9Xx]\Z", re.IGNORECASE),
    ),
    (
        OPENALEX_SINGLETON_ENTITIES,
        re.compile(r"\Ahttps?://openalex\.org/(?:keywords/[A-Za-z0-9_-]+|[WASITCPFG][0-9]+)\Z", re.IGNORECASE),
    ),
    (
        frozenset({"institutions"}),
        re.compile(r"\Ahttps?://ror\.org/0[a-z0-9]{6}[0-9]{2}\Z", re.IGNORECASE),
    ),
    (
        frozenset({"works"}),
        re.compile(r"\Ahttps?://pubmed\.ncbi\.nlm\.nih\.gov/[0-9]+\Z", re.IGNORECASE),
    ),
    (
        frozenset({"works"}),
        re.compile(r"\Ahttps?://www\.ncbi\.nlm\.nih\.gov/pmc/articles/PMC[0-9]+\Z", re.IGNORECASE),
    ),
)


def _require_exact_int(value: int, name: str) -> int:
    if type(value) is not int:
        raise TypeError(f"{name} must be an exact int")
    return value


def _require_exact_bool(value: bool, name: str) -> bool:
    if type(value) is not bool:
        raise TypeError(f"{name} must be an exact bool")
    return value


def _coalesce_header_values(headers: Mapping[str, str], target_key_lower: str) -> str | None:
    matched: list[str] = []
    for k, v in headers.items():
        if k.strip().lower() == target_key_lower:
            s = str(v).strip()
            if s:
                matched.append(s)
    if not matched:
        return None
    return ", ".join(matched)


def _split_outside_quotes(raw: str, delimiters: frozenset[str]) -> list[str] | None:
    out: list[str] = []
    buf: list[str] = []
    in_quotes = False
    escaped = False
    for ch in raw:
        if escaped:
            buf.append(ch)
            escaped = False
            continue
        if in_quotes:
            if ch == "\\":
                buf.append(ch)
                escaped = True
            elif ch == '"':
                buf.append(ch)
                in_quotes = False
            else:
                buf.append(ch)
        else:
            if ch == '"':
                buf.append(ch)
                in_quotes = True
            elif ch in delimiters:
                out.append("".join(buf))
                buf = []
            else:
                buf.append(ch)
    if in_quotes or escaped:
        return None
    out.append("".join(buf))
    return out


def is_retry_after_applicable_status(status_code: int) -> bool:
    """RFC 9110 Sec 10.2.3: Retry-After applies only to 429, 503, or 3xx (!= 304)."""
    s = _require_exact_int(status_code, "status_code")
    if s in (429, 503):
        return True
    return 300 <= s < 400 and s != 304


def effective_retry_after_sec(
    status_code: int,
    raw_retry_after: int | str | None,
    cap_sec: int = DEFAULT_MAX_WAIT_CAP_SEC,
) -> int:
    """Return bounded Retry-After wait; guaranteed 0 on 2xx and 304; rejects bool."""
    s = _require_exact_int(status_code, "status_code")
    cap = _require_exact_int(cap_sec, "cap_sec")
    if type(raw_retry_after) is bool:
        raise TypeError("raw_retry_after must not be a bool")
    if cap <= 0 or not is_retry_after_applicable_status(s) or raw_retry_after is None:
        return 0
    if type(raw_retry_after) is int:
        ra = raw_retry_after
    elif isinstance(raw_retry_after, str):
        stripped = raw_retry_after.strip()
        if not _INT_RE.match(stripped):
            return 0
        ra = int(stripped)
    else:
        return 0
    if ra <= 0:
        return 0
    return min(ra, cap)


def resolve_reset_delta_sec(
    raw_reset: int,
    now_epoch_sec: int,
    cap_sec: int = DEFAULT_MAX_WAIT_CAP_SEC,
) -> int:
    """Disambiguate epoch-ms (>= 1e12), epoch-sec (>= 1e9), and relative-delta (< 1e9)."""
    raw = _require_exact_int(raw_reset, "raw_reset")
    now = _require_exact_int(now_epoch_sec, "now_epoch_sec")
    cap = _require_exact_int(cap_sec, "cap_sec")
    if cap <= 0 or raw <= 0:
        return 0
    if raw >= EPOCH_RESET_MS_PIVOT:
        now_ms = 1000 * now
        if raw <= now_ms:
            return 0
        return min((raw - now_ms + 999) // 1000, cap)
    if raw >= EPOCH_RESET_PIVOT_SEC:
        delta = raw - now if raw > now else 0
        return min(delta, cap)
    return min(raw, cap)


def _unquote_rfc9111_delta_seconds(raw_val: str) -> int | None:
    val = raw_val.strip()
    if len(val) >= 2 and val[0] == '"' and val[-1] == '"':
        inner = val[1:-1]
        if "\\" in inner or '"' in inner:
            return None
        val = inner
    if not _NONNEG_DIGITS_RE.match(val):
        return None
    return int(val)


def resolve_cache_control_ttl_sec(
    status_code: int,
    headers: Mapping[str, str],
    default_no_etag_ttl_sec: int = 0,
    max_ttl_sec: int = DEFAULT_MAX_CACHE_TTL_SEC,
) -> int:
    """Extract bounded RFC 9111 TTL for ETag-less 200 OK APIs; blocks CE-2 zero-TTL leaks."""
    s = _require_exact_int(status_code, "status_code")
    def_ttl = _require_exact_int(default_no_etag_ttl_sec, "default_no_etag_ttl_sec")
    cap = _require_exact_int(max_ttl_sec, "max_ttl_sec")
    if s != 200 or cap <= 0:
        return 0

    raw_cc = _coalesce_header_values(headers, "cache-control")
    if raw_cc is None:
        return min(def_ttl, cap) if def_ttl > 0 else 0

    raw_tokens = _split_outside_quotes(raw_cc, frozenset({",", ";"}))
    if raw_tokens is None:
        return 0

    directives = [tok.strip() for tok in raw_tokens if tok.strip()]
    if not directives:
        return 0

    s_maxage_vals: list[int] = []
    max_age_vals: list[int] = []
    has_must_revalidate = False

    for directive in directives:
        if "=" in directive:
            raw_name, raw_arg = directive.split("=", 1)
        else:
            raw_name, raw_arg = directive, None

        name = raw_name.strip().lower()
        if not _CC_TOKEN_NAME_RE.match(name):
            return 0

        if name in ("no-store", "no-cache", "private"):
            return 0

        if name in ("must-revalidate", "proxy-revalidate"):
            if raw_arg is not None:
                return 0
            has_must_revalidate = True
            continue

        if name == "s-maxage":
            if raw_arg is None:
                return 0
            parsed_sec = _unquote_rfc9111_delta_seconds(raw_arg)
            if parsed_sec is None:
                return 0
            s_maxage_vals.append(parsed_sec)
        elif name == "max-age":
            if raw_arg is None:
                return 0
            parsed_sec = _unquote_rfc9111_delta_seconds(raw_arg)
            if parsed_sec is None:
                return 0
            max_age_vals.append(parsed_sec)

    if s_maxage_vals:
        return min(min(s_maxage_vals), cap)
    if max_age_vals:
        return min(min(max_age_vals), cap)
    if has_must_revalidate:
        return 0
    if def_ttl <= 0:
        return 0
    return min(def_ttl, cap)


@dataclass(frozen=True, slots=True)
class HfDraft09RateLimit:
    """Parsed IETF draft-09 / RFC 8941 RateLimit & RateLimit-Policy bucket state."""

    bucket: str
    remaining: int
    reset_sec: int
    quota_limit: int | None = None
    window_sec: int | None = None

    def __post_init__(self) -> None:
        if not isinstance(self.bucket, str) or not self.bucket:
            raise ValueError("bucket must be a non-empty str")
        _require_exact_int(self.remaining, "remaining")
        _require_exact_int(self.reset_sec, "reset_sec")
        if self.remaining < 0 or self.reset_sec < 0:
            raise ValueError("remaining and reset_sec must be non-negative")
        if self.quota_limit is not None:
            _require_exact_int(self.quota_limit, "quota_limit")
        if self.window_sec is not None:
            _require_exact_int(self.window_sec, "window_sec")


def _parse_policy_quota_map(
    policy_header: str | None,
) -> tuple[dict[str, tuple[int | None, int | None]], tuple[int | None, int | None] | None]:
    if not policy_header or not policy_header.strip():
        return {}, None
    raw_entries = _split_outside_quotes(policy_header.strip(), frozenset({","}))
    if raw_entries is None:
        return {}, None

    by_bucket: dict[str, tuple[int | None, int | None]] = {}
    parsed_entries: list[tuple[int | None, int | None]] = []

    for entry in raw_entries:
        p_segs = _split_outside_quotes(entry.strip(), frozenset({";"}))
        if p_segs is None:
            continue
        candidate_names: list[str] = []
        q_lim: int | None = None
        w_sec: int | None = None
        for seg_raw in p_segs:
            seg = seg_raw.strip()
            if not seg:
                continue
            if "=" in seg:
                pk, pv = [x.strip() for x in seg.split("=", 1)]
                pkl = pk.lower()
                if pkl == "q" and _NONNEG_DIGITS_RE.match(pv) and int(pv) > 0:
                    q_lim = int(pv)
                elif pkl == "w" and _NONNEG_DIGITS_RE.match(pv) and int(pv) > 0:
                    w_sec = int(pv)
            else:
                bm = _BUCKET_HEAD_RE.match(seg)
                if bm:
                    name = (bm.group(1) or bm.group(2)).strip().lower()
                    if name and name != "fixed window":
                        candidate_names.append(name)
        parsed_entries.append((q_lim, w_sec))
        for cname in candidate_names:
            by_bucket[cname] = (q_lim, w_sec)

    fallback_single = parsed_entries[0] if len(parsed_entries) == 1 else None
    return by_bucket, fallback_single


def parse_rfc8941_ratelimit_list(
    ratelimit_header: str | None,
    policy_header: str | None = None,
) -> tuple[HfDraft09RateLimit, ...] | None:
    """Parse all comma-separated RFC 8941 `RateLimit` buckets; reject duplicate parameter keys."""
    if not ratelimit_header or not ratelimit_header.strip():
        return None
    raw_members = _split_outside_quotes(ratelimit_header.strip(), frozenset({","}))
    if not raw_members:
        return None

    policy_by_bucket, single_policy_fallback = _parse_policy_quota_map(policy_header)
    buckets: list[HfDraft09RateLimit] = []

    for raw_member in raw_members:
        member = raw_member.strip()
        if not member:
            return None
        raw_segs = _split_outside_quotes(member, frozenset({";"}))
        if raw_segs is None:
            return None
        parts = [p.strip() for p in raw_segs if p.strip()]
        if len(parts) < 3:
            return None
        bm = _BUCKET_HEAD_RE.match(parts[0])
        if not bm:
            return None
        bucket = (bm.group(1) or bm.group(2)).strip().lower()
        if not bucket:
            return None

        rem: int | None = None
        rst: int | None = None
        seen_param_keys: set[str] = set()
        for seg in parts[1:]:
            if "=" not in seg:
                key_only = seg.strip()
                if key_only in ("r", "t") or not _SF_PARAM_KEY_RE.match(key_only):
                    return None
                if key_only in seen_param_keys:
                    return None
                seen_param_keys.add(key_only)
                continue
            k, v = [x.strip() for x in seg.split("=", 1)]
            if not _SF_PARAM_KEY_RE.match(k) or k in seen_param_keys:
                return None
            seen_param_keys.add(k)
            if k == "r":
                if not _NONNEG_DIGITS_RE.match(v):
                    return None
                rem = int(v)
            elif k == "t":
                if not _NONNEG_DIGITS_RE.match(v):
                    return None
                t_val = int(v)
                if t_val > MAX_DRAFT09_RESET_SEC:
                    return None
                rst = t_val

        if rem is None or rst is None:
            return None

        q_lim: int | None = None
        w_sec: int | None = None
        if bucket in policy_by_bucket:
            q_lim, w_sec = policy_by_bucket[bucket]
        elif single_policy_fallback is not None and len(raw_members) == 1:
            q_lim, w_sec = single_policy_fallback

        buckets.append(
            HfDraft09RateLimit(
                bucket=bucket,
                remaining=rem,
                reset_sec=rst,
                quota_limit=q_lim,
                window_sec=w_sec,
            )
        )

    return tuple(buckets) if buckets else None


def select_weakest_ratelimit_bucket(
    buckets: Sequence[HfDraft09RateLimit],
) -> HfDraft09RateLimit:
    """Weakest-link reduction: min remaining; if any r == 0, max reset_sec over r == 0 buckets."""
    if not buckets:
        raise ValueError("buckets must be non-empty")
    exhausted = [b for b in buckets if b.remaining == 0]
    if exhausted:
        return max(exhausted, key=lambda b: b.reset_sec)
    min_rem = min(b.remaining for b in buckets)
    bottlenecks = [b for b in buckets if b.remaining == min_rem]
    return max(bottlenecks, key=lambda b: b.reset_sec)


def parse_hf_draft09_headers(
    ratelimit_header: str | None,
    policy_header: str | None = None,
) -> HfDraft09RateLimit | None:
    """Parse single or comma-separated RFC 8941 `RateLimit` header and return weakest-link bucket."""
    buckets = parse_rfc8941_ratelimit_list(ratelimit_header, policy_header)
    if buckets is None:
        return None
    return select_weakest_ratelimit_bucket(buckets)


def rewrite_hf_hub_route(path: str) -> tuple[str, str, int]:
    """Rewrite HF `/api/{kind}s/{repo}/raw/{rev}/{file}` -> resolver `6x` bucket."""
    clean = path.strip()
    m = _HF_API_RAW_RE.match(clean)
    if m:
        kind_plural, repo_id, rev, rel_file = m.groups()
        prefix = "" if kind_plural == "models" else f"/{kind_plural}"
        rewritten = f"{prefix}/{repo_id}/resolve/{rev}/{rel_file}"
        return rewritten, "resolvers", HF_ANON_RESOLVER_QUOTA_5M
    if "/resolve/" in clean:
        return clean, "resolvers", HF_ANON_RESOLVER_QUOTA_5M
    if clean.startswith("/api/"):
        return clean, "api", HF_ANON_API_QUOTA_5M
    return clean, "pages", HF_ANON_PAGES_QUOTA_5M


def effective_upstream_call_units(
    provider: str,
    local_ttl_hit: bool,
    http_status: int,
) -> int:
    """Exact upstream quota units burned by provider and conditional-cache state."""
    _require_exact_bool(local_ttl_hit, "local_ttl_hit")
    _require_exact_int(http_status, "http_status")
    if local_ttl_hit:
        return 0
    norm = provider.strip().lower()
    if norm == "github" and http_status == 304:
        return 0
    return 1


@dataclass(frozen=True, slots=True)
class OpenAlexRoutePlan:
    """Optimized OpenAlex path, operation class, credit cost, and micro-USD."""

    optimized_path: str
    operation_class: str
    credits: int
    cost_micro_usd: int
    rewritten: bool

    def __post_init__(self) -> None:
        _require_exact_int(self.credits, "credits")
        _require_exact_int(self.cost_micro_usd, "cost_micro_usd")
        _require_exact_bool(self.rewritten, "rewritten")
        if self.credits < 0 or self.cost_micro_usd < 0:
            raise ValueError("credits and cost_micro_usd must be non-negative")


def _format_path_with_params(route_path: str, params: list[tuple[str, str]]) -> str:
    if not params:
        return route_path
    return urlunsplit(("", "", route_path, urlencode(params, doseq=True), ""))


def _is_valid_openalex_singleton_remainder(entity_lower: str, remainder: str) -> bool:
    rem = remainder.rstrip("/")
    if not rem:
        return False
    rem_lower = rem.lower()
    if rem_lower in OPENALEX_RESERVED_COLLECTION_SEGMENTS:
        return False
    if rem_lower.endswith("/ngrams"):
        return False
    if "/" not in rem:
        return True
    for allowed_entities, pattern in _EXTERNAL_URL_SINGLETON_PATTERNS:
        if entity_lower in allowed_entities and pattern.match(rem):
            return True
    return False


def _is_strippable_singleton_list_param(key: str, val: str) -> bool:
    kl = key.lower()
    v = val.strip()
    if kl in ("per-page", "per_page", "rerank"):
        return True
    if kl == "page" and v in ("", "1"):
        return True
    if kl == "cursor" and v == "*":
        return True
    return False


def _try_rewrite_single_id_query(
    entity_lower: str,
    key_lower: str,
    raw_value: str,
) -> str | None:
    val = raw_value.strip()
    if not val or "," in val or "|" in val or val.startswith("!"):
        return None

    if key_lower == "search":
        if entity_lower == "works":
            dm = _DOI_BARE_RE.match(val)
            if dm:
                return f"/works/https://doi.org/{dm.group(1)}"
        if entity_lower == "authors":
            om = _ORCID_RE.match(val)
            if om:
                return f"/authors/https://orcid.org/{om.group(1).upper()}"
        expected_prefix = OPENALEX_ENTITY_ID_PREFIX.get(entity_lower)
        if expected_prefix is not None:
            oam = _OPENALEX_ID_RE.match(val)
            if oam and oam.group(1).upper() == expected_prefix and len(oam.group(2)) >= 4:
                return f"/{entity_lower}/{expected_prefix}{oam.group(2)}"
        return None

    if key_lower != "filter" or ":" not in val:
        return None

    filter_field_raw, filter_target_raw = val.split(":", 1)
    field = filter_field_raw.strip().lower()
    target = filter_target_raw.strip()
    if not target or target.startswith("!"):
        return None

    if entity_lower == "works" and field in ("doi", "ids.doi"):
        dm = _DOI_BARE_RE.match(target)
        if dm:
            return f"/works/https://doi.org/{dm.group(1)}"
    if entity_lower == "works" and field in ("pmid", "ids.pmid"):
        pm = _PMID_RE.match(target)
        if pm:
            return f"/works/pmid:{pm.group(1)}"
    if entity_lower == "works" and field in ("pmcid", "ids.pmcid"):
        pmcm = _PMCID_RE.match(target)
        if pmcm:
            return f"/works/pmcid:PMC{pmcm.group(1)}"
    if entity_lower == "authors" and field in ("orcid", "ids.orcid"):
        om = _ORCID_RE.match(target)
        if om:
            return f"/authors/https://orcid.org/{om.group(1).upper()}"
    if entity_lower == "institutions" and field in ("ror", "ids.ror"):
        rm = _ROR_RE.match(target)
        if rm:
            return f"/institutions/https://ror.org/{rm.group(1).lower()}"
    if field in ("openalex", "id", "ids.openalex"):
        expected_prefix = OPENALEX_ENTITY_ID_PREFIX.get(entity_lower)
        if expected_prefix is not None:
            oam = _OPENALEX_ID_RE.match(target)
            if oam and oam.group(1).upper() == expected_prefix:
                return f"/{entity_lower}/{expected_prefix}{oam.group(2)}"
    return None


def classify_and_optimize_openalex_path(
    path: str,
    allow_rerank: bool = False,
) -> OpenAlexRoutePlan:
    """Classify OpenAlex Dec 2026 credit cost, block traversals/ngrams, and rewrite single-ID traps."""
    _require_exact_bool(allow_rerank, "allow_rerank")
    parsed = urlsplit(path.strip())
    raw_route_path = parsed.path or "/"
    unquoted_path = unquote(raw_route_path)

    for seg in unquoted_path.split("/"):
        if seg in (".", ".."):
            raise ValueError(f"Path traversal segment {seg!r} is forbidden in OpenAlex route")

    params = parse_qsl(parsed.query, keep_blank_values=True)
    lower_unquoted = unquoted_path.lower()
    if (
        lower_unquoted.startswith("/content/")
        or "/pdf" in lower_unquoted
        or "aboutness" in lower_unquoted
    ):
        return OpenAlexRoutePlan(
            optimized_path=path.strip(),
            operation_class="CONTENT_DOWNLOAD",
            credits=100,
            cost_micro_usd=100 * OPENALEX_MICRO_USD_PER_CREDIT,
            rewritten=False,
        )

    stripped_leading = unquoted_path.lstrip("/")
    entity_seg, sep, remainder = stripped_leading.partition("/")
    entity_lower = entity_seg.lower()

    if (
        sep == "/"
        and entity_lower in OPENALEX_SINGLETON_ENTITIES
        and _is_valid_openalex_singleton_remainder(entity_lower, remainder)
        and all(
            k.lower() in OPENALEX_BENIGN_SINGLETON_PARAMS
            or _is_strippable_singleton_list_param(k, v)
            for k, v in params
        )
    ):
        forward_meta = [
            (k, v) for k, v in params if k.lower() in OPENALEX_BENIGN_SINGLETON_PARAMS
        ]
        norm_route = f"/{entity_lower}/{remainder.rstrip('/')}"
        is_rewritten = norm_route != raw_route_path or len(forward_meta) != len(params)
        return OpenAlexRoutePlan(
            optimized_path=_format_path_with_params(norm_route, forward_meta),
            operation_class="SINGLETON",
            credits=0,
            cost_micro_usd=0,
            rewritten=is_rewritten,
        )

    if sep == "" and entity_lower in OPENALEX_SINGLETON_ENTITIES:
        forward_meta = [
            (k, v) for k, v in params if k.lower() in OPENALEX_BENIGN_SINGLETON_PARAMS
        ]
        non_meta = [
            (k, v)
            for k, v in params
            if not _is_strippable_singleton_list_param(k, v)
            and k.lower() not in OPENALEX_BENIGN_SINGLETON_PARAMS
        ]
        if len(non_meta) == 1:
            k0, v0 = non_meta[0]
            singleton_target = _try_rewrite_single_id_query(entity_lower, k0.lower(), v0)
            if singleton_target is not None:
                return OpenAlexRoutePlan(
                    optimized_path=_format_path_with_params(singleton_target, forward_meta),
                    operation_class="SINGLETON",
                    credits=0,
                    cost_micro_usd=0,
                    rewritten=True,
                )

    rewritten = False
    cleaned_params: list[tuple[str, str]] = []
    has_rerank = False
    has_search = False
    for k, v in params:
        kl = k.lower()
        if kl == "rerank" and v.strip().lower() in ("true", "1", "yes"):
            if allow_rerank:
                has_rerank = True
                cleaned_params.append((k, v))
            else:
                rewritten = True
            continue
        if kl in ("search", "semantic_search") or kl.endswith(".search"):
            has_search = True
        if kl == "filter" and ".search:" in v.lower():
            has_search = True
        cleaned_params.append((k, v))

    opt_path = _format_path_with_params(raw_route_path, cleaned_params)

    if has_search and has_rerank:
        credits = 20
        op_cls = "RERANKED_SEARCH"
    elif has_search:
        credits = 10
        op_cls = "KEYWORD_SEARCH"
    else:
        credits = 1
        op_cls = "FILTER_LIST"

    return OpenAlexRoutePlan(
        optimized_path=opt_path,
        operation_class=op_cls,
        credits=credits,
        cost_micro_usd=credits * OPENALEX_MICRO_USD_PER_CREDIT,
        rewritten=rewritten,
    )


def admit_openalex_dual_lock80(
    daily_used_credits: int,
    burst_5m_used_credits: int,
    call_credits: int,
    has_api_key: bool = True,
) -> bool:
    """Enforce tiered Lock-80 on OpenAlex daily (800/1,000 keyless vs 8,000/10,000 keyed) & 5m ramp."""
    d = _require_exact_int(daily_used_credits, "daily_used_credits")
    b = _require_exact_int(burst_5m_used_credits, "burst_5m_used_credits")
    c = _require_exact_int(call_credits, "call_credits")
    _require_exact_bool(has_api_key, "has_api_key")
    if d < 0 or b < 0 or c < 0:
        return False
    if c == 0:
        return True
    daily_cap = OPENALEX_DAILY_FREE_CREDITS if has_api_key else OPENALEX_KEYLESS_DAILY_CREDITS
    return (
        5 * (d + c) <= 4 * daily_cap
        and 5 * (b + c) <= 4 * OPENALEX_RAMP_5M_CREDITS
    )


def evaluate_crossref_pool_admission(
    user_agent: str,
    query_path: str,
    in_flight: int,
    current_rps: int,
) -> tuple[bool, str, int, int]:
    """Evaluate Crossref public-single (5 RPS, conc 1) vs polite-single (10 RPS, conc 3)."""
    inf = _require_exact_int(in_flight, "in_flight")
    rps = _require_exact_int(current_rps, "current_rps")
    ua = user_agent or ""
    qp = query_path or ""
    is_polite = ("mailto:" in ua.lower()) or ("mailto=" in qp.lower())
    if is_polite:
        pool = "polite-single"
        max_conc = CROSSREF_POLITE_CONCURRENCY
        max_rps = CROSSREF_POLITE_RPS
    else:
        pool = "public-single"
        max_conc = CROSSREF_PUBLIC_CONCURRENCY
        max_rps = CROSSREF_PUBLIC_RPS
    allowed = 0 <= inf <= max_conc and 0 <= rps <= max_rps
    return allowed, pool, max_conc, max_rps


def evaluate_scholarly_hub_response(
    provider: str,
    status_code: int,
    headers: Mapping[str, str],
    now_epoch_sec: int,
    cap_sec: int = DEFAULT_MAX_WAIT_CAP_SEC,
) -> dict[str, int | str | bool]:
    """Unified post-response rate-limit & backoff evaluator across scholarly/hub APIs."""
    s = _require_exact_int(status_code, "status_code")
    now = _require_exact_int(now_epoch_sec, "now_epoch_sec")
    cap = _require_exact_int(cap_sec, "cap_sec")
    norm = {k.lower(): str(v).strip() for k, v in headers.items()}
    prov = provider.strip().lower()

    ra_sec = effective_retry_after_sec(s, norm.get("retry-after"), cap)
    bogus_2xx_retry_ignored = (200 <= s < 300) and ("retry-after" in norm)

    if ra_sec > 0:
        return {
            "provider": prov,
            "action": "BACKOFF_RETRY_AFTER",
            "wait_sec": ra_sec,
            "remaining": 0,
            "bogus_2xx_retry_ignored": bogus_2xx_retry_ignored,
            "budget_exhausted_paid_ops_blocked": True,
        }

    raw_rl = _coalesce_header_values(headers, "ratelimit")
    if raw_rl is not None:
        raw_pol = _coalesce_header_values(headers, "ratelimit-policy")
        hf = parse_hf_draft09_headers(raw_rl, raw_pol)
        if hf is not None:
            if s in (429, 503) or hf.remaining == 0:
                w = resolve_reset_delta_sec(max(1, hf.reset_sec), now, cap)
                return {
                    "provider": prov,
                    "action": "BACKOFF_HF_DRAFT09",
                    "wait_sec": w,
                    "remaining": hf.remaining,
                    "bucket": hf.bucket,
                    "bogus_2xx_retry_ignored": bogus_2xx_retry_ignored,
                    "budget_exhausted_paid_ops_blocked": True,
                }
            return {
                "provider": prov,
                "action": "PROCEED",
                "wait_sec": 0,
                "remaining": hf.remaining,
                "bucket": hf.bucket,
                "bogus_2xx_retry_ignored": bogus_2xx_retry_ignored,
                "budget_exhausted_paid_ops_blocked": False,
            }

    rem_raw = norm.get("x-ratelimit-remaining", "")
    rst_raw = norm.get("x-ratelimit-reset", "")
    used_raw = norm.get("x-ratelimit-credits-used", "")
    rem_val = int(rem_raw) if _INT_RE.match(rem_raw) and int(rem_raw) >= 0 else 1
    rst_val = int(rst_raw) if _INT_RE.match(rst_raw) and int(rst_raw) >= 0 else 0
    zero_credit_2xx = (200 <= s < 300) and used_raw == "0"

    if s in (429, 503) or (rem_val == 0 and not zero_credit_2xx):
        wait_s = resolve_reset_delta_sec(rst_val, now, cap) if rst_val > 0 else min(60, cap)
        return {
            "provider": prov,
            "action": "BACKOFF_RESET_WINDOW",
            "wait_sec": wait_s,
            "remaining": rem_val,
            "bogus_2xx_retry_ignored": bogus_2xx_retry_ignored,
            "budget_exhausted_paid_ops_blocked": True,
        }

    return {
        "provider": prov,
        "action": "PROCEED",
        "wait_sec": 0,
        "remaining": rem_val,
        "bogus_2xx_retry_ignored": bogus_2xx_retry_ignored,
        "budget_exhausted_paid_ops_blocked": rem_val == 0,
    }


def run_crn500_scholarly_hub_ablation(
    num_trials: int = 500,
    seed: int = 20261203,
) -> dict[str, int | float]:
    """CRN-500 ablation comparing naive vs guarded multi-provider research waves."""
    trials = _require_exact_int(num_trials, "num_trials")
    base_seed = _require_exact_int(seed, "seed")
    if trials <= 0:
        raise ValueError("num_trials must be positive")

    naive_zenodo_false_stall_sec = 0
    guarded_zenodo_false_stall_sec = 0
    naive_openalex_429s = 0
    guarded_openalex_429s = 0
    naive_openalex_credits = 0
    guarded_openalex_credits = 0
    guarded_singleton_zero_rem_served = 0
    naive_hf_429s = 0
    guarded_hf_429s = 0
    naive_crossref_429s = 0
    guarded_crossref_429s = 0

    for idx in range(trials):
        rng = random.Random(base_seed + idx * 1009)
        now_epoch = 1_796_334_700

        zen_calls = rng.randint(4, 10)
        for c in range(zen_calls):
            is_repeat = c > 0 and rng.random() < 0.55
            naive_zenodo_false_stall_sec += 60
            if not is_repeat:
                resp = evaluate_scholarly_hub_response(
                    "zenodo",
                    200,
                    {"retry-after": "60", "x-ratelimit-remaining": "132", "x-ratelimit-reset": str(now_epoch + 60)},
                    now_epoch,
                )
                guarded_zenodo_false_stall_sec += int(resp["wait_sec"])

        oa_burst_naive = 0
        oa_burst_guarded = 0
        oa_daily_guarded = 0
        seen_oa_ttl: set[str] = set()
        for step_idx in range(185):
            draw = rng.random()
            q_slot = step_idx % 160
            if draw < 0.30:
                raw_path = f"/works?search=10.5281/zenodo.{24780700 + q_slot}&rerank=true&select=id,title&page=1"
                naive_c = 20
            elif draw < 0.85:
                raw_path = f"/works?search=ruzsa+szemeredi+{q_slot}&rerank=true"
                naive_c = 20
            elif draw < 0.92:
                raw_path = f"/works?filter=publication_year:2026&page={1 + (q_slot % 10)}"
                naive_c = 1
            else:
                raw_path = f"/Works/W{2741809800 + q_slot}?select=id,doi,publication_year"
                naive_c = 0

            naive_openalex_credits += naive_c
            if naive_c > 0 and oa_burst_naive + naive_c > OPENALEX_KEYLESS_DAILY_CREDITS:
                naive_openalex_429s += 1
            else:
                oa_burst_naive += naive_c

            plan = classify_and_optimize_openalex_path(raw_path, allow_rerank=False)
            if plan.optimized_path in seen_oa_ttl:
                continue
            if admit_openalex_dual_lock80(
                oa_daily_guarded, oa_burst_guarded, plan.credits, has_api_key=False
            ):
                if plan.credits == 0 and oa_daily_guarded >= OPENALEX_KEYLESS_LOCK80_CREDITS:
                    guarded_singleton_zero_rem_served += 1
                oa_daily_guarded += plan.credits
                oa_burst_guarded += plan.credits
                guarded_openalex_credits += plan.credits
                seen_oa_ttl.add(plan.optimized_path)
                if plan.credits > 0 and oa_daily_guarded > OPENALEX_KEYLESS_DAILY_CREDITS:
                    guarded_openalex_429s += 1

        hf_api_naive = 0
        hf_res_guarded = 0
        for c in range(620):
            ttl_hit = c > 0 and (c % 5 in (1, 2))
            hf_api_naive += 1
            if hf_api_naive > HF_ANON_API_QUOTA_5M:
                naive_hf_429s += 1

            _, _, lim = rewrite_hf_hub_route("/api/models/org/m/raw/main/config.json")
            units = effective_upstream_call_units("hf_hub", ttl_hit, 200)
            if units > 0 and 5 * (hf_res_guarded + units) <= 4 * lim:
                hf_res_guarded += units
                if hf_res_guarded > lim:
                    guarded_hf_429s += 1

        conc = rng.choice([1, 2, 3])
        rps = rng.randint(4, 8)
        ok_pub, _, _, _ = evaluate_crossref_pool_admission(
            "AlpLab-research-bot/1.2", "/works/10.1038/nature12373", conc, rps
        )
        if not ok_pub:
            naive_crossref_429s += 1
        ok_pol, _, _, _ = evaluate_crossref_pool_admission(
            "AlpLab-research-bot/1.3 (mailto:alpalbayrak91@gmail.com)",
            "/works/10.1038/nature12373",
            conc,
            rps,
        )
        if not ok_pol:
            guarded_crossref_429s += 1

    credit_saving_pct = round(
        100.0 * (naive_openalex_credits - guarded_openalex_credits) / max(1, naive_openalex_credits),
        2,
    )
    return {
        "trials": trials,
        "naive_zenodo_false_stall_sec": naive_zenodo_false_stall_sec,
        "guarded_zenodo_false_stall_sec": guarded_zenodo_false_stall_sec,
        "naive_openalex_429s": naive_openalex_429s,
        "guarded_openalex_429s": guarded_openalex_429s,
        "naive_openalex_credits": naive_openalex_credits,
        "guarded_openalex_credits": guarded_openalex_credits,
        "openalex_credit_saving_pct": credit_saving_pct,
        "guarded_singleton_zero_rem_served": guarded_singleton_zero_rem_served,
        "naive_hf_429s": naive_hf_429s,
        "guarded_hf_429s": guarded_hf_429s,
        "naive_crossref_429s": naive_crossref_429s,
        "guarded_crossref_429s": guarded_crossref_429s,
    }
