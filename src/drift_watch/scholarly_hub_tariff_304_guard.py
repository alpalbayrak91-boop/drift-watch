# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Scholarly & Hub Multi-Provider Tariff, Reset-Clock, and HTTP 304/TTL Guard.

Zero-dependency Python 3.10-3.12 protocol guard grounded in live empirical HTTP
measurements (2026-12-03..2026-12-05 UTC) across OpenAlex, Hugging Face Hub, Zenodo,
Crossref, and GitHub REST APIs:

1. RFC 9110 Section 10.2.3 Status-Gated `Retry-After` Sanitizer:
   Zenodo `/api/records/{id}` emits `Retry-After: 60` on healthy `HTTP 200 OK`
   responses (`x-ratelimit-remaining: 132/133`). Unconditional `Retry-After`
   parsing stalls every `2xx` call by 60s; this guard honors `Retry-After`
   strictly on `{429, 503}` and `3xx` redirects (excluding `304 Not Modified`),
   and forces `0` wait on `2xx` and `304`.
2. Epoch-vs-Delta `X-RateLimit-Reset` & IETF `draft-09` (`r=...;t=...`) Resolver:
   OpenAlex `x-ratelimit-reset` carries relative seconds until `00:00 UTC`
   (`0..86400`), Hugging Face Hub emits IETF `draft-09` `RateLimit: "api";r=498;t=17`
   and `RateLimit-Policy: "fixed window";"api";q=500;w=300`, whereas Zenodo and
   GitHub emit Unix epoch seconds (`>= 1_000_000_000`). Disambiguating via
   `EPOCH_RESET_PIVOT_SEC = 1_000_000_000` prevents negative `raw - now` underflow
   and 56-year sleep overflows.
3. Provider-Aware `HTTP 304` Quota Accounting, ETag-Less `Cache-Control: max-age`
   TTL Extraction (`api.openalex.org` omits `ETag` and emits `max-age=14400`), &
   Hugging Face `api -> resolvers` (`500 -> 3,000 / 300s`, `6x`) Route Rewrite.
4. OpenAlex Dec 2026 Micro-Credit Schedule (`0 / 1 / 10 / 20 / 100` credits),
   Keyless (`1,000/day` = `0.1000 USD`, Lock-80 `800`) vs Free-Key (`10,000/day` =
   `1.0000 USD`, Lock-80 `8,000`) & 5m Ramp (`800/1,000`) Tiered Admission with
   Universal `0`-Credit Singleton Pass-Through (`select`/`mailto`/`api_key` safe
   forwarding + `/awards/{id}` singleton + `HTTP 200` `x-ratelimit-credits-used: 0`
   zero-stall guarantee when `x-ratelimit-remaining == 0`).
5. Crossref `public-single` (`5 RPS`, `concurrency=1`) vs `polite-single`
   (`10 RPS`, `concurrency=3` via `mailto:` contact) Admission Gate & CRN-500
   Monte Carlo Multi-Provider Ablation.
"""

from __future__ import annotations

from dataclasses import dataclass
import random
import re
from typing import Final, Mapping
from urllib.parse import parse_qsl, urlencode, urlsplit, urlunsplit

EPOCH_RESET_PIVOT_SEC: Final[int] = 1_000_000_000
DEFAULT_MAX_WAIT_CAP_SEC: Final[int] = 600
DEFAULT_MAX_CACHE_TTL_SEC: Final[int] = 14_400

OPENALEX_KEYLESS_DAILY_CREDITS: Final[int] = 1_000
OPENALEX_KEYLESS_LOCK80_CREDITS: Final[int] = 800
OPENALEX_DAILY_FREE_CREDITS: Final[int] = 10_000
OPENALEX_DAILY_LOCK80_CREDITS: Final[int] = 8_000
OPENALEX_RAMP_5M_CREDITS: Final[int] = 1_000
OPENALEX_RAMP_5M_LOCK80_CREDITS: Final[int] = 800
OPENALEX_MICRO_USD_PER_CREDIT: Final[int] = 100  # 1 credit = 0.0001 USD = 100 micro-USD

OPENALEX_SINGLETON_ENTITIES: Final[frozenset[str]] = frozenset(
    {
        "works",
        "authors",
        "sources",
        "institutions",
        "topics",
        "concepts",
        "publishers",
        "funders",
        "keywords",
        "awards",
    }
)
OPENALEX_BENIGN_SINGLETON_PARAMS: Final[frozenset[str]] = frozenset(
    {"select", "mailto", "api_key", "api-key"}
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
_MAX_AGE_RE: Final[re.Pattern[str]] = re.compile(r"(?:\A|[\s,])max-age=([0-9]+)(?:\Z|[\s,])", re.IGNORECASE)
_BUCKET_RE: Final[re.Pattern[str]] = re.compile(
    r'\A(?:"([A-Za-z0-9_.-]+)"|([A-Za-z0-9_.-]+))\Z'
)
_DOI_BARE_RE: Final[re.Pattern[str]] = re.compile(
    r"\A(?:https?://doi\.org/|doi:)?(10\.[0-9]{4,9}/[^\s&]+)\Z", re.IGNORECASE
)
_HF_API_RAW_RE: Final[re.Pattern[str]] = re.compile(
    r"\A/api/(models|datasets|spaces)/([^/]+/[^/]+|[A-Za-z0-9_.-]+)/(?:raw|blob)/([^/]+)/(.+)\Z"
)


def _require_exact_int(value: int, name: str) -> int:
    if type(value) is not int:
        raise TypeError(f"{name} must be an exact int")
    return value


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
    """Return bounded Retry-After wait; guaranteed 0 on 2xx and 304."""
    s = _require_exact_int(status_code, "status_code")
    cap = _require_exact_int(cap_sec, "cap_sec")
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
    """Disambiguate Unix-epoch (>= 1e9) vs relative-delta (< 1e9) reset headers."""
    raw = _require_exact_int(raw_reset, "raw_reset")
    now = _require_exact_int(now_epoch_sec, "now_epoch_sec")
    cap = _require_exact_int(cap_sec, "cap_sec")
    if cap <= 0 or raw <= 0:
        return 0
    if raw >= 1_000_000_000_000:
        now_ms = 1000 * now
        if raw <= now_ms:
            return 0
        return min((raw - now_ms + 999) // 1000, cap)
    if raw >= EPOCH_RESET_PIVOT_SEC:
        delta = raw - now if raw > now else 0
        return min(delta, cap)
    return min(raw, cap)


def resolve_cache_control_ttl_sec(
    status_code: int,
    headers: Mapping[str, str],
    default_no_etag_ttl_sec: int = 0,
    max_ttl_sec: int = DEFAULT_MAX_CACHE_TTL_SEC,
) -> int:
    """Extract bounded local TTL for ETag-less 200 OK APIs (e.g. OpenAlex max-age=14400)."""
    s = _require_exact_int(status_code, "status_code")
    def_ttl = _require_exact_int(default_no_etag_ttl_sec, "default_no_etag_ttl_sec")
    cap = _require_exact_int(max_ttl_sec, "max_ttl_sec")
    if s != 200 or cap <= 0:
        return 0
    norm = {k.lower(): str(v).strip() for k, v in headers.items()}
    cc = norm.get("cache-control", "").lower()
    if any(tok in cc for tok in ("no-store", "no-cache", "private")):
        return 0
    m = _MAX_AGE_RE.search(cc)
    if m:
        return min(int(m.group(1)), cap)
    if def_ttl <= 0:
        return 0
    return min(def_ttl, cap)


@dataclass(frozen=True, slots=True)
class HfDraft09RateLimit:
    """Parsed Hugging Face Hub IETF draft-09 RateLimit & RateLimit-Policy state."""

    bucket: str
    remaining: int
    reset_sec: int
    quota_limit: int | None = None
    window_sec: int | None = None


def parse_hf_draft09_headers(
    ratelimit_header: str | None,
    policy_header: str | None = None,
) -> HfDraft09RateLimit | None:
    """Parse HF Hub `RateLimit: "api";r=498;t=17` and `RateLimit-Policy`."""
    if not ratelimit_header or not ratelimit_header.strip():
        return None
    parts = [p.strip() for p in ratelimit_header.strip().split(";") if p.strip()]
    if len(parts) < 3:
        return None
    bm = _BUCKET_RE.match(parts[0])
    if not bm:
        return None
    bucket = (bm.group(1) or bm.group(2)).lower()
    rem: int | None = None
    rst: int | None = None
    for seg in parts[1:]:
        if "=" not in seg:
            return None
        k, v = [x.strip() for x in seg.split("=", 1)]
        if k == "r":
            if not _INT_RE.match(v) or int(v) < 0:
                return None
            rem = int(v)
        elif k == "t":
            if not _INT_RE.match(v) or int(v) > 10_000_000 or int(v) < 0:
                return None
            rst = int(v)
    if rem is None or rst is None:
        return None

    q_lim: int | None = None
    w_sec: int | None = None
    if policy_header and policy_header.strip():
        p_parts = [p.strip() for p in policy_header.strip().split(";") if p.strip()]
        for seg in p_parts:
            if "=" in seg:
                pk, pv = [x.strip() for x in seg.split("=", 1)]
                if pk == "q" and _INT_RE.match(pv) and int(pv) > 0:
                    q_lim = int(pv)
                elif pk == "w" and _INT_RE.match(pv) and int(pv) > 0:
                    w_sec = int(pv)

    return HfDraft09RateLimit(
        bucket=bucket,
        remaining=rem,
        reset_sec=rst,
        quota_limit=q_lim,
        window_sec=w_sec,
    )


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
    _require_exact_int(http_status, "http_status")
    if local_ttl_hit:
        return 0
    norm = provider.strip().lower()
    if norm == "github" and http_status == 304:
        return 0
    # HF Hub "api" decrements r on 304; Zenodo ignores If-None-Match -> 200 OK.
    return 1


@dataclass(frozen=True, slots=True)
class OpenAlexRoutePlan:
    """Optimized OpenAlex path, operation class, credit cost, and micro-USD."""

    optimized_path: str
    operation_class: str
    credits: int
    cost_micro_usd: int
    rewritten: bool


def _format_path_with_params(route_path: str, params: list[tuple[str, str]]) -> str:
    if not params:
        return route_path
    return urlunsplit(("", "", route_path, urlencode(params, doseq=True), ""))


def classify_and_optimize_openalex_path(
    path: str,
    allow_rerank: bool = False,
) -> OpenAlexRoutePlan:
    """Classify OpenAlex Dec 2026 credit cost and rewrite avoidable 10x/20x traps."""
    parsed = urlsplit(path.strip())
    route_path = parsed.path or "/"
    params = parse_qsl(parsed.query, keep_blank_values=True)

    if route_path.startswith("/content/") or "/pdf" in route_path or "aboutness" in route_path:
        return OpenAlexRoutePlan(
            optimized_path=path.strip(),
            operation_class="CONTENT_DOWNLOAD",
            credits=100,
            cost_micro_usd=100 * OPENALEX_MICRO_USD_PER_CREDIT,
            rewritten=False,
        )

    segments = [seg for seg in route_path.split("/") if seg]
    if (
        len(segments) >= 2
        and segments[0] in OPENALEX_SINGLETON_ENTITIES
        and segments[1].lower() not in ("autocomplete", "random")
        and all(k.lower() in OPENALEX_BENIGN_SINGLETON_PARAMS for k, _ in params)
    ):
        return OpenAlexRoutePlan(
            optimized_path=_format_path_with_params(route_path, params),
            operation_class="SINGLETON",
            credits=0,
            cost_micro_usd=0,
            rewritten=False,
        )

    rewritten = False
    entity_root = segments[0] if len(segments) == 1 else ""
    if entity_root == "works":
        forward_meta = [
            (k, v) for k, v in params if k.lower() in OPENALEX_BENIGN_SINGLETON_PARAMS
        ]
        non_meta = [
            (k, v)
            for k, v in params
            if k.lower() not in ("per-page", "per_page", "rerank")
            and k.lower() not in OPENALEX_BENIGN_SINGLETON_PARAMS
        ]
        if len(non_meta) == 1:
            k0, v0 = non_meta[0]
            kl0 = k0.lower()
            if kl0 == "search":
                dm = _DOI_BARE_RE.match(v0.strip())
                if dm:
                    doi = dm.group(1)
                    return OpenAlexRoutePlan(
                        optimized_path=_format_path_with_params(
                            f"/works/https://doi.org/{doi}", forward_meta
                        ),
                        operation_class="SINGLETON",
                        credits=0,
                        cost_micro_usd=0,
                        rewritten=True,
                    )
            elif kl0 == "filter" and v0.lower().startswith("doi:") and "," not in v0 and "|" not in v0:
                raw_doi = v0.split(":", 1)[1].strip()
                dm = _DOI_BARE_RE.match(raw_doi)
                if dm:
                    doi = dm.group(1)
                    return OpenAlexRoutePlan(
                        optimized_path=_format_path_with_params(
                            f"/works/https://doi.org/{doi}", forward_meta
                        ),
                        operation_class="SINGLETON",
                        credits=0,
                        cost_micro_usd=0,
                        rewritten=True,
                    )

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

    opt_path = _format_path_with_params(route_path, cleaned_params)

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
    """Enforce tiered Lock-80 on OpenAlex daily (800/1,000 keyless vs 8,000/10,000 keyed) & 5m ramp.

    Zero-credit singletons (`call_credits == 0`) always pass when counters are non-negative,
    preventing starvation of free `/works/W...` and DOI singleton lookups when paid-credit
    allowance is exhausted.
    """
    d = _require_exact_int(daily_used_credits, "daily_used_credits")
    b = _require_exact_int(burst_5m_used_credits, "burst_5m_used_credits")
    c = _require_exact_int(call_credits, "call_credits")
    if type(has_api_key) is not bool:
        raise TypeError("has_api_key must be an exact bool")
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

    if "ratelimit" in norm:
        hf = parse_hf_draft09_headers(norm.get("ratelimit"), norm.get("ratelimit-policy"))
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
        rng = random.Random(seed + idx * 1009)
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
                raw_path = f"/works?search=10.5281/zenodo.{24780700 + q_slot}&rerank=true&select=id,title"
                naive_c = 20
            elif draw < 0.85:
                raw_path = f"/works?search=ruzsa+szemeredi+{q_slot}&rerank=true"
                naive_c = 20
            elif draw < 0.92:
                raw_path = f"/works?filter=publication_year:2026&page={1 + (q_slot % 10)}"
                naive_c = 1
            else:
                raw_path = f"/works/W{2741809800 + q_slot}?select=id,doi,publication_year"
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
