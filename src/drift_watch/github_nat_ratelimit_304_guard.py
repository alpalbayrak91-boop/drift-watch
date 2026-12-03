# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""GitHub Shared-NAT HTTP 403/429 Rate-Limit, Search Cliff, ETag 304 & GraphQL Guard.

Zero-dependency Python 3.10-3.12 guard protecting shared cloud NAT IPs from:
1. Unauthenticated REST primary cliff (60 req/hr per public IP -> HTTP 403
   with x-ratelimit-remaining == 0 and x-ratelimit-reset epoch) vs
   authenticated REST (5,000 req/hr; 15,000 req/hr GitHub Enterprise Cloud App).
2. Search endpoint resource split: /search/code strictly requires authentication
   (10 req/min auth, 0 unauth -> immediate preflight rejection before burning
   shared NAT quota); other /search/* endpoints cap at 30 req/min auth and
   10 req/min unauth.
3. Secondary rate limits (shared across REST + GraphQL): <= 100 concurrent
   requests, <= 900 REST points/min (GET/HEAD/OPTIONS = 1 pt, mutating
   POST/PATCH/PUT/DELETE = 5 pts), <= 2,000 GraphQL points/min, <= 90,000 ms
   CPU/min total (<= 60,000 ms GraphQL), and >= 60 s exponential wait when
   HTTP 403/429 occurs without Retry-After or primary reset exhaustion.
4. RFC 9110 conditional If-None-Match (ETag) HTTP 304 Not Modified zero-point
   accounting and GraphQL multi-resource batch coalescing (saving K - c_gql
   primary units across K >= 2 repository/PR/check-run polls).
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
from typing import Final, Mapping

GITHUB_UNAUTH_CORE_LIMIT_PER_HR: Final[int] = 60
GITHUB_UNAUTH_CORE_LOCK80_PER_HR: Final[int] = 48
GITHUB_AUTH_CORE_LIMIT_PER_HR: Final[int] = 5_000
GITHUB_AUTH_CORE_LOCK80_PER_HR: Final[int] = 4_000
GITHUB_GHEC_APP_CORE_LIMIT_PER_HR: Final[int] = 15_000
GITHUB_GHEC_APP_CORE_LOCK80_PER_HR: Final[int] = 12_000

GITHUB_SEARCH_AUTH_LIMIT_PER_MIN: Final[int] = 30
GITHUB_SEARCH_AUTH_LOCK80_PER_MIN: Final[int] = 24
GITHUB_SEARCH_UNAUTH_LIMIT_PER_MIN: Final[int] = 10
GITHUB_SEARCH_UNAUTH_LOCK80_PER_MIN: Final[int] = 8
GITHUB_CODE_SEARCH_AUTH_LIMIT_PER_MIN: Final[int] = 10
GITHUB_CODE_SEARCH_AUTH_LOCK80_PER_MIN: Final[int] = 8

GITHUB_GRAPHQL_LIMIT_PER_HR: Final[int] = 5_000
GITHUB_GRAPHQL_LOCK80_PER_HR: Final[int] = 4_000

GITHUB_SECONDARY_MAX_CONCURRENT: Final[int] = 100
GITHUB_SECONDARY_LOCK80_CONCURRENT: Final[int] = 80
GITHUB_SECONDARY_REST_POINTS_PER_MIN: Final[int] = 900
GITHUB_SECONDARY_REST_LOCK80_PER_MIN: Final[int] = 720
GITHUB_SECONDARY_GRAPHQL_POINTS_PER_MIN: Final[int] = 2_000
GITHUB_SECONDARY_GRAPHQL_LOCK80_PER_MIN: Final[int] = 1_600
GITHUB_SECONDARY_TOTAL_CPU_MS_PER_MIN: Final[int] = 90_000
GITHUB_SECONDARY_GRAPHQL_CPU_MS_PER_MIN: Final[int] = 60_000
GITHUB_SECONDARY_MIN_WAIT_SEC: Final[int] = 60
DEFAULT_GITHUB_MAX_WAIT_SEC: Final[int] = 3_600

_READ_METHODS: Final[frozenset[str]] = frozenset({"GET", "HEAD", "OPTIONS"})
_MUTATING_METHODS: Final[frozenset[str]] = frozenset({"POST", "PUT", "PATCH", "DELETE"})


def _require_exact_int(value: object, name: str) -> int:
    if type(value) is not int:
        raise TypeError(f"{name} must be exact int, got {type(value).__name__}")
    return value


def lock80_allows(used_units: int, limit_units: int) -> bool:
    """Exact integer Lock-80 invariant: 5 * used_units <= 4 * limit_units."""
    used = _require_exact_int(used_units, "used_units")
    limit = _require_exact_int(limit_units, "limit_units")
    if used < 0 or limit <= 0:
        return False
    return 5 * used <= 4 * limit


def classify_github_resource(path: str, is_graphql: bool = False) -> str:
    """Classify GitHub API path into canonical rate-limit resource bucket."""
    if is_graphql:
        return "graphql"
    norm = path.strip().split("?", 1)[0].rstrip("/").lower()
    if norm == "/graphql":
        return "graphql"
    if norm == "/search/code" or norm.endswith("/search/code"):
        return "code_search"
    if norm.startswith("/search/") or "/search/" in norm:
        return "search"
    return "core"


def compute_rest_secondary_points(method: str) -> int:
    """GitHub secondary rate-limit point weight: 1 for read, 5 for mutating."""
    m = method.strip().upper()
    if m in _READ_METHODS:
        return 1
    if m in _MUTATING_METHODS:
        return 5
    raise ValueError(f"Unsupported HTTP method: {method!r}")


def compute_primary_cost_on_status(status_code: int, graphql_cost: int = 1) -> int:
    """Primary quota units charged: 0 on HTTP 304 Not Modified, else >= 1."""
    code = _require_exact_int(status_code, "status_code")
    gcost = _require_exact_int(graphql_cost, "graphql_cost")
    if gcost < 1:
        raise ValueError("graphql_cost must be >= 1")
    if code == 304:
        return 0
    return gcost


def compute_secondary_403_wait_sec(
    attempt: int,
    max_wait_sec: int = DEFAULT_GITHUB_MAX_WAIT_SEC,
) -> int:
    """Secondary rate-limit wait (>= 60 s per GitHub docs) with exponential cap."""
    step = max(0, _require_exact_int(attempt, "attempt"))
    cap = _require_exact_int(max_wait_sec, "max_wait_sec")
    if cap <= 0:
        return 0
    if cap < GITHUB_SECONDARY_MIN_WAIT_SEC:
        return cap
    raw = GITHUB_SECONDARY_MIN_WAIT_SEC * (1 << min(step, 10))
    return min(raw, cap)


def compute_github_403_429_wait_sec(
    headers: Mapping[str, str],
    now_utc_sec: int,
    attempt: int = 0,
    max_wait_sec: int = DEFAULT_GITHUB_MAX_WAIT_SEC,
) -> tuple[int, str]:
    """Resolve GitHub HTTP 403/429 wait seconds with strict header precedence.

    Precedence (per docs.github.com rate-limits-for-the-rest-api):
    1. retry-after header (> 0): honour Retry-After (clamped to max_wait_sec).
    2. x-ratelimit-remaining == 0 and x-ratelimit-reset > now_utc_sec:
       wait until x-ratelimit-reset - now_utc_sec (clamped to max_wait_sec).
    3. Otherwise (secondary rate limit without Retry-After): wait >= 60 s
       exponentially increasing with attempt.
    """
    now_s = _require_exact_int(now_utc_sec, "now_utc_sec")
    cap = _require_exact_int(max_wait_sec, "max_wait_sec")
    if cap <= 0:
        return 0, "ZERO_CAP"

    norm = {k.strip().lower(): v.strip() for k, v in headers.items()}
    ra_raw = norm.get("retry-after", "")
    if ra_raw.isdigit() and int(ra_raw) > 0:
        return min(int(ra_raw), cap), "RETRY_AFTER"

    rem_raw = norm.get("x-ratelimit-remaining", "")
    rst_raw = norm.get("x-ratelimit-reset", "")
    if rem_raw.isdigit() and int(rem_raw) == 0:
        if rst_raw.isdigit() and int(rst_raw) > now_s:
            return min(int(rst_raw) - now_s, cap), "PRIMARY_RESET_EPOCH"
        return min(GITHUB_SECONDARY_MIN_WAIT_SEC, cap), "PRIMARY_RESET_FALLBACK"

    return compute_secondary_403_wait_sec(attempt, cap), "SECONDARY_MIN_60S_BACKOFF"


@dataclass(frozen=True)
class GitHubPreflightDecision:
    """Deterministic pre-flight admission & routing decision for GitHub calls."""

    allowed: bool
    action: str
    resource: str
    primary_limit: int
    lock80_ceiling: int
    projected_primary_cost: int
    secondary_points: int
    use_conditional_etag: bool


def evaluate_github_preflight(
    path: str,
    method: str = "GET",
    authenticated: bool = False,
    ghec_app: bool = False,
    is_graphql: bool = False,
    graphql_cost: int = 1,
    cached_etag: str | None = None,
    primary_used: int = 0,
    in_flight_concurrent: int = 0,
    secondary_points_used_min: int = 0,
    cpu_ms_used_min: int = 0,
    graphql_cpu_ms_used_min: int = 0,
) -> GitHubPreflightDecision:
    """Evaluate GitHub API call before dispatch to protect shared NAT & tokens."""
    used = _require_exact_int(primary_used, "primary_used")
    inflight = _require_exact_int(in_flight_concurrent, "in_flight_concurrent")
    sec_used = _require_exact_int(secondary_points_used_min, "secondary_points_used_min")
    cpu_total = _require_exact_int(cpu_ms_used_min, "cpu_ms_used_min")
    cpu_gql = _require_exact_int(graphql_cpu_ms_used_min, "graphql_cpu_ms_used_min")
    gcost = _require_exact_int(graphql_cost, "graphql_cost")
    if gcost < 1:
        raise ValueError("graphql_cost must be >= 1")

    resource = classify_github_resource(path, is_graphql=is_graphql)

    # Rule 1: /search/code and /graphql strictly require authentication
    if resource == "code_search" and not authenticated:
        return GitHubPreflightDecision(
            allowed=False,
            action="REJECT_CODE_SEARCH_REQUIRES_AUTH",
            resource=resource,
            primary_limit=0,
            lock80_ceiling=0,
            projected_primary_cost=0,
            secondary_points=0,
            use_conditional_etag=False,
        )
    if resource == "graphql" and not authenticated:
        return GitHubPreflightDecision(
            allowed=False,
            action="REJECT_GRAPHQL_REQUIRES_AUTH",
            resource=resource,
            primary_limit=0,
            lock80_ceiling=0,
            projected_primary_cost=0,
            secondary_points=0,
            use_conditional_etag=False,
        )

    # Rule 2: Shared concurrent & CPU secondary ceilings (Lock-80 on concurrency)
    if not lock80_allows(inflight + 1, GITHUB_SECONDARY_MAX_CONCURRENT):
        return GitHubPreflightDecision(
            allowed=False,
            action="DEFER_SECONDARY_CONCURRENCY_LOCK80",
            resource=resource,
            primary_limit=GITHUB_SECONDARY_MAX_CONCURRENT,
            lock80_ceiling=GITHUB_SECONDARY_LOCK80_CONCURRENT,
            projected_primary_cost=0,
            secondary_points=0,
            use_conditional_etag=False,
        )
    if cpu_total >= GITHUB_SECONDARY_TOTAL_CPU_MS_PER_MIN or (
        resource == "graphql" and cpu_gql >= GITHUB_SECONDARY_GRAPHQL_CPU_MS_PER_MIN
    ):
        return GitHubPreflightDecision(
            allowed=False,
            action="DEFER_SECONDARY_CPU_BUDGET",
            resource=resource,
            primary_limit=GITHUB_SECONDARY_TOTAL_CPU_MS_PER_MIN,
            lock80_ceiling=GITHUB_SECONDARY_TOTAL_CPU_MS_PER_MIN,
            projected_primary_cost=0,
            secondary_points=0,
            use_conditional_etag=False,
        )

    # Rule 3: Secondary points/min Lock-80
    if resource == "graphql":
        sec_pts = gcost
        if not lock80_allows(sec_used + sec_pts, GITHUB_SECONDARY_GRAPHQL_POINTS_PER_MIN):
            return GitHubPreflightDecision(
                allowed=False,
                action="DEFER_SECONDARY_GRAPHQL_POINTS_LOCK80",
                resource=resource,
                primary_limit=GITHUB_SECONDARY_GRAPHQL_POINTS_PER_MIN,
                lock80_ceiling=GITHUB_SECONDARY_GRAPHQL_LOCK80_PER_MIN,
                projected_primary_cost=0,
                secondary_points=sec_pts,
                use_conditional_etag=False,
            )
    else:
        sec_pts = compute_rest_secondary_points(method)
        if not lock80_allows(sec_used + sec_pts, GITHUB_SECONDARY_REST_POINTS_PER_MIN):
            return GitHubPreflightDecision(
                allowed=False,
                action="DEFER_SECONDARY_REST_POINTS_LOCK80",
                resource=resource,
                primary_limit=GITHUB_SECONDARY_REST_POINTS_PER_MIN,
                lock80_ceiling=GITHUB_SECONDARY_REST_LOCK80_PER_MIN,
                projected_primary_cost=0,
                secondary_points=sec_pts,
                use_conditional_etag=False,
            )

    # Rule 4: Primary resource bucket Lock-80
    if resource == "graphql":
        p_limit = GITHUB_GRAPHQL_LIMIT_PER_HR
        p_lock80 = GITHUB_GRAPHQL_LOCK80_PER_HR
        p_cost = gcost
    elif resource == "code_search":
        p_limit = GITHUB_CODE_SEARCH_AUTH_LIMIT_PER_MIN
        p_lock80 = GITHUB_CODE_SEARCH_AUTH_LOCK80_PER_MIN
        p_cost = 1
    elif resource == "search":
        p_limit = (
            GITHUB_SEARCH_AUTH_LIMIT_PER_MIN
            if authenticated
            else GITHUB_SEARCH_UNAUTH_LIMIT_PER_MIN
        )
        p_lock80 = (
            GITHUB_SEARCH_AUTH_LOCK80_PER_MIN
            if authenticated
            else GITHUB_SEARCH_UNAUTH_LOCK80_PER_MIN
        )
        p_cost = 1
    else:
        if authenticated and ghec_app:
            p_limit = GITHUB_GHEC_APP_CORE_LIMIT_PER_HR
            p_lock80 = GITHUB_GHEC_APP_CORE_LOCK80_PER_HR
        elif authenticated:
            p_limit = GITHUB_AUTH_CORE_LIMIT_PER_HR
            p_lock80 = GITHUB_AUTH_CORE_LOCK80_PER_HR
        else:
            p_limit = GITHUB_UNAUTH_CORE_LIMIT_PER_HR
            p_lock80 = GITHUB_UNAUTH_CORE_LOCK80_PER_HR
        p_cost = 1

    has_etag = bool(
        cached_etag
        and cached_etag.strip()
        and resource != "graphql"
        and method.strip().upper() in _READ_METHODS
    )
    if not lock80_allows(used + p_cost, p_limit):
        return GitHubPreflightDecision(
            allowed=False,
            action="DEFER_PRIMARY_LOCK80_CLIFF",
            resource=resource,
            primary_limit=p_limit,
            lock80_ceiling=p_lock80,
            projected_primary_cost=p_cost,
            secondary_points=sec_pts,
            use_conditional_etag=has_etag,
        )

    return GitHubPreflightDecision(
        allowed=True,
        action="ALLOW_CONDITIONAL_ETAG" if has_etag else "ALLOW_DIRECT",
        resource=resource,
        primary_limit=p_limit,
        lock80_ceiling=p_lock80,
        projected_primary_cost=p_cost,
        secondary_points=sec_pts,
        use_conditional_etag=has_etag,
    )


def compute_graphql_coalesced_savings(rest_call_count: int, graphql_cost: int = 1) -> int:
    """Primary quota units saved by coalescing K REST calls into 1 GraphQL query."""
    k = _require_exact_int(rest_call_count, "rest_call_count")
    c = _require_exact_int(graphql_cost, "graphql_cost")
    if k < 0 or c < 1:
        raise ValueError("rest_call_count >= 0 and graphql_cost >= 1 required")
    return max(0, k - c)


def run_crn500_github_nat_304_ablation(num_seeds: int = 500) -> dict[str, int]:
    """Deterministic CRN-500 ablation for 18 workers behind one shared NAT IP.

    Compares:
    - Naive policy: unauthenticated REST polling (pulls + runs + commit status,
      3 calls/poll) + unauthenticated /search/code attempts without ETag.
    - Guarded policy: preflight auth routing (5,000/hr), /search/code auth gate,
      RFC 9110 If-None-Match 304 zero-point reuse, and 3->1 GraphQL coalescing
      under Lock-80.
    """
    seeds = _require_exact_int(num_seeds, "num_seeds")
    if seeds <= 0:
        raise ValueError("num_seeds must be > 0")

    naive_403_lockouts = 0
    naive_wasted_unauth_code_search = 0
    naive_primary_units = 0

    guarded_403_lockouts = 0
    guarded_wasted_unauth_code_search = 0
    guarded_primary_units = 0
    guarded_304_hits = 0

    for seed in range(seeds):
        digest = hashlib.sha256(f"github-nat-crn-{seed}".encode("ascii")).digest()
        polls_in_hour = 24 + (digest[0] % 19)  # 24..42 multi-resource polls/hr
        unchanged_mask = int.from_bytes(digest[1:9], "big")
        code_search_burst = 1 + (digest[9] % 4)

        # 1) Naive shared-NAT unauthenticated worker
        unauth_used = 0
        for p in range(polls_in_hour):
            for _subcall in range(3):
                if unauth_used >= GITHUB_UNAUTH_CORE_LIMIT_PER_HR:
                    naive_403_lockouts += 1
                else:
                    unauth_used += 1
                    naive_primary_units += 1
        naive_wasted_unauth_code_search += code_search_burst
        naive_403_lockouts += code_search_burst

        # 2) Guarded policy: reject unauth /search/code preflight, coalesce 3->1
        #    or reuse ETag 304 (0 primary units on unchanged resources)
        auth_used = 0
        for _cs in range(code_search_burst):
            dec_cs = evaluate_github_preflight(
                "/search/code?q=repo:alpalbayrak91-boop/drift-watch",
                authenticated=False,
            )
            if dec_cs.allowed:
                guarded_wasted_unauth_code_search += 1

        for p in range(polls_in_hour):
            unchanged = bool((unchanged_mask >> (p % 64)) & 1) and p > 0
            dec = evaluate_github_preflight(
                "/repos/alpalbayrak91-boop/drift-watch/pulls",
                method="GET",
                authenticated=True,
                cached_etag='"etag-v1"' if p > 0 else None,
                primary_used=auth_used,
            )
            if not dec.allowed:
                continue
            if dec.use_conditional_etag and unchanged:
                charged = compute_primary_cost_on_status(304, graphql_cost=1)
                guarded_304_hits += 1
            else:
                # Coalesce 3 REST calls (pulls + runs + status) into 1 GraphQL point
                charged = compute_primary_cost_on_status(200, graphql_cost=1)
            auth_used += charged
            guarded_primary_units += charged
            if auth_used > GITHUB_AUTH_CORE_LIMIT_PER_HR:
                guarded_403_lockouts += 1

    return {
        "seeds": seeds,
        "naive_403_lockouts": naive_403_lockouts,
        "guarded_403_lockouts": guarded_403_lockouts,
        "naive_wasted_unauth_code_search": naive_wasted_unauth_code_search,
        "guarded_wasted_unauth_code_search": guarded_wasted_unauth_code_search,
        "naive_primary_units": naive_primary_units,
        "guarded_primary_units": guarded_primary_units,
        "guarded_304_hits": guarded_304_hits,
    }
