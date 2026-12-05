"""Zero-Cost Search Federation Guard and P95-Bounded DS-EntropicWhittle Router.

Implements verified quota, endpoint, and risk-sensitive routing invariants for:
  1. Firecrawl v2 Government (/v2/search/gov, 300 RPM, 0 credits) and Research
     (/v2/search/research/papers and /proteins, 100 RPM, 0 credits) dedicated
     endpoints vs paid general /v2/search categories=["research"] (2 credits/10)
     and paid /v2/scrape (1+ credit even on .gov/.edu) plus 2026-12-10 v1 sunset.
  2. Brave Search API zero_card_strict gate (credit card required on self-serve
     plans; keyless x402 endpoint bills 0.0050 USD/req USDC on Base eip155:8453
     with zero free quota), Lock-80 = 800 cap on /res/v1/web/search (50 RPS),
     2-RPS /res/v1/answers token-billing veto, and comma-delimited multi-window
     X-RateLimit-* header normalization with synthesized Retry-After.
  3. Exa Starter cardless 10.00 USD/month (Lock-80 = 8.00 USD = 8,000,000 micro-USD)
     endpoint QPS split (5 QPS deep search and agent start at 2 QPS units/start,
     10 QPS lite/auto search and answer, 20 QPS websets, 100 QPS contents, 0 QPS
     agent poll), /contents per-view cost clamp, and Starter snapshotAsOf strip.
  4. Tavily Researcher cardless 1,000 credits/month (Lock-80 = 800, 100 RPM)
     basic=1 credit pinning (auto_parameters=False) and HTTP 434 Flex-tier
     parameter stripping (max_age_hours, fetch_timeout) on free plans.
  5. Tight empirical P95 max_completion_tokens reservation, pre-flight HTTP 413
     TPM reroute, 1-step 2x length-truncation retry, two-phase integer TPM escrow,
     and Donsker-Varadhan Beta-CGF DS-EntropicWhittle index with live router bridge
     and 500-seed Common Random Numbers (CRN) evaluation.

Currency hygiene (KURAL-3): ASCII-36 is strictly absent; all monetary amounts
are expressed in integer micro-USD or explicit USD strings.
"""

from __future__ import annotations

from dataclasses import dataclass
import math
import random
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple
from urllib.parse import urlparse


FIRECRAWL_V1_SUNSET_EPOCH_UTC: int = 1796914800  # 2026-12-10T15:00:00Z
BRAVE_SELF_SERVE_MONTHLY_FREE_REQUESTS: int = 1000
BRAVE_LOCK80_MONTHLY_REQUESTS: int = 800
BRAVE_WEB_SEARCH_RPS: int = 50
BRAVE_ANSWERS_RPS: int = 2
BRAVE_X402_HOST: str = "search.agent.s.brave.app"
BRAVE_X402_MICRO_USD_PER_REQ: int = 5000  # 0.0050 USD in USDC base units

EXA_STARTER_MONTHLY_MICRO_USD: int = 10_000_000  # 10.00 USD
EXA_STARTER_LOCK80_MICRO_USD: int = 8_000_000  # 8.00 USD (2,000 lite searches)
EXA_LITE_SEARCH_MICRO_USD: int = 4_000  # 4.00 USD / 1,000 searches (<=10 results)
EXA_DEEP_LITE_SEARCH_MICRO_USD: int = 12_000  # 12.00 USD / 1,000 searches
EXA_DEEP_SEARCH_MICRO_USD: int = 15_000  # 15.00 USD / 1,000 searches
EXA_CONTENTS_PER_VIEW_MICRO_USD: int = 1_000  # 1.00 USD / 1,000 pages per view
EXA_STARTER_MAX_ACTIVE_AGENT_RUNS: int = 50

TAVILY_FREE_MONTHLY_CREDITS: int = 1000
TAVILY_LOCK80_MONTHLY_CREDITS: int = 800
TAVILY_SEARCH_RPM: int = 100
TAVILY_RESEARCH_RPM: int = 20

DEFAULT_PROVIDER_FALLBACK_MAX_TOKENS: int = 4096
GROQ_FREE_DEFAULT_TPM_LIMIT: int = 8000

TASK_PROFILE_COLD_START_P95_TOKENS: Dict[str, int] = {
    "classification": 96,
    "router_tool": 384,
    "json_extract": 512,
    "qa_short": 640,
    "synthesis": 1024,
    "code_patch": 1536,
}


def ds_entropic_whittle_search_federation_gate6_bps(
    b0: bool,
    b1: bool,
    b2: bool,
    b3: bool,
    b4: bool,
    b5: bool,
) -> int:
    """Pure-AST 6-slot supermodular gate matching Lean dse16_supermodular_gate_strict_synergy.

    Invariants:
      - Zero global references (__code__.co_names == ()).
      - Exactly 6 local variables (b0..b5).
      - Returns 10,000 bps iff all 6 invariants hold; pairwise synergy terms
        yield strict discrete supermodularity.
    """
    return (
        (1400 if b0 else 0)
        + (1500 if b1 else 0)
        + (1500 if b2 else 0)
        + (1400 if b3 else 0)
        + (1500 if b4 else 0)
        + (1500 if b5 else 0)
        + (300 if (b0 and b1) else 0)
        + (400 if (b2 and b3) else 0)
        + (500 if (b4 and b5) else 0)
    )


@dataclass(frozen=True)
class BraveWindowState:
    """Normalized Brave Search multi-window rate-limit state."""

    burst_limit_rps: int
    burst_remaining: int
    burst_reset_s: int
    monthly_limit: int
    monthly_remaining_effective: int
    monthly_reset_s: int
    org_remaining: int
    effective_remaining: int
    synthesized_retry_after_s: int


@dataclass(frozen=True)
class SearchFederationDecision:
    """Normalized routing and sanitization outcome for a search API call."""

    provider: str
    admissible: bool
    normalized_path: str
    normalized_payload: Dict[str, Any]
    estimated_credits: int
    estimated_micro_usd: int
    qps_cap: float
    qps_units_consumed: int
    consumes_general_web_rpm: bool
    persistent_cache_allowed: bool
    rewritten_endpoint: bool
    stripped_fields: Tuple[str, ...]
    reason: str


@dataclass(frozen=True)
class P95CompletionBudget:
    """Tight empirical P95 completion-token reservation and pre-flight TPM check."""

    task_profile: str
    prompt_tokens: int
    p95_max_completion_tokens: int
    retry_2x_completion_tokens: int
    default_unbounded_tokens: int
    upfront_tpm_reserve: int
    default_upfront_tpm_reserve: int
    saved_tpm_reserve: int
    admissible_within_remaining: bool
    precheck_413_reroute: bool
    reason: str


@dataclass(frozen=True)
class DsEntropicArmState:
    """Empirical telemetry and quota parameters for a candidate LLM or search arm."""

    arm_id: str
    provider: str
    base_reward_bps: int
    tpm_limit: int
    tpm_remaining: int
    model_hard_max_tokens: int
    ok_count: int = 0
    quota_429_count: int = 0
    server_err_count: int = 0
    timeout_count: int = 0
    consecutive_hard_errors: int = 0
    prior_alpha: float = 1.0
    prior_beta: float = 1.0


@dataclass(frozen=True)
class DsEntropicArmScore:
    """Evaluated DS-EntropicWhittle score and admission metadata for one arm."""

    arm_id: str
    provider: str
    admissible: bool
    quarantined: bool
    precheck_413_blocked: bool
    p95_max_completion_tokens: int
    upfront_tpm_reserve: int
    posterior_fail_mean_bps: int
    entropic_penalty_bps: int
    kl_ambiguity_penalty_bps: int
    tpm_shadow_penalty_bps: int
    ds_entropic_whittle_bps: int
    risk_neutral_whittle_bps: int
    reason: str


def parse_brave_multi_window_headers(
    headers: Mapping[str, str],
    monthly_2xx_used: int = 0,
    lock80_cap: int = BRAVE_LOCK80_MONTHLY_REQUESTS,
) -> BraveWindowState:
    """Parse Brave comma-separated X-RateLimit-{Limit,Remaining,Reset} headers safely."""
    lower_map = {k.strip().lower(): v.strip() for k, v in headers.items()}

    def _parse_ints(raw: str, default: Tuple[int, ...]) -> List[int]:
        if not raw:
            return list(default)
        out: List[int] = []
        for part in raw.split(","):
            token = part.strip()
            if not token:
                continue
            try:
                out.append(max(0, int(float(token))))
            except ValueError:
                out.append(0)
        return out if out else list(default)

    limits = _parse_ints(lower_map.get("x-ratelimit-limit", ""), (BRAVE_WEB_SEARCH_RPS, 0))
    rems = _parse_ints(lower_map.get("x-ratelimit-remaining", ""), (BRAVE_WEB_SEARCH_RPS, 0))
    resets = _parse_ints(lower_map.get("x-ratelimit-reset", ""), (1, 0))

    while len(limits) < 2:
        limits.append(0)
    while len(rems) < len(limits):
        rems.append(0)
    while len(resets) < len(limits):
        resets.append(1)

    burst_lim = limits[0] if limits[0] > 0 else BRAVE_WEB_SEARCH_RPS
    burst_rem = rems[0]
    burst_rst = max(1, resets[0])

    monthly_lim = limits[1]
    header_monthly_rem = rems[1]
    monthly_rst = resets[1]

    lock80_rem = max(0, lock80_cap - max(0, monthly_2xx_used))
    if monthly_lim == 0:
        monthly_eff_rem = lock80_rem
    else:
        monthly_eff_rem = min(header_monthly_rem, lock80_rem)

    org_rem = lock80_rem
    org_lim = 0
    org_rst = 1
    if len(limits) >= 3 and limits[2] > 0:
        org_lim = limits[2]
        org_rem = rems[2]
        org_rst = max(1, resets[2])

    effective_rem = min(burst_rem, monthly_eff_rem, org_rem)

    retry_candidates: List[int] = []
    if burst_lim > 0 and burst_rem == 0:
        retry_candidates.append(burst_rst)
    if (monthly_lim > 0 and header_monthly_rem == 0) or lock80_rem == 0:
        retry_candidates.append(max(1, monthly_rst))
    if org_lim > 0 and org_rem == 0:
        retry_candidates.append(org_rst)

    retry_after_s = max(retry_candidates) if retry_candidates else 0
    return BraveWindowState(
        burst_limit_rps=burst_lim,
        burst_remaining=burst_rem,
        burst_reset_s=burst_rst,
        monthly_limit=monthly_lim,
        monthly_remaining_effective=monthly_eff_rem,
        monthly_reset_s=monthly_rst,
        org_remaining=org_rem,
        effective_remaining=effective_rem,
        synthesized_retry_after_s=retry_after_s,
    )


def normalize_search_federation_request(
    provider: str,
    endpoint_or_url: str,
    payload: Optional[Mapping[str, Any]] = None,
    *,
    zero_card_strict: bool = True,
    zero_cash_strict: bool = True,
    zero_credit_only: bool = False,
    has_preactivated_key: bool = False,
    monthly_used_units: int = 0,
    active_exa_agent_runs: int = 0,
    clamp_exa_single_view: bool = True,
    now_epoch_utc: int = 1796454420,
) -> SearchFederationDecision:
    """Validate, rewrite, and cost-bound a federated search request."""
    prov = provider.strip().lower()
    body: Dict[str, Any] = dict(payload or {})
    parsed = urlparse(endpoint_or_url)
    host = (parsed.netloc or "").lower()
    path = parsed.path or endpoint_or_url.strip()
    if not path.startswith("/"):
        path = "/" + path

    if prov == "firecrawl":
        if path.startswith("/v1/") or path == "/v1" or path.endswith("/extract"):
            if now_epoch_utc >= FIRECRAWL_V1_SUNSET_EPOCH_UTC:
                return SearchFederationDecision(
                    provider=prov,
                    admissible=False,
                    normalized_path=path,
                    normalized_payload=body,
                    estimated_credits=0,
                    estimated_micro_usd=0,
                    qps_cap=0.0,
                    qps_units_consumed=0,
                    consumes_general_web_rpm=False,
                    persistent_cache_allowed=True,
                    rewritten_endpoint=False,
                    stripped_fields=(),
                    reason="firecrawl_v1_and_extract_sunset_http_410",
                )
        if path in ("/v2/search/gov", "/v2/search/gov/"):
            daily_rem = 1000 - max(0, monthly_used_units)
            ok = daily_rem > 0
            return SearchFederationDecision(
                provider=prov,
                admissible=ok,
                normalized_path="/v2/search/gov",
                normalized_payload=body,
                estimated_credits=0,
                estimated_micro_usd=0,
                qps_cap=5.0,
                qps_units_consumed=1 if ok else 0,
                consumes_general_web_rpm=False,
                persistent_cache_allowed=True,
                rewritten_endpoint=False,
                stripped_fields=(),
                reason="ok_firecrawl_dedicated_gov_zero_credit" if ok else "firecrawl_gov_daily_1000_exhausted",
            )
        if path.startswith("/v2/search/research/"):
            sub = path.rstrip("/")
            if sub not in ("/v2/search/research/papers", "/v2/search/research/proteins"):
                return SearchFederationDecision(
                    provider=prov,
                    admissible=False,
                    normalized_path=sub,
                    normalized_payload=body,
                    estimated_credits=0,
                    estimated_micro_usd=0,
                    qps_cap=0.0,
                    qps_units_consumed=0,
                    consumes_general_web_rpm=False,
                    persistent_cache_allowed=True,
                    rewritten_endpoint=False,
                    stripped_fields=(),
                    reason="firecrawl_unknown_research_subendpoint",
                )
            daily_rem = 1000 - max(0, monthly_used_units)
            ok = daily_rem > 0
            return SearchFederationDecision(
                provider=prov,
                admissible=ok,
                normalized_path=sub,
                normalized_payload=body,
                estimated_credits=0,
                estimated_micro_usd=0,
                qps_cap=100.0 / 60.0,
                qps_units_consumed=1 if ok else 0,
                consumes_general_web_rpm=False,
                persistent_cache_allowed=True,
                rewritten_endpoint=False,
                stripped_fields=(),
                reason="ok_firecrawl_dedicated_research_zero_credit" if ok else "firecrawl_research_daily_1000_exhausted",
            )
        if path.rstrip("/") == "/v2/search":
            cats_raw = body.get("categories")
            cats = [str(c).strip().lower() for c in cats_raw] if isinstance(cats_raw, (list, tuple)) else []
            has_scrape_opts = bool(body.get("scrapeOptions"))
            if cats == ["gov"] and not has_scrape_opts:
                rewritten = dict(body)
                rewritten.pop("categories", None)
                return SearchFederationDecision(
                    provider=prov,
                    admissible=True,
                    normalized_path="/v2/search/gov",
                    normalized_payload=rewritten,
                    estimated_credits=0,
                    estimated_micro_usd=0,
                    qps_cap=5.0,
                    qps_units_consumed=1,
                    consumes_general_web_rpm=False,
                    persistent_cache_allowed=True,
                    rewritten_endpoint=True,
                    stripped_fields=("categories",),
                    reason="rewrote_general_search_gov_category_to_dedicated_300rpm_endpoint",
                )
            if cats == ["research"] and not has_scrape_opts and zero_credit_only:
                rewritten = dict(body)
                rewritten.pop("categories", None)
                return SearchFederationDecision(
                    provider=prov,
                    admissible=True,
                    normalized_path="/v2/search/research/papers",
                    normalized_payload=rewritten,
                    estimated_credits=0,
                    estimated_micro_usd=0,
                    qps_cap=100.0 / 60.0,
                    qps_units_consumed=1,
                    consumes_general_web_rpm=False,
                    persistent_cache_allowed=True,
                    rewritten_endpoint=True,
                    stripped_fields=("categories",),
                    reason="rewrote_paid_research_category_to_zero_credit_research_papers_index",
                )
            limit = max(1, int(body.get("limit", 10)))
            credits = 2 * ((limit + 9) // 10)
            if has_scrape_opts:
                credits += limit
            if zero_credit_only:
                return SearchFederationDecision(
                    provider=prov,
                    admissible=False,
                    normalized_path="/v2/search",
                    normalized_payload=body,
                    estimated_credits=credits,
                    estimated_micro_usd=0,
                    qps_cap=10.0 / 60.0,
                    qps_units_consumed=0,
                    consumes_general_web_rpm=True,
                    persistent_cache_allowed=True,
                    rewritten_endpoint=False,
                    stripped_fields=(),
                    reason="firecrawl_general_search_bills_2_credits_per_10_results",
                )
            return SearchFederationDecision(
                provider=prov,
                admissible=True,
                normalized_path="/v2/search",
                normalized_payload=body,
                estimated_credits=credits,
                estimated_micro_usd=0,
                qps_cap=10.0 / 60.0,
                qps_units_consumed=1,
                consumes_general_web_rpm=True,
                persistent_cache_allowed=True,
                rewritten_endpoint=False,
                stripped_fields=(),
                reason="ok_firecrawl_paid_general_search",
            )
        if path.rstrip("/") == "/v2/scrape":
            surcharge = 0
            formats = body.get("formats") or []
            if isinstance(formats, (list, tuple)):
                for fmt in formats:
                    if isinstance(fmt, dict) and fmt.get("type") == "json":
                        surcharge += 4
                    elif str(fmt).lower() == "json":
                        surcharge += 4
            if body.get("zeroDataRetention"):
                surcharge += 1
            credits = 1 + surcharge
            if zero_credit_only:
                return SearchFederationDecision(
                    provider=prov,
                    admissible=False,
                    normalized_path="/v2/scrape",
                    normalized_payload=body,
                    estimated_credits=credits,
                    estimated_micro_usd=0,
                    qps_cap=10.0 / 60.0,
                    qps_units_consumed=0,
                    consumes_general_web_rpm=False,
                    persistent_cache_allowed=True,
                    rewritten_endpoint=False,
                    stripped_fields=(),
                    reason="firecrawl_scrape_bills_credits_even_on_gov_edu",
                )
            return SearchFederationDecision(
                provider=prov,
                admissible=True,
                normalized_path="/v2/scrape",
                normalized_payload=body,
                estimated_credits=credits,
                estimated_micro_usd=0,
                qps_cap=10.0 / 60.0,
                qps_units_consumed=1,
                consumes_general_web_rpm=False,
                persistent_cache_allowed=True,
                rewritten_endpoint=False,
                stripped_fields=(),
                reason="ok_firecrawl_scrape_credit_metered",
            )

    if prov == "brave":
        if host == BRAVE_X402_HOST:
            return SearchFederationDecision(
                provider=prov,
                admissible=not zero_cash_strict,
                normalized_path=path,
                normalized_payload=body,
                estimated_credits=0,
                estimated_micro_usd=BRAVE_X402_MICRO_USD_PER_REQ,
                qps_cap=float(BRAVE_WEB_SEARCH_RPS),
                qps_units_consumed=0 if zero_cash_strict else 1,
                consumes_general_web_rpm=False,
                persistent_cache_allowed=False,
                rewritten_endpoint=False,
                stripped_fields=(),
                reason="brave_x402_agent_endpoint_charges_5000_micro_usd_per_call",
            )
        if zero_card_strict and not has_preactivated_key:
            return SearchFederationDecision(
                provider=prov,
                admissible=False,
                normalized_path=path,
                normalized_payload=body,
                estimated_credits=0,
                estimated_micro_usd=0,
                qps_cap=0.0,
                qps_units_consumed=0,
                consumes_general_web_rpm=False,
                persistent_cache_allowed=False,
                rewritten_endpoint=False,
                stripped_fields=(),
                reason="brave_requires_card_on_file_without_preactivated_key",
            )
        if "/answers" in path or "/chat/completions" in path:
            return SearchFederationDecision(
                provider=prov,
                admissible=not zero_cash_strict,
                normalized_path=path,
                normalized_payload=body,
                estimated_credits=1,
                estimated_micro_usd=4_000,
                qps_cap=float(BRAVE_ANSWERS_RPS),
                qps_units_consumed=0 if zero_cash_strict else 1,
                consumes_general_web_rpm=False,
                persistent_cache_allowed=False,
                rewritten_endpoint=False,
                stripped_fields=(),
                reason="brave_answers_capped_at_2rps_with_token_surcharges",
            )
        if monthly_used_units >= BRAVE_LOCK80_MONTHLY_REQUESTS:
            return SearchFederationDecision(
                provider=prov,
                admissible=False,
                normalized_path="/res/v1/web/search",
                normalized_payload=body,
                estimated_credits=0,
                estimated_micro_usd=0,
                qps_cap=float(BRAVE_WEB_SEARCH_RPS),
                qps_units_consumed=0,
                consumes_general_web_rpm=False,
                persistent_cache_allowed=False,
                rewritten_endpoint=False,
                stripped_fields=(),
                reason="brave_lock80_800_monthly_credit_exhausted",
            )
        return SearchFederationDecision(
            provider=prov,
            admissible=True,
            normalized_path="/res/v1/web/search",
            normalized_payload=body,
            estimated_credits=1,
            estimated_micro_usd=0,
            qps_cap=float(BRAVE_WEB_SEARCH_RPS),
            qps_units_consumed=1,
            consumes_general_web_rpm=False,
            persistent_cache_allowed=False,
            rewritten_endpoint=False,
            stripped_fields=(),
            reason="ok_brave_web_search_50rps_within_lock80",
        )

    if prov == "exa":
        stripped: List[str] = []
        clean = dict(body)
        if "snapshotAsOf" in clean:
            clean.pop("snapshotAsOf", None)
            stripped.append("snapshotAsOf")

        method = str(clean.pop("_http_method", "POST")).upper()
        if path.startswith("/agent/runs"):
            if method == "GET":
                return SearchFederationDecision(
                    provider=prov,
                    admissible=True,
                    normalized_path=path,
                    normalized_payload=clean,
                    estimated_credits=0,
                    estimated_micro_usd=0,
                    qps_cap=1000.0,
                    qps_units_consumed=0,
                    consumes_general_web_rpm=False,
                    persistent_cache_allowed=True,
                    rewritten_endpoint=False,
                    stripped_fields=tuple(stripped),
                    reason="ok_exa_agent_status_poll_zero_qps",
                )
            if active_exa_agent_runs >= EXA_STARTER_MAX_ACTIVE_AGENT_RUNS:
                return SearchFederationDecision(
                    provider=prov,
                    admissible=False,
                    normalized_path=path,
                    normalized_payload=clean,
                    estimated_credits=0,
                    estimated_micro_usd=0,
                    qps_cap=5.0,
                    qps_units_consumed=0,
                    consumes_general_web_rpm=False,
                    persistent_cache_allowed=True,
                    rewritten_endpoint=False,
                    stripped_fields=tuple(stripped),
                    reason="exa_starter_max_50_active_agent_runs_reached",
                )
            cost = EXA_DEEP_SEARCH_MICRO_USD
            ok = (monthly_used_units + cost) <= EXA_STARTER_LOCK80_MICRO_USD
            return SearchFederationDecision(
                provider=prov,
                admissible=ok,
                normalized_path="/agent/runs",
                normalized_payload=clean,
                estimated_credits=0,
                estimated_micro_usd=cost if ok else 0,
                qps_cap=5.0,
                qps_units_consumed=2 if ok else 0,
                consumes_general_web_rpm=False,
                persistent_cache_allowed=True,
                rewritten_endpoint=False,
                stripped_fields=tuple(stripped),
                reason="ok_exa_agent_run_5qps_2units" if ok else "exa_starter_lock80_exhausted",
            )

        if path.rstrip("/") == "/contents":
            urls = clean.get("urls") or clean.get("ids") or []
            pages = max(1, len(urls) if isinstance(urls, (list, tuple)) else 1)
            views = 0
            for view_key in ("text", "highlights", "summary"):
                if clean.get(view_key):
                    views += 1
            if views == 0:
                clean["text"] = True
                views = 1
            elif clamp_exa_single_view and views > 1:
                if clean.get("text"):
                    for extra in ("highlights", "summary"):
                        if clean.pop(extra, None) is not None:
                            stripped.append(extra)
                else:
                    kept = False
                    for extra in ("highlights", "summary"):
                        if clean.get(extra) and not kept:
                            kept = True
                        elif clean.pop(extra, None) is not None:
                            stripped.append(extra)
                views = 1
            cost = pages * views * EXA_CONTENTS_PER_VIEW_MICRO_USD
            ok = (monthly_used_units + cost) <= EXA_STARTER_LOCK80_MICRO_USD
            return SearchFederationDecision(
                provider=prov,
                admissible=ok,
                normalized_path="/contents",
                normalized_payload=clean,
                estimated_credits=0,
                estimated_micro_usd=cost if ok else 0,
                qps_cap=100.0,
                qps_units_consumed=1 if ok else 0,
                consumes_general_web_rpm=False,
                persistent_cache_allowed=True,
                rewritten_endpoint=False,
                stripped_fields=tuple(stripped),
                reason="ok_exa_contents_100qps" if ok else "exa_starter_lock80_exhausted",
            )

        if path.startswith("/websets"):
            cost = EXA_LITE_SEARCH_MICRO_USD
            ok = (monthly_used_units + cost) <= EXA_STARTER_LOCK80_MICRO_USD
            return SearchFederationDecision(
                provider=prov,
                admissible=ok,
                normalized_path=path,
                normalized_payload=clean,
                estimated_credits=0,
                estimated_micro_usd=cost if ok else 0,
                qps_cap=20.0,
                qps_units_consumed=1 if ok else 0,
                consumes_general_web_rpm=False,
                persistent_cache_allowed=True,
                rewritten_endpoint=False,
                stripped_fields=tuple(stripped),
                reason="ok_exa_websets_20qps" if ok else "exa_starter_lock80_exhausted",
            )

        search_type = str(clean.get("type", "lite")).strip().lower()
        num_results = max(1, int(clean.get("numResults", 10)))
        if search_type in ("deep", "deep-reasoning"):
            qps_cap = 5.0
            cost = EXA_DEEP_SEARCH_MICRO_USD
        elif search_type == "deep-lite":
            qps_cap = 5.0
            cost = EXA_DEEP_LITE_SEARCH_MICRO_USD
        else:
            qps_cap = 10.0
            if search_type not in ("lite", "auto", "neural", "fast", "keyword"):
                search_type = "lite"
            clean["type"] = search_type
            if num_results > 10 and zero_cash_strict:
                clean["numResults"] = 10
                stripped.append("numResults_clamped_10")
            cost = EXA_LITE_SEARCH_MICRO_USD

        if isinstance(clean.get("contents"), dict):
            cdict = dict(clean["contents"])
            cviews = sum(1 for vk in ("text", "highlights", "summary") if cdict.get(vk))
            if clamp_exa_single_view and cviews > 1:
                for extra in ("highlights", "summary"):
                    if cdict.get("text") and cdict.pop(extra, None) is not None:
                        stripped.append(f"contents.{extra}")
                cviews = sum(1 for vk in ("text", "highlights", "summary") if cdict.get(vk))
            clean["contents"] = cdict
            cost += max(1, min(10, int(clean.get("numResults", 10)))) * cviews * EXA_CONTENTS_PER_VIEW_MICRO_USD

        ok = (monthly_used_units + cost) <= EXA_STARTER_LOCK80_MICRO_USD
        return SearchFederationDecision(
            provider=prov,
            admissible=ok,
            normalized_path="/search" if path in ("/", "/search") else path,
            normalized_payload=clean,
            estimated_credits=0,
            estimated_micro_usd=cost if ok else 0,
            qps_cap=qps_cap,
            qps_units_consumed=1 if ok else 0,
            consumes_general_web_rpm=False,
            persistent_cache_allowed=True,
            rewritten_endpoint=False,
            stripped_fields=tuple(stripped),
            reason="ok_exa_search_within_starter_lock80" if ok else "exa_starter_lock80_exhausted",
        )

    if prov == "tavily":
        clean = dict(body)
        stripped = []
        if clean.get("auto_parameters") is True:
            clean["auto_parameters"] = False
            stripped.append("auto_parameters")
        if str(clean.get("search_depth", "basic")).lower() != "basic":
            clean["search_depth"] = "basic"
            stripped.append("search_depth_forced_basic")
        else:
            clean["search_depth"] = "basic"
        for flex_key in ("max_age_hours", "fetch_timeout"):
            if flex_key in clean:
                clean.pop(flex_key, None)
                stripped.append(flex_key)
        if clean.get("include_raw_content") == "text":
            clean["include_raw_content"] = False
            stripped.append("include_raw_content")

        is_research = path.rstrip("/") == "/research"
        rpm = TAVILY_RESEARCH_RPM if is_research else TAVILY_SEARCH_RPM
        credits = 1
        ok = (monthly_used_units + credits) <= TAVILY_LOCK80_MONTHLY_CREDITS
        return SearchFederationDecision(
            provider=prov,
            admissible=ok,
            normalized_path="/research" if is_research else "/search",
            normalized_payload=clean,
            estimated_credits=credits if ok else 0,
            estimated_micro_usd=0,
            qps_cap=rpm / 60.0,
            qps_units_consumed=1 if ok else 0,
            consumes_general_web_rpm=False,
            persistent_cache_allowed=True,
            rewritten_endpoint=False,
            stripped_fields=tuple(stripped),
            reason="ok_tavily_basic_1credit_434_safe" if ok else "tavily_lock80_800_credits_exhausted",
        )

    return SearchFederationDecision(
        provider=prov,
        admissible=False,
        normalized_path=path,
        normalized_payload=body,
        estimated_credits=0,
        estimated_micro_usd=0,
        qps_cap=0.0,
        qps_units_consumed=0,
        consumes_general_web_rpm=False,
        persistent_cache_allowed=False,
        rewritten_endpoint=False,
        stripped_fields=(),
        reason="unknown_search_provider",
    )


def select_federated_search_provider(
    query_domain: str,
    query_payload: Mapping[str, Any],
    *,
    zero_card_strict: bool = True,
    has_brave_preactivated_key: bool = False,
    usage_ledger: Optional[Mapping[str, int]] = None,
) -> SearchFederationDecision:
    """Route a search query across the 0-USD federation in strict cost-efficiency order."""
    ledger = dict(usage_ledger or {})
    dom = query_domain.strip().lower()

    candidates: List[Tuple[str, str, bool]] = []
    if dom in ("gov", "government", "regulatory", "public_filing"):
        candidates.append(("firecrawl", "/v2/search/gov", True))
    elif dom in ("scholarly", "research", "biomedical", "arxiv", "pubmed"):
        candidates.append(("firecrawl", "/v2/search/research/papers", True))
    elif dom in ("protein", "proteins", "uniprot"):
        candidates.append(("firecrawl", "/v2/search/research/proteins", True))

    candidates.extend(
        [
            ("brave", "/res/v1/web/search", False),
            ("exa", "/search", False),
            ("tavily", "/search", False),
        ]
    )

    last_rejection: Optional[SearchFederationDecision] = None
    for prov, endpoint, zero_cred in candidates:
        used_key = (
            "firecrawl_gov_daily"
            if endpoint == "/v2/search/gov"
            else "firecrawl_research_daily"
            if endpoint.startswith("/v2/search/research/")
            else prov
        )
        decision = normalize_search_federation_request(
            prov,
            endpoint,
            query_payload,
            zero_card_strict=zero_card_strict,
            zero_cash_strict=True,
            zero_credit_only=zero_cred,
            has_preactivated_key=(has_brave_preactivated_key if prov == "brave" else True),
            monthly_used_units=int(ledger.get(used_key, 0)),
        )
        if decision.admissible:
            return decision
        last_rejection = decision

    assert last_rejection is not None
    return last_rejection


def compute_p95_completion_cap(
    task_profile: str,
    historical_completion_tokens: Optional[Sequence[int]] = None,
    *,
    safety_margin_bps: int = 11_000,
    min_tokens: int = 64,
    model_hard_max_tokens: int = DEFAULT_PROVIDER_FALLBACK_MAX_TOKENS,
) -> int:
    """Compute a tight empirical P95 max_completion_tokens cap with cold-start fallback."""
    hard_cap = max(min_tokens, int(model_hard_max_tokens))
    samples = [max(1, int(x)) for x in (historical_completion_tokens or ()) if int(x) > 0]
    if len(samples) >= 5:
        ordered = sorted(samples)
        idx = min(len(ordered) - 1, max(0, math.ceil(0.95 * len(ordered)) - 1))
        raw_p95 = ordered[idx]
        padded = (raw_p95 * max(10_000, int(safety_margin_bps)) + 9_999) // 10_000
    else:
        padded = TASK_PROFILE_COLD_START_P95_TOKENS.get(task_profile.strip().lower(), 640)
    return max(min_tokens, min(hard_cap, padded))


def evaluate_tpm_admission_and_413_guard(
    prompt_tokens: int,
    task_profile: str = "router_tool",
    historical_completion_tokens: Optional[Sequence[int]] = None,
    *,
    org_tpm_limit: int = GROQ_FREE_DEFAULT_TPM_LIMIT,
    tpm_remaining: Optional[int] = None,
    model_hard_max_tokens: int = DEFAULT_PROVIDER_FALLBACK_MAX_TOKENS,
    default_unbounded_tokens: int = DEFAULT_PROVIDER_FALLBACK_MAX_TOKENS,
) -> P95CompletionBudget:
    """Bound upfront TPM reservation via P95 max_completion_tokens and block HTTP 413 pre-flight."""
    p_tok = max(1, int(prompt_tokens))
    limit = max(1, int(org_tpm_limit))
    rem = limit if tpm_remaining is None else max(0, int(tpm_remaining))

    p95_cap = compute_p95_completion_cap(
        task_profile,
        historical_completion_tokens,
        model_hard_max_tokens=model_hard_max_tokens,
    )
    retry_2x = min(max(64, int(model_hard_max_tokens)), 2 * p95_cap)
    upfront_p95 = p_tok + p95_cap
    upfront_def = p_tok + max(p95_cap, int(default_unbounded_tokens))
    saved = max(0, upfront_def - upfront_p95)

    if upfront_p95 > limit:
        return P95CompletionBudget(
            task_profile=task_profile,
            prompt_tokens=p_tok,
            p95_max_completion_tokens=p95_cap,
            retry_2x_completion_tokens=retry_2x,
            default_unbounded_tokens=int(default_unbounded_tokens),
            upfront_tpm_reserve=upfront_p95,
            default_upfront_tpm_reserve=upfront_def,
            saved_tpm_reserve=saved,
            admissible_within_remaining=False,
            precheck_413_reroute=True,
            reason="precheck_413_org_tpm_limit_exceeded",
        )
    if upfront_p95 > rem:
        return P95CompletionBudget(
            task_profile=task_profile,
            prompt_tokens=p_tok,
            p95_max_completion_tokens=p95_cap,
            retry_2x_completion_tokens=retry_2x,
            default_unbounded_tokens=int(default_unbounded_tokens),
            upfront_tpm_reserve=upfront_p95,
            default_upfront_tpm_reserve=upfront_def,
            saved_tpm_reserve=saved,
            admissible_within_remaining=False,
            precheck_413_reroute=False,
            reason="tpm_window_remaining_insufficient",
        )
    return P95CompletionBudget(
        task_profile=task_profile,
        prompt_tokens=p_tok,
        p95_max_completion_tokens=p95_cap,
        retry_2x_completion_tokens=retry_2x,
        default_unbounded_tokens=int(default_unbounded_tokens),
        upfront_tpm_reserve=upfront_p95,
        default_upfront_tpm_reserve=upfront_def,
        saved_tpm_reserve=saved,
        admissible_within_remaining=True,
        precheck_413_reroute=False,
        reason="ok_p95_tpm_admissible",
    )


class TwoPhaseTpmEscrow:
    """Exact integer two-phase TPM escrow satisfying Lean dse15_escrow_conservation_invariant."""

    def __init__(self, capacity_tokens: int) -> None:
        if capacity_tokens <= 0:
            raise ValueError("capacity_tokens must be positive")
        self.capacity: int = int(capacity_tokens)
        self.settled: int = 0
        self.inflight: int = 0
        self.available: int = int(capacity_tokens)
        self._leases: Dict[str, int] = {}

    def check_invariant(self) -> bool:
        return (self.settled + self.inflight + self.available) == self.capacity

    def reserve(self, request_id: str, p95_reserve_tokens: int) -> bool:
        amt = max(1, int(p95_reserve_tokens))
        if request_id in self._leases or amt > self.available:
            return False
        self._leases[request_id] = amt
        self.inflight += amt
        self.available -= amt
        return True

    def settle(self, request_id: str, actual_total_tokens: int) -> int:
        if request_id not in self._leases:
            raise KeyError(f"unknown lease: {request_id}")
        reserved = self._leases.pop(request_id)
        actual = max(0, int(actual_total_tokens))
        self.inflight -= reserved
        if actual <= reserved:
            refund = reserved - actual
            self.settled += actual
            self.available += refund
            return refund
        overrun = min(self.available, actual - reserved)
        self.settled += reserved + overrun
        self.available -= overrun
        return 0

    def abort(self, request_id: str) -> int:
        if request_id not in self._leases:
            return 0
        reserved = self._leases.pop(request_id)
        self.inflight -= reserved
        self.available += reserved
        return reserved


def compute_ds_entropic_whittle_score(
    arm: DsEntropicArmState,
    prompt_tokens: int,
    *,
    task_profile: str = "router_tool",
    historical_completion_tokens: Optional[Sequence[int]] = None,
    theta_risk: float = 5.0,
    kl_radius_nats: float = 0.12,
    failure_loss_bps: int = 6000,
    tpm_shadow_weight_bps: int = 1800,
) -> DsEntropicArmScore:
    """Evaluate exact Beta-CGF + Donsker-Varadhan KL ambiguity DS-EntropicWhittle index."""
    hard_failures = arm.quota_429_count + arm.server_err_count
    quarantined = arm.consecutive_hard_errors >= 3 or (arm.ok_count == 0 and hard_failures >= 4)

    budget = evaluate_tpm_admission_and_413_guard(
        prompt_tokens,
        task_profile=task_profile,
        historical_completion_tokens=historical_completion_tokens,
        org_tpm_limit=arm.tpm_limit,
        tpm_remaining=arm.tpm_remaining,
        model_hard_max_tokens=arm.model_hard_max_tokens,
    )

    alpha = max(1e-6, float(arm.prior_alpha) + float(arm.ok_count))
    beta = max(
        1e-6,
        float(arm.prior_beta)
        + float(arm.quota_429_count)
        + 0.85 * float(arm.server_err_count)
        + 0.50 * float(arm.timeout_count),
    )
    mean_fail = beta / (alpha + beta)
    posterior_fail_bps = int(round(10_000.0 * mean_fail))

    theta = max(1e-4, float(theta_risk))
    loss_unit = max(0.0, float(failure_loss_bps) / 10_000.0)
    exp_term = math.exp(min(30.0, theta * loss_unit))
    cgf_unit = math.log((alpha + beta * exp_term) / (alpha + beta)) / theta
    entropic_penalty_bps = int(round(10_000.0 * cgf_unit))
    risk_neutral_penalty_bps = int(round(float(failure_loss_bps) * mean_fail))

    kl_penalty_bps = int(round(10_000.0 * (max(0.0, float(kl_radius_nats)) / theta)))
    tpm_ratio = min(2.0, float(budget.upfront_tpm_reserve) / float(max(1, arm.tpm_remaining)))
    shadow_bps = int(round(float(tpm_shadow_weight_bps) * tpm_ratio))

    ds_score = int(arm.base_reward_bps) - entropic_penalty_bps - kl_penalty_bps - shadow_bps
    rn_score = int(arm.base_reward_bps) - risk_neutral_penalty_bps - shadow_bps

    admissible = (not quarantined) and budget.admissible_within_remaining
    if quarantined:
        reason = "quarantined_dead_or_429_saturated_arm"
    elif budget.precheck_413_reroute:
        reason = budget.reason
    elif not budget.admissible_within_remaining:
        reason = budget.reason
    else:
        reason = "ok_admissible"

    return DsEntropicArmScore(
        arm_id=arm.arm_id,
        provider=arm.provider,
        admissible=admissible,
        quarantined=quarantined,
        precheck_413_blocked=budget.precheck_413_reroute,
        p95_max_completion_tokens=budget.p95_max_completion_tokens,
        upfront_tpm_reserve=budget.upfront_tpm_reserve,
        posterior_fail_mean_bps=posterior_fail_bps,
        entropic_penalty_bps=entropic_penalty_bps,
        kl_ambiguity_penalty_bps=kl_penalty_bps,
        tpm_shadow_penalty_bps=shadow_bps,
        ds_entropic_whittle_bps=ds_score,
        risk_neutral_whittle_bps=rn_score,
        reason=reason,
    )


class DsEntropicWhittlePlanner:
    """Rank LLM/search arms by DS-EntropicWhittle index while quarantining dead arms."""

    def __init__(
        self,
        arms: Sequence[DsEntropicArmState],
        *,
        theta_risk: float = 5.0,
        kl_radius_nats: float = 0.12,
    ) -> None:
        self._arms: Dict[str, DsEntropicArmState] = {a.arm_id: a for a in arms}
        self.theta_risk = float(theta_risk)
        self.kl_radius_nats = float(kl_radius_nats)
        self._completion_samples: Dict[str, List[int]] = {}

    def record_completion_tokens(self, task_profile: str, actual_completion_tokens: int) -> None:
        bucket = self._completion_samples.setdefault(task_profile, [])
        bucket.append(max(1, int(actual_completion_tokens)))
        if len(bucket) > 256:
            del bucket[:-256]

    def record_outcome(
        self,
        arm_id: str,
        *,
        ok: bool,
        quota_429: bool = False,
        server_err: bool = False,
        timeout: bool = False,
        tokens_consumed: int = 0,
    ) -> None:
        cur = self._arms.get(arm_id)
        if cur is None:
            return
        new_rem = max(0, cur.tpm_remaining - max(0, int(tokens_consumed)))
        self._arms[arm_id] = DsEntropicArmState(
            arm_id=cur.arm_id,
            provider=cur.provider,
            base_reward_bps=cur.base_reward_bps,
            tpm_limit=cur.tpm_limit,
            tpm_remaining=new_rem,
            model_hard_max_tokens=cur.model_hard_max_tokens,
            ok_count=cur.ok_count + (1 if ok else 0),
            quota_429_count=cur.quota_429_count + (1 if quota_429 else 0),
            server_err_count=cur.server_err_count + (1 if server_err else 0),
            timeout_count=cur.timeout_count + (1 if timeout else 0),
            consecutive_hard_errors=0 if ok else (cur.consecutive_hard_errors + 1),
            prior_alpha=cur.prior_alpha,
            prior_beta=cur.prior_beta,
        )

    def rank_arms(
        self,
        prompt_tokens: int,
        task_profile: str = "router_tool",
    ) -> List[DsEntropicArmScore]:
        hist = self._completion_samples.get(task_profile, ())
        scores = [
            compute_ds_entropic_whittle_score(
                arm,
                prompt_tokens,
                task_profile=task_profile,
                historical_completion_tokens=hist,
                theta_risk=self.theta_risk,
                kl_radius_nats=self.kl_radius_nats,
            )
            for arm in self._arms.values()
        ]
        scores.sort(
            key=lambda s: (
                1 if s.admissible else 0,
                s.ds_entropic_whittle_bps,
                -s.upfront_tpm_reserve,
                s.arm_id,
            ),
            reverse=True,
        )
        return scores


class DsEntropicRouterBridge:
    """Drop-in bridge for dunyalab/tools/ai_router.py and tools/sor.py."""

    def __init__(self, planner: Optional[DsEntropicWhittlePlanner] = None) -> None:
        self.planner = planner or self.from_pg17_48h_baseline()

    @classmethod
    def from_pg17_48h_baseline(cls) -> "DsEntropicRouterBridge":
        """Initialize with verified 48h alplab_runtime.quota_ledger counts (2026-12-05)."""
        arms = (
            DsEntropicArmState(
                arm_id="groq:openai/gpt-oss-120b",
                provider="groq",
                base_reward_bps=9100,
                tpm_limit=8000,
                tpm_remaining=8000,
                model_hard_max_tokens=4096,
                ok_count=66,
                quota_429_count=0,
                server_err_count=0,
            ),
            DsEntropicArmState(
                arm_id="openrouter:google/gemma-4-31b-it:free",
                provider="openrouter",
                base_reward_bps=8950,
                tpm_limit=40000,
                tpm_remaining=40000,
                model_hard_max_tokens=8192,
                ok_count=62,
                quota_429_count=0,
                server_err_count=4,
            ),
            DsEntropicArmState(
                arm_id="groq:qwen/qwen3.8-27b",
                provider="groq",
                base_reward_bps=9050,
                tpm_limit=8000,
                tpm_remaining=8000,
                model_hard_max_tokens=4096,
                ok_count=89,
                quota_429_count=27,
                server_err_count=0,
            ),
            DsEntropicArmState(
                arm_id="sambanova:gpt-oss-120b",
                provider="sambanova",
                base_reward_bps=8800,
                tpm_limit=16000,
                tpm_remaining=16000,
                model_hard_max_tokens=4096,
                ok_count=0,
                quota_429_count=0,
                server_err_count=4,
                consecutive_hard_errors=4,
            ),
            DsEntropicArmState(
                arm_id="cerebras:qwen-3-235b-a22b-instruct-2507",
                provider="cerebras",
                base_reward_bps=9000,
                tpm_limit=60000,
                tpm_remaining=60000,
                model_hard_max_tokens=8192,
                ok_count=12,
                quota_429_count=0,
                server_err_count=0,
            ),
        )
        return cls(DsEntropicWhittlePlanner(arms))

    def prepare_oai_payload_with_p95_cap(
        self,
        payload: Mapping[str, Any],
        prompt_tokens_estimate: int,
        *,
        provider: str = "groq",
        task_profile: str = "synthesis",
        org_tpm_limit: int = GROQ_FREE_DEFAULT_TPM_LIMIT,
    ) -> Tuple[Dict[str, Any], P95CompletionBudget]:
        """Inject tight max_completion_tokens into OpenAI-compatible payload when unset."""
        out = dict(payload)
        budget = evaluate_tpm_admission_and_413_guard(
            prompt_tokens_estimate,
            task_profile=task_profile,
            org_tpm_limit=org_tpm_limit,
        )
        if "max_completion_tokens" not in out and "max_tokens" not in out:
            if provider.strip().lower() in ("groq", "openai", "cerebras", "openrouter", "mistral"):
                out["max_completion_tokens"] = budget.p95_max_completion_tokens
        return out, budget


def run_crn500_ds_entropic_search_federation_ablation(
    num_seeds: int = 500,
    steps_per_seed: int = 60,
) -> Dict[str, Any]:
    """Run paired 500-seed Common Random Numbers (CRN) simulation comparing 3 policies."""
    seeds = max(1, int(num_seeds))
    horizon = max(10, int(steps_per_seed))

    totals = {
        "naive_unbounded": {"429_or_413": 0, "dead_arm_hits": 0, "search_credits_burned": 0, "completed": 0, "net_utility_bps": 0},
        "risk_neutral_p95": {"429_or_413": 0, "dead_arm_hits": 0, "search_credits_burned": 0, "completed": 0, "net_utility_bps": 0},
        "ds_entropic_p95": {"429_or_413": 0, "dead_arm_hits": 0, "search_credits_burned": 0, "completed": 0, "net_utility_bps": 0},
    }
    seed_wins = 0

    domains = ("gov", "scholarly", "general", "protein")
    profiles = ("classification", "router_tool", "json_extract", "synthesis")

    for seed in range(seeds):
        rng = random.Random(20261205 + seed * 977)
        draws = []
        for _ in range(horizon):
            prompt_tok = rng.randint(900, 4800)
            profile = profiles[rng.randrange(len(profiles))]
            true_out = int(max(32, min(3200, rng.lognormvariate(math.log(240.0), 0.55))))
            burst_shock = rng.random() < 0.28
            u_qwen = rng.random()
            u_gptoss = rng.random()
            u_gemma = rng.random()
            dom = domains[rng.randrange(len(domains))]
            draws.append((prompt_tok, profile, true_out, burst_shock, u_qwen, u_gptoss, u_gemma, dom))

        per_policy_net: Dict[str, int] = {}
        for policy in ("naive_unbounded", "risk_neutral_p95", "ds_entropic_p95"):
            tpm_rem = {
                "groq_qwen": 8000,
                "groq_gptoss": 8000,
                "openrouter_gemma": 40000,
                "sambanova_dead": 16000,
            }
            stats = {
                "groq_qwen": [18, 1],
                "groq_gptoss": [10, 1],
                "openrouter_gemma": [12, 1],
                "sambanova_dead": [0, 0],
            }
            consec_err = {
                "groq_qwen": 0,
                "groq_gptoss": 0,
                "openrouter_gemma": 0,
                "sambanova_dead": 0,
            }
            base_u = {
                "sambanova_dead": 9300,
                "groq_qwen": 9160,
                "groq_gptoss": 9100,
                "openrouter_gemma": 8980,
            }
            net_u = 0

            for step_idx, (prompt_tok, profile, true_out, burst_shock, u_qwen, u_gptoss, u_gemma, dom) in enumerate(draws):
                if step_idx % 6 == 0:
                    tpm_rem["groq_qwen"] = 8000
                    tpm_rem["groq_gptoss"] = 8000
                    tpm_rem["openrouter_gemma"] = 40000
                    tpm_rem["sambanova_dead"] = 16000

                if policy == "naive_unbounded":
                    s_cred = 2 if dom in ("scholarly", "general") else 1
                else:
                    dec = select_federated_search_provider(
                        dom,
                        {"query": "benchmark", "auto_parameters": True, "max_age_hours": 24},
                        zero_card_strict=True,
                        has_brave_preactivated_key=False,
                    )
                    s_cred = dec.estimated_credits
                totals[policy]["search_credits_burned"] += s_cred

                p95_cap = compute_p95_completion_cap(profile, model_hard_max_tokens=4096)
                req_cap = 4096 if policy == "naive_unbounded" else p95_cap

                best_arm = "openrouter_gemma"
                best_val = -10**9
                for aid in ("sambanova_dead", "groq_qwen", "groq_gptoss", "openrouter_gemma"):
                    ok_c, err_c = stats[aid]
                    lim = 40000 if aid == "openrouter_gemma" else (16000 if aid == "sambanova_dead" else 8000)
                    if policy == "ds_entropic_p95" and (consec_err[aid] >= 3 or (ok_c == 0 and err_c >= 3)):
                        continue
                    if policy != "naive_unbounded" and (prompt_tok + req_cap) > tpm_rem[aid]:
                        continue
                    if policy != "naive_unbounded" and (prompt_tok + req_cap) > lim:
                        continue

                    a_post = 1.0 + ok_c
                    b_post = 1.0 + err_c
                    p_hat = b_post / (a_post + b_post)
                    if policy == "ds_entropic_p95":
                        theta = 5.0
                        cgf = math.log((a_post + b_post * math.exp(theta * 0.60)) / (a_post + b_post)) / theta
                        shadow = int(1800.0 * (prompt_tok + req_cap) / max(1, tpm_rem[aid]))
                        val = base_u[aid] - int(10_000.0 * cgf) - int(10_000.0 * (0.12 / theta)) - shadow
                    else:
                        val = base_u[aid] - int(6000.0 * p_hat)

                    if val > best_val:
                        best_val = val
                        best_arm = aid

                reserve_tok = prompt_tok + req_cap
                lim_sel = 40000 if best_arm == "openrouter_gemma" else (16000 if best_arm == "sambanova_dead" else 8000)

                if best_arm == "sambanova_dead":
                    totals[policy]["dead_arm_hits"] += 1
                    stats[best_arm][1] += 1
                    consec_err[best_arm] += 1
                    net_u -= 6000
                    continue

                if reserve_tok > lim_sel or reserve_tok > tpm_rem[best_arm]:
                    totals[policy]["429_or_413"] += 1
                    stats[best_arm][1] += 1
                    consec_err[best_arm] += 1
                    net_u -= 6000
                    continue

                exog_fail = False
                if best_arm == "groq_qwen":
                    qwen_hazard = (0.68 if burst_shock else 0.42) if step_idx >= 12 else (0.18 if burst_shock else 0.03)
                    exog_fail = u_qwen < qwen_hazard
                elif best_arm == "groq_gptoss":
                    exog_fail = u_gptoss < (0.06 if burst_shock else 0.015)
                else:
                    exog_fail = u_gemma < 0.03

                if exog_fail:
                    totals[policy]["429_or_413"] += 1
                    stats[best_arm][1] += 1
                    consec_err[best_arm] += 1
                    net_u -= 6000
                else:
                    consec_err[best_arm] = 0
                    actual_out = min(true_out, req_cap)
                    if actual_out < true_out and policy != "naive_unbounded":
                        retry_cap = min(4096, 2 * req_cap)
                        if (prompt_tok + retry_cap) <= tpm_rem[best_arm]:
                            tpm_rem[best_arm] = max(0, tpm_rem[best_arm] - (prompt_tok + min(true_out, retry_cap)))
                        else:
                            totals[policy]["429_or_413"] += 1
                            net_u -= 2500
                            continue
                    else:
                        charged = reserve_tok if policy == "naive_unbounded" else (prompt_tok + actual_out)
                        tpm_rem[best_arm] = max(0, tpm_rem[best_arm] - charged)
                    stats[best_arm][0] += 1
                    totals[policy]["completed"] += 1
                    net_u += base_u[best_arm] - s_cred * 120

            totals[policy]["net_utility_bps"] += net_u
            per_policy_net[policy] = net_u

        if per_policy_net["ds_entropic_p95"] >= per_policy_net["risk_neutral_p95"]:
            seed_wins += 1

    total_calls = seeds * horizon
    naive_429 = totals["naive_unbounded"]["429_or_413"]
    rn_429 = totals["risk_neutral_p95"]["429_or_413"]
    ds_429 = totals["ds_entropic_p95"]["429_or_413"]

    return {
        "seeds": seeds,
        "steps_per_seed": horizon,
        "total_calls_per_policy": total_calls,
        "naive_unbounded_429_or_413_rate_bps": int(round(10_000.0 * naive_429 / total_calls)),
        "risk_neutral_p95_429_or_413_rate_bps": int(round(10_000.0 * rn_429 / total_calls)),
        "ds_entropic_p95_429_or_413_rate_bps": int(round(10_000.0 * ds_429 / total_calls)),
        "429_reduction_vs_naive_bps": int(round(10_000.0 * (naive_429 - ds_429) / max(1, naive_429))),
        "429_reduction_vs_risk_neutral_bps": int(round(10_000.0 * (rn_429 - ds_429) / max(1, rn_429))),
        "ds_vs_risk_neutral_seed_win_rate_bps": int(round(10_000.0 * seed_wins / seeds)),
        "policies": totals,
    }


__all__ = [
    "BRAVE_ANSWERS_RPS",
    "BRAVE_LOCK80_MONTHLY_REQUESTS",
    "BRAVE_SELF_SERVE_MONTHLY_FREE_REQUESTS",
    "BRAVE_WEB_SEARCH_RPS",
    "BRAVE_X402_HOST",
    "BRAVE_X402_MICRO_USD_PER_REQ",
    "DEFAULT_PROVIDER_FALLBACK_MAX_TOKENS",
    "EXA_CONTENTS_PER_VIEW_MICRO_USD",
    "EXA_DEEP_LITE_SEARCH_MICRO_USD",
    "EXA_DEEP_SEARCH_MICRO_USD",
    "EXA_LITE_SEARCH_MICRO_USD",
    "EXA_STARTER_LOCK80_MICRO_USD",
    "EXA_STARTER_MAX_ACTIVE_AGENT_RUNS",
    "EXA_STARTER_MONTHLY_MICRO_USD",
    "FIRECRAWL_V1_SUNSET_EPOCH_UTC",
    "GROQ_FREE_DEFAULT_TPM_LIMIT",
    "TASK_PROFILE_COLD_START_P95_TOKENS",
    "TAVILY_FREE_MONTHLY_CREDITS",
    "TAVILY_LOCK80_MONTHLY_CREDITS",
    "TAVILY_RESEARCH_RPM",
    "TAVILY_SEARCH_RPM",
    "BraveWindowState",
    "DsEntropicArmScore",
    "DsEntropicArmState",
    "DsEntropicRouterBridge",
    "DsEntropicWhittlePlanner",
    "P95CompletionBudget",
    "SearchFederationDecision",
    "TwoPhaseTpmEscrow",
    "compute_ds_entropic_whittle_score",
    "compute_p95_completion_cap",
    "ds_entropic_whittle_search_federation_gate6_bps",
    "evaluate_tpm_admission_and_413_guard",
    "normalize_search_federation_request",
    "parse_brave_multi_window_headers",
    "run_crn500_ds_entropic_search_federation_ablation",
    "select_federated_search_provider",
]
