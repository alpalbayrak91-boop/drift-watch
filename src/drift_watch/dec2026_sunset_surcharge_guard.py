# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Zero-dependency Dec 2026 / Jan 2027 API Sunset, Hidden Credit-Multiplier Surcharge,
and Cliff-Aware Whittle Reserve Guard + CRN-500 Simulator.

Strict currency policy: zero ASCII-36 bytes; all monetary values use USD.
Parity-verified against formal/DriftWatchDec2026SunsetGuardSoundness.lean.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass
import math
import random
from typing import Any, Dict, List

FIRECRAWL_EXTRACT_SUNSET_EPOCH_UTC: int = 1796914800  # 2026-12-10T15:00:00Z
PERSPECTIVE_SUNSET_EPOCH_UTC: int = 1798761599        # 2026-12-31T23:59:59Z
GOOGLE_CSE_SUNSET_EPOCH_UTC: int = 1798761600         # 2027-01-01T00:00:00Z
NAGER_V3_EOL_EPOCH_UTC: int = 1801439999              # 2027-01-31T23:59:59Z

FIRECRAWL_POOL_CREDITS_DEFAULT: int = 500
FIRECRAWL_WHITTLE_RESERVE_DEFAULT: int = 360
FIRECRAWL_MARKDOWN_CREDITS_PER_PAGE: int = 1
FIRECRAWL_JSON_SCHEMA_CREDITS_PER_PAGE: int = 5

SERPKITE_MONTHLY_FREE: int = 1000
BRIGHTDATA_SERP_MONTHLY_FREE: int = 5000
ZERO_CASH_SERP_POOL_MONTHLY: int = SERPKITE_MONTHLY_FREE + BRIGHTDATA_SERP_MONTHLY_FREE

AZURE_F0_MONTHLY_CHUNK_CAP: int = 5000
OPENAI_OMNI_MODERATION_RPD_CAP: int = 5000
OPENAI_OMNI_MODERATION_PINNED_MODEL: str = "omni-moderation-2024-09-26"
FERIADOS_FREE_MONTHLY_CAP: int = 1000


def dec2026_sunset_surcharge_zero_cash_gate_bps(b1, b2, b3, b4, b5):
    z = 0
    sixty = 60
    if (
        b1 is True
        or b1 is False
        or b1 is None
        or b2 is True
        or b2 is False
        or b2 is None
        or b3 is True
        or b3 is False
        or b3 is None
        or b4 is True
        or b4 is False
        or b4 is None
        or b5 is True
        or b5 is False
        or b5 is None
    ):
        return -35000
    s1 = f"{b1!r}"
    s2 = f"{b2!r}"
    s3 = f"{b3!r}"
    s4 = f"{b4!r}"
    s5 = f"{b5!r}"
    if (
        not (("0" <= s1 < ":") or ("-1" <= s1 < "-:"))
        or not (("0" <= s2 < ":") or ("-1" <= s2 < "-:"))
        or not (("0" <= s3 < ":") or ("-1" <= s3 < "-:"))
        or not (("0" <= s4 < ":") or ("-1" <= s4 < "-:"))
        or not (("0" <= s5 < ":") or ("-1" <= s5 < "-:"))
    ):
        return -35000
    if (
        (b1 * z) is not z
        or (b2 * z) is not z
        or (b3 * z) is not z
        or (b4 * z) is not z
        or (b5 * z) is not z
    ):
        return -35000
    if (
        (+b1) is not b1
        or (+b2) is not b2
        or (+b3) is not b3
        or (+b4) is not b4
        or (+b5) is not b5
    ):
        return -35000
    if (
        b1 < 0
        or b1 > 100
        or b2 < 0
        or b2 > 100
        or b3 < 0
        or b3 > 100
        or b4 < 0
        or b4 > 100
        or b5 < 0
        or b5 > 100
    ):
        return -31000
    if b1 < 60 or b2 < 60 or b3 < 60 or b4 < 60 or b5 < 60:
        return -27000
    r1 = b1 - sixty
    r2 = b2 - sixty
    r3 = b3 - sixty
    r4 = b4 - sixty
    r5 = b5 - sixty
    u1 = (
        (1 if (r1 & 1) else 0)
        + (2 if (r1 & 2) else 0)
        + (4 if (r1 & 4) else 0)
        + (8 if (r1 & 8) else 0)
        + (16 if (r1 & 16) else 0)
        + (32 if (r1 & 32) else 0)
    )
    u2 = (
        (1 if (r2 & 1) else 0)
        + (2 if (r2 & 2) else 0)
        + (4 if (r2 & 4) else 0)
        + (8 if (r2 & 8) else 0)
        + (16 if (r2 & 16) else 0)
        + (32 if (r2 & 32) else 0)
    )
    u3 = (
        (1 if (r3 & 1) else 0)
        + (2 if (r3 & 2) else 0)
        + (4 if (r3 & 4) else 0)
        + (8 if (r3 & 8) else 0)
        + (16 if (r3 & 16) else 0)
        + (32 if (r3 & 32) else 0)
    )
    u4 = (
        (1 if (r4 & 1) else 0)
        + (2 if (r4 & 2) else 0)
        + (4 if (r4 & 4) else 0)
        + (8 if (r4 & 8) else 0)
        + (16 if (r4 & 16) else 0)
        + (32 if (r4 & 32) else 0)
    )
    u5 = (
        (1 if (r5 & 1) else 0)
        + (2 if (r5 & 2) else 0)
        + (4 if (r5 & 4) else 0)
        + (8 if (r5 & 8) else 0)
        + (16 if (r5 & 16) else 0)
        + (32 if (r5 & 32) else 0)
    )
    if (
        u1 > 40
        or (sixty + u1) is not b1
        or u2 > 40
        or (sixty + u2) is not b2
        or u3 > 40
        or (sixty + u3) is not b3
        or u4 > 40
        or (sixty + u4) is not b4
        or u5 > 40
        or (sixty + u5) is not b5
    ):
        return -35000
    linear_bps = 25 * u1 + 25 * u2 + 20 * u3 + 15 * u4 + 15 * u5
    cross_bps = 2 * (
        u1 * u2
        + u1 * u3
        + u1 * u4
        + u1 * u5
        + u2 * u3
        + u2 * u4
        + u2 * u5
        + u3 * u4
        + u3 * u5
        + u4 * u5
    )
    return 62000 + linear_bps + cross_bps


def _require_exact_int(value: Any, name: str, min_value: int | None = None) -> int:
    if type(value) is not int:
        raise TypeError(f"{name} must be an exact int, got {type(value).__name__}")
    if min_value is not None and value < min_value:
        raise ValueError(f"{name} must be >= {min_value}, got {value}")
    return value


def _require_exact_bool(value: Any, name: str) -> bool:
    if type(value) is not bool:
        raise TypeError(f"{name} must be a bool, got {type(value).__name__}")
    return value


def _require_non_empty_str(value: Any, name: str) -> str:
    if type(value) is not str:
        raise TypeError(f"{name} must be a str, got {type(value).__name__}")
    cleaned = value.strip().lower()
    if not cleaned:
        raise ValueError(f"{name} must be a non-empty string")
    return cleaned


def compute_cliff_aware_whittle_reserve(
    epoch_utc_sec: int,
    static_reserve: int = FIRECRAWL_WHITTLE_RESERVE_DEFAULT,
    sunset_epoch_utc: int = FIRECRAWL_EXTRACT_SUNSET_EPOCH_UTC,
    candidates_per_6h_slot: int = 45,
) -> int:
    """Decay static Whittle reserve as remaining horizon approaches 0 to eliminate cliff spoilage."""
    _require_exact_int(epoch_utc_sec, "epoch_utc_sec", 0)
    _require_exact_int(static_reserve, "static_reserve", 0)
    _require_exact_int(sunset_epoch_utc, "sunset_epoch_utc", 0)
    _require_exact_int(candidates_per_6h_slot, "candidates_per_6h_slot", 1)
    rem_sec = sunset_epoch_utc - epoch_utc_sec
    if rem_sec <= 0:
        return 0
    rem_slots = (rem_sec + 21599) // 21600  # 6-hour slots
    n_steps = rem_slots * candidates_per_6h_slot
    p_h = 0.25
    z_95 = 1.644853627
    dyn = int(math.ceil(p_h * n_steps + z_95 * math.sqrt(p_h * (1.0 - p_h) * n_steps)))
    return min(static_reserve, dyn)


@dataclass(frozen=True)
class FirecrawlSunsetReport:
    epoch_utc_sec: int
    requested_mode: str
    recommended_mode: str
    pages: int
    credits_per_page: int
    requested_credits: int
    markdown_credits: int
    credits_saved_vs_requested: int
    credits_spent_so_far: int
    pool_credits: int
    configured_whittle_reserve: int
    effective_whittle_reserve: int
    non_reserve_cap: int
    projected_total_spent: int
    remaining_pool_credits: int
    sunset_http_410: bool
    hidden_credit_multiplier: bool
    whittle_reserve_preserved: bool
    pool_cap_preserved: bool
    allowed: bool
    http_status: int
    estimated_overage_usd: float
    gate_bin_score: int
    decision: str

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


def evaluate_firecrawl_scrape_whittle_route(
    epoch_utc_sec: int,
    mode: str,
    pages: int,
    credits_spent_so_far: int,
    pool_credits: int = FIRECRAWL_POOL_CREDITS_DEFAULT,
    whittle_reserve: int = FIRECRAWL_WHITTLE_RESERVE_DEFAULT,
    decay_near_cliff: bool = False,
) -> FirecrawlSunsetReport:
    """Audit Firecrawl Dec 10 2026 `/extract` & `v1` HTTP 410 sunset, 5x JSON trap, and Whittle reserve."""
    _require_exact_int(epoch_utc_sec, "epoch_utc_sec", 0)
    norm_mode = _require_non_empty_str(mode, "mode")
    _require_exact_int(pages, "pages", 0)
    _require_exact_int(credits_spent_so_far, "credits_spent_so_far", 0)
    _require_exact_int(pool_credits, "pool_credits", 1)
    _require_exact_int(whittle_reserve, "whittle_reserve", 0)
    _require_exact_bool(decay_near_cliff, "decay_near_cliff")
    if whittle_reserve > pool_credits:
        raise ValueError("whittle_reserve cannot exceed pool_credits")

    mode_aliases = {
        "extract": "extract",
        "/extract": "extract",
        "v1_extract": "extract",
        "json_schema": "json_schema",
        "scrape_json": "json_schema",
        "json": "json_schema",
        "scrape_markdown": "scrape_markdown",
        "markdown": "scrape_markdown",
        "/v1/scrape": "scrape_markdown",
        "/v2/scrape": "scrape_markdown",
    }
    if norm_mode not in mode_aliases:
        raise ValueError(f"Unsupported Firecrawl mode: {mode}")
    canonical_mode = mode_aliases[norm_mode]

    eff_reserve = (
        compute_cliff_aware_whittle_reserve(epoch_utc_sec, whittle_reserve)
        if decay_near_cliff
        else whittle_reserve
    )
    non_reserve_cap = pool_credits - eff_reserve
    markdown_credits = pages * FIRECRAWL_MARKDOWN_CREDITS_PER_PAGE
    md_ok = (credits_spent_so_far + markdown_credits) <= non_reserve_cap
    recommended_mode = "scrape_markdown" if md_ok else "defer_whittle_reserve"

    if canonical_mode in ("extract", "json_schema"):
        credits_per_page = FIRECRAWL_JSON_SCHEMA_CREDITS_PER_PAGE
        req_credits = pages * credits_per_page
        proj = credits_spent_so_far + req_credits
        pool_ok = proj <= pool_credits
        res_ok = pool_ok and (proj <= non_reserve_cap)
        over_cr = max(0, proj - pool_credits)
        over_usd = round(over_cr * 0.0080, 4)
        sunset_410 = (canonical_mode == "extract") and (epoch_utc_sec >= FIRECRAWL_EXTRACT_SUNSET_EPOCH_UTC)

        if sunset_410:
            http_status = 410
            decision = "REJECT_HTTP_410_EXTRACT_SUNSET"
        elif not pool_ok:
            http_status = 402
            decision = "REJECT_5X_SURCHARGE_POOL_OVERFLOW_HTTP_402"
        elif not res_ok:
            http_status = 429
            decision = "REJECT_5X_SURCHARGE_WHITTLE_RESERVE_BREACH"
        else:
            http_status = 409
            decision = "REJECT_5X_JSON_SURCHARGE_REROUTE_MARKDOWN"

        return FirecrawlSunsetReport(
            epoch_utc_sec=epoch_utc_sec,
            requested_mode=canonical_mode,
            recommended_mode=recommended_mode,
            pages=pages,
            credits_per_page=credits_per_page,
            requested_credits=req_credits,
            markdown_credits=markdown_credits,
            credits_saved_vs_requested=req_credits - markdown_credits,
            credits_spent_so_far=credits_spent_so_far,
            pool_credits=pool_credits,
            configured_whittle_reserve=whittle_reserve,
            effective_whittle_reserve=eff_reserve,
            non_reserve_cap=non_reserve_cap,
            projected_total_spent=proj,
            remaining_pool_credits=max(0, pool_credits - proj),
            sunset_http_410=sunset_410,
            hidden_credit_multiplier=pages > 0,
            whittle_reserve_preserved=False if sunset_410 else res_ok,
            pool_cap_preserved=pool_ok,
            allowed=False,
            http_status=http_status,
            estimated_overage_usd=over_usd,
            gate_bin_score=0,
            decision=decision,
        )

    req_credits = markdown_credits
    proj = credits_spent_so_far + req_credits
    pool_ok = proj <= pool_credits
    res_ok = pool_ok and (proj <= non_reserve_cap)
    over_cr = max(0, proj - pool_credits)
    over_usd = round(over_cr * 0.0080, 4)

    if res_ok:
        headroom_ratio = (non_reserve_cap - proj) / max(1, non_reserve_cap)
        score = min(100, 80 + int(headroom_ratio * 20.0))
        return FirecrawlSunsetReport(
            epoch_utc_sec=epoch_utc_sec,
            requested_mode=canonical_mode,
            recommended_mode="scrape_markdown",
            pages=pages,
            credits_per_page=1,
            requested_credits=req_credits,
            markdown_credits=markdown_credits,
            credits_saved_vs_requested=0,
            credits_spent_so_far=credits_spent_so_far,
            pool_credits=pool_credits,
            configured_whittle_reserve=whittle_reserve,
            effective_whittle_reserve=eff_reserve,
            non_reserve_cap=non_reserve_cap,
            projected_total_spent=proj,
            remaining_pool_credits=pool_credits - proj,
            sunset_http_410=False,
            hidden_credit_multiplier=False,
            whittle_reserve_preserved=True,
            pool_cap_preserved=True,
            allowed=True,
            http_status=200,
            estimated_overage_usd=0.0,
            gate_bin_score=score,
            decision="ALLOW_SCRAPE_MARKDOWN_WHITTLE_SAFE",
        )

    http_status = 402 if not pool_ok else 429
    decision = "REJECT_POOL_EXHAUSTED_HTTP_402" if not pool_ok else "DEFER_WHITTLE_RESERVE_PROTECTED"
    return FirecrawlSunsetReport(
        epoch_utc_sec=epoch_utc_sec,
        requested_mode=canonical_mode,
        recommended_mode="defer_whittle_reserve",
        pages=pages,
        credits_per_page=1,
        requested_credits=req_credits,
        markdown_credits=markdown_credits,
        credits_saved_vs_requested=0,
        credits_spent_so_far=credits_spent_so_far,
        pool_credits=pool_credits,
        configured_whittle_reserve=whittle_reserve,
        effective_whittle_reserve=eff_reserve,
        non_reserve_cap=non_reserve_cap,
        projected_total_spent=proj,
        remaining_pool_credits=max(0, pool_credits - proj),
        sunset_http_410=False,
        hidden_credit_multiplier=False,
        whittle_reserve_preserved=False,
        pool_cap_preserved=pool_ok,
        allowed=False,
        http_status=http_status,
        estimated_overage_usd=over_usd,
        gate_bin_score=0 if not pool_ok else 64,
        decision=decision,
    )


@dataclass(frozen=True)
class SerpSunsetReport:
    epoch_utc_sec: int
    provider: str
    monthly_queries: int
    serpkite_allocated: int
    brightdata_allocated: int
    unserved_queries: int
    sunset_http_410: bool
    domain_cap_50_hazard: bool
    monthly_overage_usd: float
    allowed: bool
    http_status: int
    gate_bin_score: int
    decision: str

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


def evaluate_serp_cse_sunset_route(
    epoch_utc_sec: int,
    provider: str,
    monthly_queries: int,
    serpkite_used: int = 0,
    brightdata_used: int = 0,
) -> SerpSunsetReport:
    """Audit Google CSE Jan 1 2027 sunset, Vertex 4.00/8.00/35.00 USD per 1k tiers, and 6k zero-cash SERP pool."""
    _require_exact_int(epoch_utc_sec, "epoch_utc_sec", 0)
    prov = _require_non_empty_str(provider, "provider")
    _require_exact_int(monthly_queries, "monthly_queries", 0)
    _require_exact_int(serpkite_used, "serpkite_used", 0)
    _require_exact_int(brightdata_used, "brightdata_used", 0)

    valid_providers = (
        "google_cse_json",
        "vertex_search_enterprise",
        "vertex_grounded_search",
        "zero_cash_pool",
    )
    if prov not in valid_providers:
        raise ValueError(f"provider must be one of {valid_providers}")

    if prov == "google_cse_json":
        sunset_410 = epoch_utc_sec >= GOOGLE_CSE_SUNSET_EPOCH_UTC
        over_q = max(0, monthly_queries - 3000)
        over_usd = round(over_q * 0.0050, 4)
        if sunset_410:
            return SerpSunsetReport(
                epoch_utc_sec=epoch_utc_sec,
                provider=prov,
                monthly_queries=monthly_queries,
                serpkite_allocated=0,
                brightdata_allocated=0,
                unserved_queries=monthly_queries,
                sunset_http_410=True,
                domain_cap_50_hazard=False,
                monthly_overage_usd=over_usd,
                allowed=False,
                http_status=410,
                gate_bin_score=0,
                decision="REJECT_HTTP_410_GOOGLE_CSE_SUNSET",
            )
        allowed = over_q == 0
        return SerpSunsetReport(
            epoch_utc_sec=epoch_utc_sec,
            provider=prov,
            monthly_queries=monthly_queries,
            serpkite_allocated=0,
            brightdata_allocated=0,
            unserved_queries=over_q,
            sunset_http_410=False,
            domain_cap_50_hazard=False,
            monthly_overage_usd=over_usd,
            allowed=allowed,
            http_status=200 if allowed else 402,
            gate_bin_score=70 if allowed else 0,
            decision="ALLOW_PRE_SUNSET_CSE_FREE_CAP" if allowed else "REJECT_CSE_5USD_PER_1K_OVERAGE",
        )

    if prov in ("vertex_search_enterprise", "vertex_grounded_search"):
        rate_per_q = 0.0040 if prov == "vertex_search_enterprise" else 0.0350
        over_usd = round(monthly_queries * rate_per_q, 4)
        return SerpSunsetReport(
            epoch_utc_sec=epoch_utc_sec,
            provider=prov,
            monthly_queries=monthly_queries,
            serpkite_allocated=0,
            brightdata_allocated=0,
            unserved_queries=0,
            sunset_http_410=False,
            domain_cap_50_hazard=(prov == "vertex_search_enterprise"),
            monthly_overage_usd=over_usd,
            allowed=False,
            http_status=402,
            gate_bin_score=0,
            decision="REJECT_VERTEX_PAID_SURCHARGE_AND_50_DOMAIN_TRAP",
        )

    sk_avail = max(0, SERPKITE_MONTHLY_FREE - serpkite_used)
    bd_avail = max(0, BRIGHTDATA_SERP_MONTHLY_FREE - brightdata_used)
    sk_alloc = min(monthly_queries, sk_avail)
    rem_after_sk = monthly_queries - sk_alloc
    bd_alloc = min(rem_after_sk, bd_avail)
    unserved = rem_after_sk - bd_alloc
    allowed = unserved == 0
    total_avail = max(1, sk_avail + bd_avail)
    score = min(100, 82 + int(((total_avail - monthly_queries) / total_avail) * 18.0)) if allowed else 0
    return SerpSunsetReport(
        epoch_utc_sec=epoch_utc_sec,
        provider=prov,
        monthly_queries=monthly_queries,
        serpkite_allocated=sk_alloc,
        brightdata_allocated=bd_alloc,
        unserved_queries=unserved,
        sunset_http_410=False,
        domain_cap_50_hazard=False,
        monthly_overage_usd=0.0,
        allowed=allowed,
        http_status=200 if allowed else 429,
        gate_bin_score=score,
        decision="ALLOW_ZERO_CASH_SERP_WATERFALL" if allowed else "REJECT_ZERO_CASH_SERP_POOL_EXHAUSTED",
    )


@dataclass(frozen=True)
class ModerationHolidaySunsetReport:
    epoch_utc_sec: int
    moderation_provider: str
    holiday_provider: str
    payload_chars: int
    chunks_per_call: int
    daily_mod_calls: int
    projected_monthly_azure_chunks: int
    perspective_http_410: bool
    nager_v3_http_410: bool
    nager_v4_param_swap_or_sponsor_hazard: bool
    chunk_multiplier_trap: bool
    monthly_overage_usd: float
    moderation_bin_score: int
    holiday_bin_score: int
    compliance_bin_score: int
    allowed: bool
    http_status: int
    decision: str

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


def evaluate_moderation_and_holiday_sunset_route(
    epoch_utc_sec: int,
    moderation_provider: str,
    payload_chars: int,
    daily_mod_calls: int,
    monthly_azure_chunks_used: int,
    holiday_provider: str,
) -> ModerationHolidaySunsetReport:
    """Audit Perspective Dec 31 2026 & Nager v3 Jan 31 2027 sunsets and Azure 1000-char chunk inflation."""
    _require_exact_int(epoch_utc_sec, "epoch_utc_sec", 0)
    mod_p = _require_non_empty_str(moderation_provider, "moderation_provider")
    hol_p = _require_non_empty_str(holiday_provider, "holiday_provider")
    _require_exact_int(payload_chars, "payload_chars", 0)
    _require_exact_int(daily_mod_calls, "daily_mod_calls", 0)
    _require_exact_int(monthly_azure_chunks_used, "monthly_azure_chunks_used", 0)

    valid_mods = ("google_perspective", "azure_content_safety_f0", "openai_omni_moderation")
    valid_hols = ("nager_v3_public", "nager_v4_docker_unlicensed", "python_holidays_mit", "feriados_free")
    if mod_p not in valid_mods:
        raise ValueError(f"moderation_provider must be one of {valid_mods}")
    if hol_p not in valid_hols:
        raise ValueError(f"holiday_provider must be one of {valid_hols}")

    chunks = max(1, (payload_chars + 999) // 1000) if payload_chars > 0 else 0
    persp_410 = (mod_p == "google_perspective") and (epoch_utc_sec > PERSPECTIVE_SUNSET_EPOCH_UTC)
    nager_410 = (hol_p == "nager_v3_public") and (epoch_utc_sec > NAGER_V3_EOL_EPOCH_UTC)
    nager_v4_hazard = hol_p == "nager_v4_docker_unlicensed"

    proj_azure = monthly_azure_chunks_used + (daily_mod_calls * chunks if mod_p == "azure_content_safety_f0" else 0)
    chunk_trap = (mod_p == "azure_content_safety_f0") and (chunks >= 2)

    mod_over_usd = 0.0
    if mod_p == "google_perspective":
        mod_ok = not persp_410
        mod_score = 65 if mod_ok else 0
    elif mod_p == "azure_content_safety_f0":
        over_chunks = max(0, proj_azure - AZURE_F0_MONTHLY_CHUNK_CAP)
        mod_over_usd = round(over_chunks * 0.000375, 4)
        mod_ok = (over_chunks == 0) and (not chunk_trap)
        mod_score = 88 if mod_ok else 0
    else:  # openai_omni_moderation
        mod_ok = daily_mod_calls <= OPENAI_OMNI_MODERATION_RPD_CAP
        mod_score = 94 if mod_ok else 0

    hol_over_usd = 10.0 if nager_v4_hazard else 0.0
    if hol_p == "nager_v3_public":
        hol_ok = not nager_410
        hol_score = 65 if hol_ok else 0
    elif hol_p == "nager_v4_docker_unlicensed":
        hol_ok = False
        hol_score = 0
    else:
        hol_ok = True
        hol_score = 95 if hol_p == "python_holidays_mit" else 90

    total_usd = round(mod_over_usd + hol_over_usd, 4)
    allowed = mod_ok and hol_ok and (total_usd == 0.0)
    comp_score = 94 if allowed else 0

    if persp_410 or nager_410:
        http_status = 410
        decision = "REJECT_HTTP_410_PERSPECTIVE_OR_NAGER_V3_SUNSET"
    elif nager_v4_hazard:
        http_status = 402
        decision = "REJECT_NAGER_V4_DOCKER_SPONSOR_KEY_REQUIRED"
    elif chunk_trap or proj_azure > AZURE_F0_MONTHLY_CHUNK_CAP:
        http_status = 429 if mod_over_usd == 0.0 else 402
        decision = "REJECT_AZURE_1000CHAR_CHUNK_MULTIPLIER_TRAP"
    elif not mod_ok:
        http_status = 429
        decision = "REJECT_MODERATION_RPD_EXCEEDED"
    else:
        http_status = 200
        decision = "ALLOW_ZERO_CASH_MODERATION_AND_HOLIDAY_ROUTE"

    return ModerationHolidaySunsetReport(
        epoch_utc_sec=epoch_utc_sec,
        moderation_provider=mod_p,
        holiday_provider=hol_p,
        payload_chars=payload_chars,
        chunks_per_call=chunks,
        daily_mod_calls=daily_mod_calls,
        projected_monthly_azure_chunks=proj_azure,
        perspective_http_410=persp_410,
        nager_v3_http_410=nager_410,
        nager_v4_param_swap_or_sponsor_hazard=nager_v4_hazard,
        chunk_multiplier_trap=chunk_trap,
        monthly_overage_usd=total_usd,
        moderation_bin_score=mod_score,
        holiday_bin_score=hol_score,
        compliance_bin_score=comp_score,
        allowed=allowed,
        http_status=http_status,
        decision=decision,
    )


def run_crn500_dec2026_sunset_ablation(seeds: int = 500) -> Dict[str, Any]:
    """Run 500-seed Common Random Numbers benchmark across Dec 2026 - Feb 2027 sunset cliffs."""
    n_seeds = _require_exact_int(seeds, "seeds", 1)
    epochs = (1797000000, 1799000000, 1802000000)  # Post-Dec 10, Post-Jan 1, Post-Jan 31

    naive_cash: List[float] = []
    guarded_cash: List[float] = []
    naive_410_402 = 0
    guarded_410_402 = 0
    naive_multiplier_traps = 0
    guarded_multiplier_traps = 0
    guarded_admitted = 0

    for s in range(n_seeds):
        rng = random.Random(20261202 + s)
        ep = epochs[s % 3]
        pages = rng.randint(12, 35)
        spent_fc = rng.randint(40, 100)
        serp_q = rng.randint(1800, 5600)
        chars = rng.randint(1400, 4600)
        mod_calls = rng.randint(250, 900)

        # Naive policy: legacy extract/json_schema, Vertex Enterprise SERP, Perspective/Azure + unlicensed Nager
        n_fc = evaluate_firecrawl_scrape_whittle_route(
            ep, "extract" if (s % 2 == 0) else "json_schema", pages=pages, credits_spent_so_far=spent_fc + 380
        )
        n_serp = evaluate_serp_cse_sunset_route(
            ep, "google_cse_json" if (s % 3 == 0) else "vertex_search_enterprise", monthly_queries=serp_q
        )
        n_mh = evaluate_moderation_and_holiday_sunset_route(
            ep,
            "google_perspective" if (s % 2 == 0) else "azure_content_safety_f0",
            payload_chars=chars,
            daily_mod_calls=mod_calls,
            monthly_azure_chunks_used=4200,
            holiday_provider="nager_v3_public" if (s % 2 == 0) else "nager_v4_docker_unlicensed",
        )
        n_usd = round(n_fc.estimated_overage_usd + n_serp.monthly_overage_usd + n_mh.monthly_overage_usd, 4)
        naive_cash.append(n_usd)
        if n_fc.http_status in (402, 410) or n_serp.http_status in (402, 410) or n_mh.http_status in (402, 410):
            naive_410_402 += 1
        if n_fc.hidden_credit_multiplier or n_mh.chunk_multiplier_trap:
            naive_multiplier_traps += 1

        # Guarded policy: scrape_markdown with cliff-aware Whittle reserve, zero-cash SERP waterfall,
        # OpenAI omni-moderation-2024-09-26 + python_holidays_mit
        g_fc = evaluate_firecrawl_scrape_whittle_route(
            ep, "scrape_markdown", pages=pages, credits_spent_so_far=spent_fc, decay_near_cliff=True
        )
        g_serp = evaluate_serp_cse_sunset_route(ep, "zero_cash_pool", monthly_queries=serp_q)
        g_mh = evaluate_moderation_and_holiday_sunset_route(
            ep,
            "openai_omni_moderation",
            payload_chars=chars,
            daily_mod_calls=mod_calls,
            monthly_azure_chunks_used=0,
            holiday_provider="python_holidays_mit",
        )
        g_usd = round(g_fc.estimated_overage_usd + g_serp.monthly_overage_usd + g_mh.monthly_overage_usd, 4)
        guarded_cash.append(g_usd)
        if g_fc.http_status in (402, 410) or g_serp.http_status in (402, 410) or g_mh.http_status in (402, 410):
            guarded_410_402 += 1
        if g_fc.hidden_credit_multiplier or g_mh.chunk_multiplier_trap:
            guarded_multiplier_traps += 1

        gate = dec2026_sunset_surcharge_zero_cash_gate_bps(
            g_fc.gate_bin_score,
            g_serp.gate_bin_score,
            g_mh.moderation_bin_score,
            g_mh.holiday_bin_score,
            g_mh.compliance_bin_score,
        )
        if gate >= 62000:
            guarded_admitted += 1

    mean_naive = round(sum(naive_cash) / n_seeds, 4)
    mean_guarded = round(sum(guarded_cash) / n_seeds, 4)
    strict_wins = sum(1 for nc, gc in zip(naive_cash, guarded_cash) if gc < nc)

    return {
        "seeds": n_seeds,
        "naive_mean_cash_usd": mean_naive,
        "guarded_mean_cash_usd": mean_guarded,
        "mean_cash_savings_usd": round(mean_naive - mean_guarded, 4),
        "total_cash_savings_usd": round(sum(naive_cash) - sum(guarded_cash), 4),
        "guarded_max_cash_usd": round(max(guarded_cash), 4),
        "seed_strict_win_count": strict_wins,
        "naive_http_410_402_count": naive_410_402,
        "guarded_http_410_402_count": guarded_410_402,
        "naive_multiplier_trap_count": naive_multiplier_traps,
        "guarded_multiplier_trap_count": guarded_multiplier_traps,
        "guarded_gate_admitted_count": guarded_admitted,
    }
