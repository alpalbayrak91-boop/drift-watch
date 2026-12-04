# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Firecrawl v2 Lock-80, Bright Data 6-Product Shared Pool, SERP Fallback,
and Meta WhatsApp Oct-2026 Non-Template / Business Agent Billing Guard.

Dependencies: Python standard library only.
Currency rule: USD / micro-USD only; zero ASCII-36 characters.
"""

from __future__ import annotations

from dataclasses import dataclass
import random
from typing import Dict, Mapping, Optional, Sequence, Tuple
from urllib.parse import urlsplit

FIRECRAWL_V1_SUNSET_EPOCH_UTC: int = 1796914800  # 2026-12-10T15:00:00Z
GOOGLE_CSE_SHUTDOWN_EPOCH_UTC: int = 1798761600  # 2027-01-01T00:00:00Z
WHATSAPP_OCT2026_SERVICE_BILLING_EPOCH_UTC: int = 1790812800  # 2026-10-01T00:00:00Z
WHATSAPP_BUSINESS_AGENT_TOKEN_EPOCH_UTC: int = 1785542400  # 2026-08-01T00:00:00Z

FIRECRAWL_FREE_MONTHLY_CREDITS: int = 1000
FIRECRAWL_LOCK80_CREDITS: int = 800
FIRECRAWL_BASE_RESERVE_CREDITS: int = 360
FIRECRAWL_TAPER_SLICES: int = 24  # 24 * 6h = 144h taper window
FIRECRAWL_AGENT_PROTOCOL_MAX_CREDITS: int = 2500
FIRECRAWL_AGENT_FREE_DAILY_RUNS: int = 5

BRIGHTDATA_SHARED_FREE_CREDITS: int = 5000
BRIGHTDATA_SHARED_LOCK80_CREDITS: int = 4000
BRIGHTDATA_BROWSER_CREDITS_PER_MB: int = 5

WHATSAPP_LEGACY_FREE_SERVICE_MONTHLY: int = 1000
WHATSAPP_LEGACY_LOCK80_CAP: int = 800
WHATSAPP_BUSINESS_AGENT_MICRO_USD_PER_TOKEN: int = 2  # 2.00 USD / 1M (input + output) tokens

WHATSAPP_SERVICE_UTILITY_MICRO_USD: Dict[str, int] = {
    "US_CA": 3400,
    "UAE": 15700,
    "DEFAULT": 8500,
}
WHATSAPP_MARKETING_MICRO_USD: Dict[str, int] = {
    "US_CA": 25000,
    "UAE": 49900,
    "DEFAULT": 38000,
}


def _require_strict_nonneg_int(val: object, name: str) -> int:
    if type(val) is not int:
        raise TypeError(f"{name} must be strict int, got {type(val).__name__}")
    if val < 0:
        raise ValueError(f"{name} must be >= 0, got {val}")
    return val


def _require_strict_pos_int(val: object, name: str) -> int:
    v = _require_strict_nonneg_int(val, name)
    if v <= 0:
        raise ValueError(f"{name} must be >= 1, got {v}")
    return v


@dataclass(frozen=True)
class SerpFallbackTierSpec:
    name: str
    monthly_free_units: int
    lock80_cap: int
    payg_micro_usd_per_req: int
    shared_account_pool: bool
    no_card_required: bool


REPAIRED_SERP_FALLBACK_CHAIN: Tuple[SerpFallbackTierSpec, ...] = (
    SerpFallbackTierSpec(
        name="brightdata_shared",
        monthly_free_units=5000,
        lock80_cap=4000,
        payg_micro_usd_per_req=1500,  # 1.50 USD / 1K
        shared_account_pool=True,
        no_card_required=True,
    ),
    SerpFallbackTierSpec(
        name="decodo_serp",
        monthly_free_units=5000,
        lock80_cap=4000,
        payg_micro_usd_per_req=750,  # 0.75 USD / 1K (/search)
        shared_account_pool=False,
        no_card_required=True,
    ),
    SerpFallbackTierSpec(
        name="exa_search",
        monthly_free_units=2500,
        lock80_cap=2000,
        payg_micro_usd_per_req=4000,  # 4.00 USD / 1K
        shared_account_pool=False,
        no_card_required=True,
    ),
    SerpFallbackTierSpec(
        name="serper_dev",
        monthly_free_units=2500,
        lock80_cap=2000,
        payg_micro_usd_per_req=1000,  # 1.00 USD / 1K
        shared_account_pool=False,
        no_card_required=True,
    ),
    SerpFallbackTierSpec(
        name="apify_serp",
        monthly_free_units=1111,  # 5.00 USD / 0.0045 USD per result page
        lock80_cap=888,
        payg_micro_usd_per_req=4500,  # 4.50 USD / 1K
        shared_account_pool=True,
        no_card_required=True,
    ),
)


@dataclass(frozen=True)
class FirecrawlV2Decision:
    allowed: bool
    endpoint: str
    reason_code: str
    billed_credits: int
    dynamic_reserve_credits: int
    usable_above_reserve: int


@dataclass(frozen=True)
class WhatsAppOct2026Decision:
    route: str
    reason_code: str
    billable_messages: int
    billable_tokens: int
    estimated_cost_micro_usd: int


def firecrawl_v2_serp_wa_zero_cash_gate_bps(b1, b2, b3, b4, b5):
    """Pure-AST 5-slot supermodular health gate.

    Satisfies __code__.co_names == () with zero Call/Attribute/Subscript/FloorDiv/Loop nodes.
    Error codes:
      -35000: non-int type (bool, None, float, IntEnum, int subclass, spoof object)
      -31000: out-of-domain input outside [0, 100]
      -27000: below Lock-80 safety floor (< 60)
    Valid active range [60..100]^5 maps strictly monotonically and supermodularly into [62000..98000] bps.
    """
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
    linear_bps = 24 * u1 + 22 * u2 + 18 * u3 + 20 * u4 + 16 * u5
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


def compute_dynamic_firecrawl_reserve(
    t_rem_slices: int,
    taper_slices: int = FIRECRAWL_TAPER_SLICES,
    base_reserve: int = FIRECRAWL_BASE_RESERVE_CREDITS,
) -> int:
    """Exact integer ceiling dynamic Whittle reserve ensuring R*(0) == 0."""
    if type(t_rem_slices) is not int or type(taper_slices) is not int or type(base_reserve) is not int:
        raise TypeError("reserve inputs must be strict int")
    if base_reserve < 0:
        raise ValueError("base_reserve must be >= 0")
    if t_rem_slices <= 0:
        return 0
    if taper_slices <= 0 or t_rem_slices >= taper_slices:
        return base_reserve
    return (base_reserve * t_rem_slices + taper_slices - 1) // taper_slices


def normalize_firecrawl_endpoint_path(endpoint: str) -> str:
    """Normalizes raw paths, full HTTPS URLs, and symbolic ep://firecrawl/... URIs.

    Enforces RFC 3986 strict host validation (rejecting suffix spoofing such as
    evilfirecrawl.dev, userinfo @ injection, and unsupported URI schemes while
    preserving explicit ports such as api.firecrawl.dev:443).
    """
    if not isinstance(endpoint, str):
        raise TypeError("endpoint must be str")
    raw_trimmed = endpoint.strip()
    if not raw_trimmed or any(ch.isspace() for ch in raw_trimmed):
        return ""
    raw = raw_trimmed.lower()
    if "://" in raw:
        try:
            parsed = urlsplit(raw_trimmed)
        except ValueError:
            return ""
        if parsed.scheme.lower() not in ("http", "https", "ep"):
            return ""
        if parsed.username is not None or parsed.password is not None or "@" in (parsed.netloc or ""):
            return ""
        host = (parsed.hostname or "").strip().lower().rstrip(".")
        if not host or (host not in ("firecrawl", "firecrawl.dev") and not host.endswith(".firecrawl.dev")):
            return ""
        path = (parsed.path or "").lower().rstrip("/") or "/"
        return path
    if raw.startswith("api.firecrawl.dev/"):
        path = "/" + raw.split("/", 1)[1]
        return path.split("?", 1)[0].rstrip("/") or "/"
    return raw.split("?", 1)[0].rstrip("/") or raw


def validate_firecrawl_v2_payload(
    endpoint: str,
    formats: Optional[Sequence[object]] = None,
    has_legacy_json_options: bool = False,
) -> Tuple[bool, str, int]:
    """Validates Firecrawl v2 endpoint & JSON schema format; returns (ok, code, json_addons)."""
    if not isinstance(endpoint, str):
        raise TypeError("endpoint must be str")
    if type(has_legacy_json_options) is not bool:
        raise TypeError("has_legacy_json_options must be bool")
    norm = normalize_firecrawl_endpoint_path(endpoint)
    if norm == "/v1" or norm.startswith("/v1/") or norm in ("/extract", "/v2/extract", "/tools/extract") or norm.startswith("/v2/extract/") or norm.startswith("/extract/"):
        return False, "BLOCKED_V1_SUNSET_20261210", 0
    allowed = {"/v2/scrape", "/v2/search", "/v2/crawl", "/v2/agent", "/v2/interact", "/v2/map", "/v2/batch/scrape"}
    if norm not in allowed:
        return False, "UNSUPPORTED_FIRECRAWL_ENDPOINT", 0
    if has_legacy_json_options:
        return False, "BLOCKED_LEGACY_V1_JSON_OPTIONS", 0
    json_addons = 0
    if formats is not None:
        for item in formats:
            if item == "extract" or item == "json":
                return False, "BLOCKED_BARE_JSON_FORMAT_USE_V2_OBJECT", 0
            if isinstance(item, Mapping):
                fmt_type = item.get("type")
                if fmt_type == "json":
                    if "schema" not in item and "prompt" not in item:
                        return False, "BLOCKED_V2_JSON_MISSING_SCHEMA_OR_PROMPT", 0
                    json_addons += 1
    return True, "OK_V2", json_addons


def evaluate_firecrawl_v2_call(
    endpoint: str,
    used_credits: int,
    t_rem_slices: int,
    pages_or_results: int = 1,
    formats: Optional[Sequence[object]] = None,
    extra_addons: int = 0,
    alexandria_index_hit: bool = False,
    zdr_enabled: bool = False,
    interact_minutes: int = 1,
    thread_id: Optional[str] = None,
    agent_max_credits: Optional[int] = None,
    agent_daily_runs_used: Optional[int] = None,
    partial_schema_valid: bool = True,
    has_legacy_json_options: bool = False,
) -> FirecrawlV2Decision:
    """Evaluates Firecrawl v2 request across v2 endpoints with Lock-80, Alexandria & maxCredits<=2500."""
    used = _require_strict_nonneg_int(used_credits, "used_credits")
    if type(t_rem_slices) is not int:
        raise TypeError("t_rem_slices must be strict int")
    units = _require_strict_pos_int(pages_or_results, "pages_or_results")
    addons_extra = _require_strict_nonneg_int(extra_addons, "extra_addons")
    mins = _require_strict_pos_int(interact_minutes, "interact_minutes")
    if (
        type(alexandria_index_hit) is not bool
        or type(zdr_enabled) is not bool
        or type(partial_schema_valid) is not bool
    ):
        raise TypeError("boolean flags must be strict bool")
    if agent_daily_runs_used is not None:
        _require_strict_nonneg_int(agent_daily_runs_used, "agent_daily_runs_used")

    dyn_res = compute_dynamic_firecrawl_reserve(t_rem_slices)
    lock80_rem = max(0, FIRECRAWL_LOCK80_CREDITS - used)
    usable = max(0, lock80_rem - dyn_res)

    ok, code, json_addons = validate_firecrawl_v2_payload(
        endpoint=endpoint,
        formats=formats,
        has_legacy_json_options=has_legacy_json_options,
    )
    norm = normalize_firecrawl_endpoint_path(endpoint)
    if not ok:
        return FirecrawlV2Decision(False, norm, code, 0, dyn_res, usable)

    if norm in ("/v2/scrape", "/v2/crawl", "/v2/batch/scrape"):
        if alexandria_index_hit:
            cost = 0
        else:
            cost = units * (1 + 4 * (json_addons + addons_extra))
    elif norm == "/v2/map":
        cost = 1
    elif norm == "/v2/search":
        cost = 2 * ((units + 9) // 10)
    elif norm == "/v2/interact":
        cost = mins * (2 + (2 if zdr_enabled else 0))
    elif norm == "/v2/agent":
        if not partial_schema_valid:
            return FirecrawlV2Decision(
                False, norm, "BLOCKED_AGENT_PARTIAL_SCHEMA_INVALID", 0, dyn_res, usable
            )
        if agent_max_credits is None:
            if thread_id is not None:
                return FirecrawlV2Decision(
                    False, norm, "BLOCKED_AGENT_THREAD_MISSING_MAX_CREDITS", 0, dyn_res, usable
                )
            return FirecrawlV2Decision(
                False, norm, "BLOCKED_AGENT_MISSING_MAX_CREDITS", 0, dyn_res, usable
            )
        cap = _require_strict_pos_int(agent_max_credits, "agent_max_credits")
        if cap > FIRECRAWL_AGENT_PROTOCOL_MAX_CREDITS:
            return FirecrawlV2Decision(
                False, norm, "BLOCKED_AGENT_EXCEEDS_2500_PROTOCOL_MAX", 0, dyn_res, usable
            )
        if agent_daily_runs_used is not None and agent_daily_runs_used < FIRECRAWL_AGENT_FREE_DAILY_RUNS:
            return FirecrawlV2Decision(True, norm, "OK_V2_FREE_DAILY_AGENT_RUN", 0, dyn_res, usable)
        cost = cap
    else:
        return FirecrawlV2Decision(False, norm, "UNSUPPORTED_FIRECRAWL_ENDPOINT", 0, dyn_res, usable)

    if cost > usable:
        return FirecrawlV2Decision(
            False, norm, "DEFERRED_LOCK80_DYNAMIC_RESERVE", cost, dyn_res, usable
        )
    return FirecrawlV2Decision(True, norm, "OK_V2_APPROVED", cost, dyn_res, usable - cost)


def compute_brightdata_shared_pool_credits(
    serp_requests: int = 0,
    unlocker_requests: int = 0,
    scraper_records: int = 0,
    studio_page_loads: int = 0,
    mcp_server_calls: int = 0,
    browser_traffic_mb: int = 0,
) -> int:
    """Computes Bright Data single shared 5,000-credit account pool across all 6 consumers."""
    s = _require_strict_nonneg_int(serp_requests, "serp_requests")
    u = _require_strict_nonneg_int(unlocker_requests, "unlocker_requests")
    r = _require_strict_nonneg_int(scraper_records, "scraper_records")
    p = _require_strict_nonneg_int(studio_page_loads, "studio_page_loads")
    m = _require_strict_nonneg_int(mcp_server_calls, "mcp_server_calls")
    b = _require_strict_nonneg_int(browser_traffic_mb, "browser_traffic_mb")
    return s + u + r + p + m + BRIGHTDATA_BROWSER_CREDITS_PER_MB * b


def select_repaired_serp_provider(
    brightdata_shared_credits_used: int,
    fallback_usage: Mapping[str, int],
    now_epoch_utc: int,
    requested_queries: int = 1,
    allow_google_cse_pre_sunset: bool = False,
    google_cse_used: int = 0,
) -> Tuple[str, str, int]:
    """Selects zero-overage SERP provider using Bright Data shared pool & Apify 888 Lock-80 cap."""
    bd_used = _require_strict_nonneg_int(brightdata_shared_credits_used, "brightdata_shared_credits_used")
    now_ep = _require_strict_nonneg_int(now_epoch_utc, "now_epoch_utc")
    req_q = _require_strict_pos_int(requested_queries, "requested_queries")
    cse_used = _require_strict_nonneg_int(google_cse_used, "google_cse_used")
    if type(allow_google_cse_pre_sunset) is not bool:
        raise TypeError("allow_google_cse_pre_sunset must be bool")

    if allow_google_cse_pre_sunset and now_ep < GOOGLE_CSE_SHUTDOWN_EPOCH_UTC:
        if cse_used + req_q <= 2400:  # 80% of 30-day 3,000 free pool (100/day)
            return "google_cse_legacy", "OK_PRE_2027_SUNSET", 0

    for spec in REPAIRED_SERP_FALLBACK_CHAIN:
        if spec.name == "brightdata_shared":
            used = bd_used
        else:
            raw_u = fallback_usage.get(spec.name, 0)
            used = _require_strict_nonneg_int(raw_u, f"fallback_usage[{spec.name}]")
        if used + req_q <= spec.lock80_cap:
            return spec.name, f"LOCK80_OK_{used + req_q}_OF_{spec.monthly_free_units}", 0

    return "EXHAUSTED_DEFER", "ALL_SERP_LOCK80_POOLS_FULL", 0


def evaluate_whatsapp_oct2026_route(
    now_epoch_utc: int,
    used_service_msgs: int,
    recipients: int = 1,
    has_payment_method: bool = False,
    is_utility_in_csw: bool = False,
    is_template_message: bool = False,
    is_free_entry_point_72h: bool = False,
    is_business_agent: bool = False,
    agent_input_tokens: int = 0,
    agent_output_tokens: int = 0,
    market: str = "US_CA",
    zero_cash_strict: bool = True,
) -> WhatsAppOct2026Decision:
    """Enforces Meta WhatsApp Oct 1, 2026 non-template billing & Aug 1, 2026 Business Agent token rules."""
    now_ep = _require_strict_nonneg_int(now_epoch_utc, "now_epoch_utc")
    used = _require_strict_nonneg_int(used_service_msgs, "used_service_msgs")
    recips = _require_strict_pos_int(recipients, "recipients")
    in_tok = _require_strict_nonneg_int(agent_input_tokens, "agent_input_tokens")
    out_tok = _require_strict_nonneg_int(agent_output_tokens, "agent_output_tokens")
    for flag_name, flag_val in (
        ("has_payment_method", has_payment_method),
        ("is_utility_in_csw", is_utility_in_csw),
        ("is_template_message", is_template_message),
        ("is_free_entry_point_72h", is_free_entry_point_72h),
        ("is_business_agent", is_business_agent),
        ("zero_cash_strict", zero_cash_strict),
    ):
        if type(flag_val) is not bool:
            raise TypeError(f"{flag_name} must be strict bool")

    unit_rate = WHATSAPP_SERVICE_UTILITY_MICRO_USD.get(
        market, WHATSAPP_SERVICE_UTILITY_MICRO_USD["DEFAULT"]
    )

    if is_business_agent and now_ep >= WHATSAPP_BUSINESS_AGENT_TOKEN_EPOCH_UTC:
        total_tokens = (in_tok + out_tok) * recips
        token_cost_micro_usd = total_tokens * WHATSAPP_BUSINESS_AGENT_MICRO_USD_PER_TOKEN
        if not has_payment_method:
            return WhatsAppOct2026Decision(
                "fallback_email_or_push",
                "BLOCKED_BUSINESS_AGENT_NO_PAYMENT_METHOD",
                0,
                0,
                0,
            )
        if zero_cash_strict and token_cost_micro_usd > 0:
            return WhatsAppOct2026Decision(
                "fallback_email_or_push",
                "DEFERRED_ZERO_CASH_BUSINESS_AGENT_TOKENS",
                0,
                total_tokens,
                token_cost_micro_usd,
            )
        return WhatsAppOct2026Decision(
            "whatsapp_paid_business_agent",
            "OK_PAID_BUSINESS_AGENT_TOKENS",
            recips,
            total_tokens,
            token_cost_micro_usd,
        )

    if now_ep >= WHATSAPP_OCT2026_SERVICE_BILLING_EPOCH_UTC and not has_payment_method:
        return WhatsAppOct2026Decision(
            "fallback_email_or_push",
            "BLOCKED_NO_PAYMENT_METHOD_OCT2026_HARD_STOP",
            0,
            0,
            0,
        )

    if is_free_entry_point_72h:
        return WhatsAppOct2026Decision(
            "whatsapp_free_entry_point_72h",
            "OK_FREE_ENTRY_POINT_72H",
            0,
            0,
            0,
        )

    if now_ep >= WHATSAPP_OCT2026_SERVICE_BILLING_EPOCH_UTC or is_template_message or is_utility_in_csw:
        msg_cost_micro_usd = recips * unit_rate
        if zero_cash_strict:
            return WhatsAppOct2026Decision(
                "fallback_email_or_push",
                "DEFERRED_ZERO_CASH_PER_MESSAGE_CHARGE",
                0,
                0,
                0,
            )
        return WhatsAppOct2026Decision(
            "whatsapp_paid_per_message",
            "OK_PAID_PER_MESSAGE_OCT2026",
            recips,
            0,
            msg_cost_micro_usd,
        )

    projected = used + recips
    if projected <= WHATSAPP_LEGACY_LOCK80_CAP:
        return WhatsAppOct2026Decision(
            "whatsapp_legacy_free_service",
            "OK_PRE_OCT2026_LOCK80",
            0,
            0,
            0,
        )
    return WhatsAppOct2026Decision(
        "fallback_email_or_push",
        "DEFERRED_PRE_OCT2026_LOCK80_EXCEEDED",
        0,
        0,
        0,
    )


def run_crn500_firecrawl_serp_wa_ablation(seeds: int = 500) -> Dict[str, object]:
    """500-seed Common Random Numbers ablation comparing naive IS-BLG-1679A5C7 vs repaired guard."""
    n_seeds = _require_strict_pos_int(seeds, "seeds")
    naive_wa_undelivered = 0
    repaired_wa_undelivered = 0
    naive_bd_suspensions = 0
    repaired_bd_suspensions = 0
    naive_apify_overages = 0
    repaired_apify_overages = 0
    static_fc_spoilage_credits = 0
    dynamic_fc_spoilage_credits = 0

    post_oct_epoch = 1796256000  # Dec 2026

    for i in range(n_seeds):
        rng = random.Random(20261203 + i)
        wa_used = rng.randint(0, 750)
        wa_recips = rng.randint(1, 30)
        has_card = rng.random() < 0.25
        if not has_card and (wa_used + wa_recips) <= 800:
            naive_wa_undelivered += wa_recips
        wa_dec = evaluate_whatsapp_oct2026_route(
            now_epoch_utc=post_oct_epoch,
            used_service_msgs=wa_used,
            recipients=wa_recips,
            has_payment_method=has_card,
            zero_cash_strict=True,
        )
        if not has_card and wa_dec.route.startswith("whatsapp_"):
            repaired_wa_undelivered += wa_recips

        bd_serp = rng.randint(2200, 3950)
        bd_unlocker = rng.randint(100, 600)
        bd_browser_mb = rng.randint(80, 320)
        req_q = rng.randint(10, 40)
        shared_used = compute_brightdata_shared_pool_credits(
            serp_requests=bd_serp,
            unlocker_requests=bd_unlocker,
            browser_traffic_mb=bd_browser_mb,
        )
        if bd_serp < 4000 and (shared_used + req_q) > BRIGHTDATA_SHARED_FREE_CREDITS:
            naive_bd_suspensions += 1
        prov, _, _ = select_repaired_serp_provider(
            brightdata_shared_credits_used=shared_used,
            fallback_usage={"apify_serp": rng.randint(890, 1180)},
            now_epoch_utc=post_oct_epoch,
            requested_queries=req_q,
        )
        if prov == "brightdata_shared" and (shared_used + req_q) > BRIGHTDATA_SHARED_FREE_CREDITS:
            repaired_bd_suspensions += 1

        apify_used = rng.randint(890, 1180)
        if apify_used + req_q <= 1200 and (apify_used + req_q) > 1111:
            naive_apify_overages += 1
        prov_apify, _, _ = select_repaired_serp_provider(
            brightdata_shared_credits_used=4500,
            fallback_usage={
                "decodo_serp": 4000,
                "exa_search": 2000,
                "serper_dev": 2000,
                "apify_serp": apify_used,
            },
            now_epoch_utc=post_oct_epoch,
            requested_queries=req_q,
        )
        if prov_apify == "apify_serp" and (apify_used + req_q) > 1111:
            repaired_apify_overages += 1

        t_rem = rng.randint(0, 4)
        avail = rng.randint(240, 420)
        demand_credits = rng.randint(120, 380)
        static_usable = max(0, avail - FIRECRAWL_BASE_RESERVE_CREDITS)
        dyn_res = compute_dynamic_firecrawl_reserve(t_rem)
        dyn_usable = max(0, avail - dyn_res)
        static_used = min(static_usable, demand_credits)
        dyn_used = min(dyn_usable, demand_credits)
        static_fc_spoilage_credits += max(0, min(FIRECRAWL_BASE_RESERVE_CREDITS, avail - static_used))
        dynamic_fc_spoilage_credits += max(0, min(dyn_res, avail - dyn_used))

    return {
        "seeds": n_seeds,
        "naive_whatsapp_silent_undelivered_msgs": naive_wa_undelivered,
        "repaired_whatsapp_silent_undelivered_msgs": repaired_wa_undelivered,
        "naive_brightdata_account_suspensions": naive_bd_suspensions,
        "repaired_brightdata_account_suspensions": repaired_bd_suspensions,
        "naive_apify_credit_overages": naive_apify_overages,
        "repaired_apify_credit_overages": repaired_apify_overages,
        "mean_static_firecrawl_spoilage_credits": round(static_fc_spoilage_credits / n_seeds, 2),
        "mean_dynamic_firecrawl_spoilage_credits": round(dynamic_fc_spoilage_credits / n_seeds, 2),
    }
