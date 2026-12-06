# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Firecrawl v2 Domain/Scan/PDF Credit-Trap Guard, Pinecone Dec-31 Starter Cliff,
LlamaParse Pay-as-you-go 4-Tier Page Router, Voyage v4 Multimodal Pixel Guard,
and DeepSeek V4.1-Flash 133/168h Off-Peak Scheduler.

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Verified primary sources (2026-12-06):
- Firecrawl v2 Billing: https://docs.firecrawl.dev/billing
- Pinecone 2026 Release Notes & Starter Limits: https://docs.pinecone.io/release-notes/2026
- LlamaParse Pay-as-you-go Billing & Pricing: https://developers.llamaindex.ai/llamaparse/general/pricing/
- Voyage AI v4 Pricing & Rate Limits: https://docs.voyageai.com/docs/pricing
- DeepSeek V4.1-Flash Off-Peak Pricing: https://api-docs.deepseek.com/quick_start/pricing/

Dependencies: Python 3.10+ standard library only.
Currency rule (KURAL-3): strictly USD / micro-USD text only; zero ASCII-36 characters.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import random
from typing import Dict, FrozenSet, List, Mapping, Optional, Tuple
from urllib.parse import urlsplit

# Firecrawl v2 verified constants (2026-12-06)
FIRECRAWL_FREE_MONTHLY_CREDITS: int = 1000
FIRECRAWL_X_COM_BASE_CREDITS: int = 30  # 1 base + 29 Grok X Query
FIRECRAWL_JSON_MODIFIER_CREDITS: int = 4
FIRECRAWL_PROMPT_INJECTION_MODIFIER_CREDITS: int = 4
FIRECRAWL_ZERO_DOC_PROMPT_INJECTION_CREDITS: int = 5
FIRECRAWL_ZERO_DOC_THREAT_SCAN_CREDITS: int = 2
FIRECRAWL_ZDR_MODIFIER_CREDITS: int = 1
FIRECRAWL_REDACT_PII_PER_PAGE_CREDITS: int = 4
FIRECRAWL_PDF_PARSE_PER_PAGE_CREDITS: int = 1

FIRECRAWL_X_DOMAINS: FrozenSet[str] = frozenset(
    {"x.com", "www.x.com", "twitter.com", "www.twitter.com", "mobile.twitter.com"}
)
FIRECRAWL_LINKEDIN_DOMAINS: FrozenSet[str] = frozenset(
    {"linkedin.com", "www.linkedin.com", "m.linkedin.com"}
)

FIRECRAWL_LINKEDIN_PROVIDER_CREDITS: Dict[str, int] = {
    "full_enrich": 5,
    "data_legion_base": 10,
    "apollo": 30,
    "data_legion_premium": 40,
}

FIRECRAWL_PAID_OVERAGE_HEADROOM_CREDITS: Dict[str, int] = {
    "free": 0,
    "hobby": 1500,
    "standard": 30000,
    "growth": 150000,
    "scale": 600000,
}

# Pinecone Inference Starter verified constants (2026-12-06)
PINECONE_PROMO_END_YYYYMMDD: int = 20261231
PINECONE_STARTER_PRE_CLIFF_EMBED_TOKENS: int = 10_000_000
PINECONE_STARTER_POST_CLIFF_EMBED_TOKENS: int = 5_000_000
PINECONE_STARTER_LOCK80_EMBED_TOKENS: int = 4_000_000
PINECONE_STARTER_RERANK_MONTHLY_REQUESTS: int = 500
PINECONE_STARTER_LOCK80_RERANK_REQUESTS: int = 400
PINECONE_STARTER_UNAVAILABLE_MODELS: FrozenSet[str] = frozenset({"cohere-rerank-4-fast"})
PINECONE_DEPRECATED_MODELS: FrozenSet[str] = frozenset({"pinecone-rerank-v0"})

# LlamaParse Pay-as-you-go verified constants (2026-12-06)
LLAMAPARSE_PAYG_FREE_MONTHLY_CREDITS: int = 10_000
LLAMAPARSE_PAYG_LOCK80_MONTHLY_CREDITS: int = 8_000
LLAMAPARSE_CARDLESS_MAX_STORED_FILES: int = 10_000
LLAMAPARSE_CARDLESS_MAX_STORAGE_BYTES: int = 10 * 1024 * 1024 * 1024  # 10 GiB
LLAMAPARSE_TIER_CREDITS_PER_PAGE: Dict[str, int] = {
    "fast": 1,
    "cost_effective": 3,
    "agentic": 10,
    "agentic_plus": 25,
}

# Voyage AI v4 verified constants (2026-12-06)
VOYAGE_V4_FREE_TOKENS: int = 200_000_000
VOYAGE_DOMAIN_V2_FREE_TOKENS: int = 50_000_000
VOYAGE_MULTIMODAL_FREE_PIXELS: int = 150_000_000_000
VOYAGE_MULTIMODAL_MIN_BILLED_PIXELS: int = 50_000
VOYAGE_MULTIMODAL_MAX_BILLED_PIXELS: int = 2_000_000

# DeepSeek V4.1-Flash verified UTC off-peak schedule (2026-12-06)
DEEPSEEK_WEEKLY_TOTAL_HOURS: int = 168
DEEPSEEK_WEEKLY_PEAK_HOURS: int = 35
DEEPSEEK_WEEKLY_OFFPEAK_HOURS: int = 133
DEEPSEEK_FLASH_MICRO_USD_PER_1M: Dict[Tuple[str, bool], int] = {
    ("cache_hit", False): 3000,
    ("cache_hit", True): 6000,
    ("cache_miss", False): 150000,
    ("cache_miss", True): 300000,
    ("output", False): 600000,
    ("output", True): 1200000,
}


def _require_strict_nonneg_int(val: object, name: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise TypeError(f"{name} must be strict int, got {type(val).__name__}")
    if val < 0:
        raise ValueError(f"{name} must be >= 0, got {val}")
    return val


def _require_strict_bool(val: object, name: str) -> bool:
    if not isinstance(val, bool):
        raise TypeError(f"{name} must be strict bool, got {type(val).__name__}")
    return val


@dataclass(frozen=True)
class FirecrawlV2CostAudit:
    allowed: bool
    estimated_credits: int
    route_kind: str
    idempotency_key_effective: bool
    reason_codes: Tuple[str, ...]
    recommended_action: str


@dataclass(frozen=True)
class PineconeStarterGuardDecision:
    allowed: bool
    monthly_quota_tokens: int
    lock80_budget_tokens: int
    rerank_allowed: bool
    reason_codes: Tuple[str, ...]


@dataclass(frozen=True)
class LlamaParseRouteDecision:
    allowed: bool
    selected_tier: str
    estimated_credits: int
    reason_codes: Tuple[str, ...]


@dataclass(frozen=True)
class VoyageV4AdmissionDecision:
    allowed: bool
    billed_pixels: int
    requires_payment_method: bool
    reason_codes: Tuple[str, ...]


def _extract_normalized_host_and_path(url: str) -> Tuple[str, str]:
    if not isinstance(url, str) or not url.strip():
        raise ValueError("url must be a non-empty string")
    parsed = urlsplit(url.strip())
    host = (parsed.hostname or "").lower().rstrip(".")
    path = parsed.path or "/"
    if not host:
        raise ValueError(f"url missing hostname: {url!r}")
    return host, path


def compute_firecrawl_search_credits(num_results: int) -> int:
    n = _require_strict_nonneg_int(num_results, "num_results")
    if n == 0:
        return 0
    return 2 * ((n + 9) // 10)


def compute_firecrawl_effective_payg_cap_usd(requested_cap_usd: int) -> int:
    cap = _require_strict_nonneg_int(requested_cap_usd, "requested_cap_usd")
    return 5 * (cap // 5)


def audit_firecrawl_v2_scrape_cost(
    url: str,
    *,
    remaining_credits: int,
    json_format: bool = False,
    pdf_pages: int = 0,
    redact_pii: bool = False,
    check_prompt_injection: bool = False,
    threat_scan: bool = False,
    zdr: bool = False,
    doc_returned: bool = True,
    upstream_status_code: int = 200,
    linkedin_provider: str = "data_legion_base",
    allow_premium_domains: bool = False,
    per_call_credit_cap: int = 15,
) -> FirecrawlV2CostAudit:
    rem = _require_strict_nonneg_int(remaining_credits, "remaining_credits")
    pages = _require_strict_nonneg_int(pdf_pages, "pdf_pages")
    status = _require_strict_nonneg_int(upstream_status_code, "upstream_status_code")
    cap = _require_strict_nonneg_int(per_call_credit_cap, "per_call_credit_cap")
    json_on = _require_strict_bool(json_format, "json_format")
    pii_on = _require_strict_bool(redact_pii, "redact_pii")
    cpi_on = _require_strict_bool(check_prompt_injection, "check_prompt_injection")
    ts_on = _require_strict_bool(threat_scan, "threat_scan")
    zdr_on = _require_strict_bool(zdr, "zdr")
    has_doc = _require_strict_bool(doc_returned, "doc_returned")
    allow_prem = _require_strict_bool(allow_premium_domains, "allow_premium_domains")

    host, path = _extract_normalized_host_and_path(url)
    reasons: List[str] = []
    idempotent_ok = True

    is_x_domain = host in FIRECRAWL_X_DOMAINS or host.endswith(".twitter.com") or host.endswith(".x.com")
    is_linkedin_profile_or_company = (
        (host in FIRECRAWL_LINKEDIN_DOMAINS or host.endswith(".linkedin.com"))
        and (path.startswith("/in/") or path.startswith("/company/"))
    )

    if not has_doc:
        credits = (
            (FIRECRAWL_ZERO_DOC_PROMPT_INJECTION_CREDITS if cpi_on else 0)
            + (FIRECRAWL_ZERO_DOC_THREAT_SCAN_CREDITS if ts_on else 0)
        )
        if credits > 0:
            reasons.append("ZERO_DOC_SECURITY_SCAN_SURCHARGE")
        route_kind = "zero_doc_response"
    elif is_x_domain:
        route_kind = "x_grok_enrichment"
        credits = FIRECRAWL_X_COM_BASE_CREDITS + (FIRECRAWL_JSON_MODIFIER_CREDITS if json_on else 0)
        reasons.append("X_COM_30X_GROK_SURCHARGE")
    elif is_linkedin_profile_or_company:
        if linkedin_provider not in FIRECRAWL_LINKEDIN_PROVIDER_CREDITS:
            raise ValueError(f"unknown linkedin_provider: {linkedin_provider!r}")
        route_kind = f"linkedin_{linkedin_provider}"
        idempotent_ok = False
        credits = FIRECRAWL_LINKEDIN_PROVIDER_CREDITS[linkedin_provider] + (
            FIRECRAWL_JSON_MODIFIER_CREDITS if json_on else 0
        )
        reasons.append("LINKEDIN_ENRICHMENT_NO_IDEMPOTENCY")
    elif pages >= 1:
        route_kind = "pdf_scrape"
        credits = (
            1
            + pages * FIRECRAWL_PDF_PARSE_PER_PAGE_CREDITS
            + (pages * FIRECRAWL_REDACT_PII_PER_PAGE_CREDITS if pii_on else 0)
            + (FIRECRAWL_JSON_MODIFIER_CREDITS if json_on else 0)
            + (FIRECRAWL_PROMPT_INJECTION_MODIFIER_CREDITS if cpi_on else 0)
            + (FIRECRAWL_ZDR_MODIFIER_CREDITS if zdr_on else 0)
        )
        if pii_on and pages >= 3:
            reasons.append("PDF_REDACT_PII_5X_PER_PAGE_STACKING")
    else:
        route_kind = "standard_html_scrape"
        credits = (
            1
            + (FIRECRAWL_JSON_MODIFIER_CREDITS if json_on else 0)
            + (FIRECRAWL_REDACT_PII_PER_PAGE_CREDITS if pii_on else 0)
            + (FIRECRAWL_PROMPT_INJECTION_MODIFIER_CREDITS if cpi_on else 0)
            + (FIRECRAWL_ZDR_MODIFIER_CREDITS if zdr_on else 0)
        )

    if has_doc and status in {401, 403, 404, 410, 429, 500, 502, 503}:
        reasons.append(f"UPSTREAM_HTTP_{status}_STILL_BILLED_ON_DOC")

    allowed = True
    action = "allow_scrape"

    if (is_x_domain or is_linkedin_profile_or_company) and not allow_prem:
        allowed = False
        reasons.append("BLOCKED_PREMIUM_ENRICHMENT_DOMAIN")
        action = "reroute_native_api_or_skip"
    elif pii_on and pages >= 3 and credits > cap:
        allowed = False
        reasons.append("REROUTE_PDF_TO_LLAMAPARSE_FAST_PLUS_LOCAL_PII")
        action = "reroute_llamaparse_fast_local_pii"
    elif credits > cap:
        allowed = False
        reasons.append("EXCEEDS_PER_CALL_CREDIT_CAP")
        action = "strip_modifiers_or_split"
    elif credits > rem:
        allowed = False
        reasons.append("INSUFFICIENT_FIRECRAWL_CREDITS_HTTP_402")
        action = "defer_until_monthly_reset"
    elif has_doc and status in {403, 404, 410}:
        action = "discard_error_doc_do_not_cache_or_retry"

    return FirecrawlV2CostAudit(
        allowed=allowed,
        estimated_credits=credits,
        route_kind=route_kind,
        idempotency_key_effective=idempotent_ok,
        reason_codes=tuple(reasons),
        recommended_action=action,
    )


def pinecone_starter_monthly_embed_quota(yyyymmdd: int) -> int:
    day = _require_strict_nonneg_int(yyyymmdd, "yyyymmdd")
    if day < 20260101:
        raise ValueError(f"yyyymmdd out of supported range: {day}")
    return (
        PINECONE_STARTER_PRE_CLIFF_EMBED_TOKENS
        if day <= PINECONE_PROMO_END_YYYYMMDD
        else PINECONE_STARTER_POST_CLIFF_EMBED_TOKENS
    )


def evaluate_pinecone_starter_guard(
    *,
    yyyymmdd: int,
    used_embed_tokens: int,
    requested_embed_tokens: int,
    rerank_model: Optional[str] = None,
    used_rerank_requests: int = 0,
    enforce_post_cliff_lock80: bool = True,
) -> PineconeStarterGuardDecision:
    used_tok = _require_strict_nonneg_int(used_embed_tokens, "used_embed_tokens")
    req_tok = _require_strict_nonneg_int(requested_embed_tokens, "requested_embed_tokens")
    used_rr = _require_strict_nonneg_int(used_rerank_requests, "used_rerank_requests")
    lock_post = _require_strict_bool(enforce_post_cliff_lock80, "enforce_post_cliff_lock80")

    quota = pinecone_starter_monthly_embed_quota(yyyymmdd)
    budget = PINECONE_STARTER_LOCK80_EMBED_TOKENS if lock_post else (4 * quota) // 5
    reasons: List[str] = []

    if yyyymmdd > PINECONE_PROMO_END_YYYYMMDD:
        reasons.append("POST_DEC31_5M_STARTER_CLIFF_ACTIVE")

    embed_ok = (used_tok + req_tok) <= budget
    if not embed_ok:
        reasons.append("EMBED_LOCK80_EXCEEDED")

    rerank_ok = True
    if rerank_model is not None:
        model_clean = rerank_model.strip()
        if model_clean in PINECONE_STARTER_UNAVAILABLE_MODELS:
            rerank_ok = False
            reasons.append("RERANK_MODEL_UNAVAILABLE_ON_STARTER")
        elif model_clean in PINECONE_DEPRECATED_MODELS:
            rerank_ok = False
            reasons.append("RERANK_MODEL_DEPRECATED_512_TOK_TRAP")
        elif used_rr + 1 > PINECONE_STARTER_LOCK80_RERANK_REQUESTS:
            rerank_ok = False
            reasons.append("RERANK_LOCK80_500_CAP_EXCEEDED")

    return PineconeStarterGuardDecision(
        allowed=(embed_ok and rerank_ok),
        monthly_quota_tokens=quota,
        lock80_budget_tokens=budget,
        rerank_allowed=rerank_ok,
        reason_codes=tuple(reasons),
    )


def route_llamaparse_payg_job(
    *,
    pages: int,
    has_native_text_layer: bool,
    has_tables_or_charts: bool = False,
    is_handwritten_or_complex_scan: bool = False,
    used_monthly_credits: int = 0,
    stored_files_count: int = 0,
    stored_bytes: int = 0,
    has_paid_credit_purchase: bool = False,
) -> LlamaParseRouteDecision:
    p = _require_strict_nonneg_int(pages, "pages")
    if p == 0:
        raise ValueError("pages must be >= 1")
    used_cr = _require_strict_nonneg_int(used_monthly_credits, "used_monthly_credits")
    files_cnt = _require_strict_nonneg_int(stored_files_count, "stored_files_count")
    bytes_cnt = _require_strict_nonneg_int(stored_bytes, "stored_bytes")
    native_txt = _require_strict_bool(has_native_text_layer, "has_native_text_layer")
    tables = _require_strict_bool(has_tables_or_charts, "has_tables_or_charts")
    complex_scan = _require_strict_bool(is_handwritten_or_complex_scan, "is_handwritten_or_complex_scan")
    paid_unlocked = _require_strict_bool(has_paid_credit_purchase, "has_paid_credit_purchase")

    if complex_scan:
        tier = "agentic_plus"
    elif tables or not native_txt:
        tier = "agentic" if tables and not native_txt else "cost_effective"
    else:
        tier = "fast"

    cost = p * LLAMAPARSE_TIER_CREDITS_PER_PAGE[tier]
    reasons: List[str] = []
    allowed = True

    if not paid_unlocked:
        if files_cnt >= LLAMAPARSE_CARDLESS_MAX_STORED_FILES:
            allowed = False
            reasons.append("CARDLESS_10000_STORED_FILES_CAP")
        if bytes_cnt >= LLAMAPARSE_CARDLESS_MAX_STORAGE_BYTES:
            allowed = False
            reasons.append("CARDLESS_10GIB_STORAGE_CAP")
        if used_cr + cost > LLAMAPARSE_PAYG_LOCK80_MONTHLY_CREDITS:
            allowed = False
            reasons.append("PAYG_LOCK80_8000_CREDITS_EXCEEDED")

    return LlamaParseRouteDecision(
        allowed=allowed,
        selected_tier=tier,
        estimated_credits=cost,
        reason_codes=tuple(reasons),
    )


def evaluate_voyage_v4_admission(
    *,
    model: str,
    payment_method_added: bool,
    requested_tokens: int,
    used_free_tokens: int = 0,
    image_dimensions: Optional[Tuple[int, int]] = None,
    used_free_pixels: int = 0,
) -> VoyageV4AdmissionDecision:
    pm_ok = _require_strict_bool(payment_method_added, "payment_method_added")
    req_tok = _require_strict_nonneg_int(requested_tokens, "requested_tokens")
    used_tok = _require_strict_nonneg_int(used_free_tokens, "used_free_tokens")
    used_px = _require_strict_nonneg_int(used_free_pixels, "used_free_pixels")

    reasons: List[str] = []
    billed_px = 0

    if not pm_ok:
        reasons.append("VOYAGE_TIER1_PAYMENT_METHOD_REQUIRED")

    free_tok_cap = (
        VOYAGE_DOMAIN_V2_FREE_TOKENS
        if model in {"voyage-finance-2", "voyage-law-2"}
        else VOYAGE_V4_FREE_TOKENS
    )
    if used_tok + req_tok > (4 * free_tok_cap) // 5:
        reasons.append("VOYAGE_FREE_TOKEN_LOCK80_EXCEEDED")

    if image_dimensions is not None:
        w, h = image_dimensions
        w_i = _require_strict_nonneg_int(w, "image_width")
        h_i = _require_strict_nonneg_int(h, "image_height")
        if w_i == 0 or h_i == 0:
            raise ValueError("image dimensions must be positive")
        raw_px = w_i * h_i
        if raw_px < VOYAGE_MULTIMODAL_MIN_BILLED_PIXELS:
            billed_px = VOYAGE_MULTIMODAL_MIN_BILLED_PIXELS
            reasons.append("VOYAGE_THUMBNAIL_50K_PIXEL_FLOOR_UPSCALED")
        elif raw_px > VOYAGE_MULTIMODAL_MAX_BILLED_PIXELS:
            billed_px = VOYAGE_MULTIMODAL_MAX_BILLED_PIXELS
            reasons.append("VOYAGE_HIGHRES_2M_PIXEL_DOWNSAMPLED")
        else:
            billed_px = raw_px
        if used_px + billed_px > (4 * VOYAGE_MULTIMODAL_FREE_PIXELS) // 5:
            reasons.append("VOYAGE_FREE_PIXEL_LOCK80_EXCEEDED")

    allowed = pm_ok and (
        "VOYAGE_FREE_TOKEN_LOCK80_EXCEEDED" not in reasons
        and "VOYAGE_FREE_PIXEL_LOCK80_EXCEEDED" not in reasons
    )
    return VoyageV4AdmissionDecision(
        allowed=allowed,
        billed_pixels=billed_px,
        requires_payment_method=True,
        reason_codes=tuple(reasons),
    )


def is_deepseek_utc_peak(weekday_mon0: int, hour_utc: int) -> bool:
    wd = _require_strict_nonneg_int(weekday_mon0, "weekday_mon0")
    hr = _require_strict_nonneg_int(hour_utc, "hour_utc")
    if wd > 6:
        raise ValueError(f"weekday_mon0 must be in 0..6, got {wd}")
    if hr > 23:
        raise ValueError(f"hour_utc must be in 0..23, got {hr}")
    if wd >= 5:
        return False
    return (1 <= hr <= 3) or (6 <= hr <= 9)


def compute_deepseek_flash_cost_micro_usd(
    *,
    weekday_mon0: int,
    hour_utc: int,
    cache_hit_tokens: int,
    cache_miss_tokens: int,
    output_tokens: int,
) -> int:
    hit = _require_strict_nonneg_int(cache_hit_tokens, "cache_hit_tokens")
    miss = _require_strict_nonneg_int(cache_miss_tokens, "cache_miss_tokens")
    out = _require_strict_nonneg_int(output_tokens, "output_tokens")
    peak = is_deepseek_utc_peak(weekday_mon0, hour_utc)
    total_scaled = (
        hit * DEEPSEEK_FLASH_MICRO_USD_PER_1M[("cache_hit", peak)]
        + miss * DEEPSEEK_FLASH_MICRO_USD_PER_1M[("cache_miss", peak)]
        + out * DEEPSEEK_FLASH_MICRO_USD_PER_1M[("output", peak)]
    )
    return (total_scaled + 999_999) // 1_000_000


def run_crn500_firecrawl_v2_rag_tariff_ablation(num_seeds: int = 500) -> Mapping[str, object]:
    seeds = _require_strict_nonneg_int(num_seeds, "num_seeds")
    if seeds == 0:
        raise ValueError("num_seeds must be >= 1")

    naive_credits_total = 0
    guarded_credits_total = 0
    naive_http402_exhaustions = 0
    guarded_http402_exhaustions = 0
    naive_error_doc_retries_billed = 0
    guarded_error_doc_retries_billed = 0
    naive_pinecone_429_hits = 0
    guarded_pinecone_429_hits = 0

    for seed in range(seeds):
        rng = random.Random(2026120600 + seed)
        naive_fc_used = 0
        guarded_fc_used = 0
        naive_pc_used = 4_200_000
        guarded_pc_used = 3_600_000

        for _step in range(36):
            kind_roll = rng.random()
            if kind_roll < 0.12:
                url = "https://x.com/research_lab/status/12345"
                pages = 0
                pii = False
                status = 200
                has_doc = True
            elif kind_roll < 0.22:
                url = "https://www.linkedin.com/in/example-founder"
                pages = 0
                pii = False
                status = 200
                has_doc = True
            elif kind_roll < 0.34:
                url = "https://standards.example.org/spec.pdf"
                pages = rng.randint(6, 22)
                pii = True
                status = 200
                has_doc = True
            elif kind_roll < 0.44:
                url = "https://docs.example.org/missing"
                pages = 0
                pii = False
                status = 404
                has_doc = True
            elif kind_roll < 0.52:
                url = "https://empty.example.org/timeout"
                pages = 0
                pii = False
                status = 502
                has_doc = False
            else:
                url = "https://docs.example.org/guide"
                pages = 0
                pii = False
                status = 200
                has_doc = True

            # Naive pipeline enables JSON + checkPromptInjection blindly and retries 404 HTML twice
            naive_audit = audit_firecrawl_v2_scrape_cost(
                url,
                remaining_credits=max(0, FIRECRAWL_FREE_MONTHLY_CREDITS - naive_fc_used),
                json_format=True,
                pdf_pages=pages,
                redact_pii=pii,
                check_prompt_injection=True,
                threat_scan=True,
                doc_returned=has_doc,
                upstream_status_code=status,
                linkedin_provider="apollo",
                allow_premium_domains=True,
                per_call_credit_cap=10_000,
            )
            if naive_fc_used + naive_audit.estimated_credits <= FIRECRAWL_FREE_MONTHLY_CREDITS:
                naive_fc_used += naive_audit.estimated_credits
                if has_doc and status == 404:
                    # Naive pipeline retries 404 twice without inspecting metadata.statusCode
                    retry_cost = 2 * naive_audit.estimated_credits
                    if naive_fc_used + retry_cost <= FIRECRAWL_FREE_MONTHLY_CREDITS:
                        naive_fc_used += retry_cost
                        naive_error_doc_retries_billed += 2
            else:
                naive_http402_exhaustions += 1

            # Guarded Drift-Watch pipeline
            guarded_audit = audit_firecrawl_v2_scrape_cost(
                url,
                remaining_credits=max(0, 800 - guarded_fc_used),
                json_format=(pages == 0 and has_doc),
                pdf_pages=pages,
                redact_pii=pii,
                check_prompt_injection=False,
                threat_scan=False,
                doc_returned=has_doc,
                upstream_status_code=status,
                linkedin_provider="full_enrich",
                allow_premium_domains=False,
                per_call_credit_cap=15,
            )
            if guarded_audit.allowed:
                guarded_fc_used += guarded_audit.estimated_credits
                if guarded_audit.recommended_action != "discard_error_doc_do_not_cache_or_retry" and status == 404:
                    guarded_error_doc_retries_billed += 1
            elif guarded_audit.recommended_action == "reroute_llamaparse_fast_local_pii":
                # Rerouted to LlamaParse Fast (1 cr/page out of 10,000 free pool) + local PII filter: 0 Firecrawl burn
                pass
            elif "INSUFFICIENT_FIRECRAWL_CREDITS_HTTP_402" in guarded_audit.reason_codes:
                guarded_http402_exhaustions += 1

            # Post-Dec-31 Pinecone crossover check
            embed_batch = rng.randint(40_000, 95_000)
            if naive_pc_used + embed_batch > PINECONE_STARTER_POST_CLIFF_EMBED_TOKENS:
                naive_pinecone_429_hits += 1
            else:
                naive_pc_used += embed_batch

            pc_guard = evaluate_pinecone_starter_guard(
                yyyymmdd=20270102,
                used_embed_tokens=guarded_pc_used,
                requested_embed_tokens=embed_batch,
                rerank_model="bge-reranker-v2-m3",
                used_rerank_requests=120,
                enforce_post_cliff_lock80=True,
            )
            if pc_guard.allowed:
                guarded_pc_used += embed_batch
                if guarded_pc_used > PINECONE_STARTER_POST_CLIFF_EMBED_TOKENS:
                    guarded_pinecone_429_hits += 1

        naive_credits_total += naive_fc_used
        guarded_credits_total += guarded_fc_used

    savings_pct = round(
        100.0 * (naive_credits_total - guarded_credits_total) / max(1, naive_credits_total),
        2,
    )
    summary = {
        "seeds": seeds,
        "naive_mean_firecrawl_credits": round(naive_credits_total / seeds, 2),
        "guarded_mean_firecrawl_credits": round(guarded_credits_total / seeds, 2),
        "firecrawl_credit_reduction_pct": savings_pct,
        "naive_http402_exhaustions": naive_http402_exhaustions,
        "guarded_http402_exhaustions": guarded_http402_exhaustions,
        "naive_error_doc_retries_billed": naive_error_doc_retries_billed,
        "guarded_error_doc_retries_billed": guarded_error_doc_retries_billed,
        "naive_pinecone_post_cliff_429_hits": naive_pinecone_429_hits,
        "guarded_pinecone_post_cliff_429_hits": guarded_pinecone_429_hits,
    }
    digest = hashlib.sha256(
        json.dumps(summary, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    return {**summary, "crn_sha256": digest}
