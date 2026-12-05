# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""December 2026 Frontier Context-Length Cliff, Claude 4.7+ Tokenizer Inflation,
OpenAI 2027-03-01 Ultrafast 3x->6x Surcharge, Spend-Cap Tri-State & Crawler-Tarpit Guard.

Primary sources verified on 2026-12-05 UTC:
- Anthropic Claude API pricing: https://platform.claude.com/docs/en/about-claude/pricing
- Anthropic rate limits & spend caps: https://platform.claude.com/docs/en/api/rate-limits
- OpenAI API pricing: https://developers.openai.com/api/docs/pricing
- Empirical HTTP 200 text/html iocaine:42069 crawler-tarpit telemetry on Codabench API
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib

ANTHROPIC_HAIKU_55_CLIFF_TOKENS = 100_000
ANTHROPIC_1M_WINDOW_TOKENS = 1_000_000
OPENAI_LONG_CONTEXT_CLIFF_TOKENS = 272_000
OPENAI_FRONTIER_MAX_CONTEXT_TOKENS = 1_050_000

# 2027-03-01 00:00:00 America/Los_Angeles (PST, UTC-8) == 2027-03-01T08:00:00Z
OPENAI_ULTRAFAST_6X_EPOCH_UTC = 1_803_888_000

CLAUDE_47_TOKENIZER_INFLATION_NUM = 130
CLAUDE_47_TOKENIZER_INFLATION_DEN = 100

ANTHROPIC_TOOL_CHOICE_BASE_TOKENS: dict[str, int] = {
    "none": 286,
    "auto": 286,
    "any": 406,
    "tool": 406,
}

ANTHROPIC_BUILTIN_TOOL_OVERHEAD_TOKENS: dict[str, int] = {
    "bash": 325,
    "text_editor": 974,
    "computer_toolset_20260801": 4520,
    "browser_toolset_20260801": 6610,
}

ANTHROPIC_MONTHLY_ORG_SPEND_CAP_MICRO_USD: dict[str, int] = {
    "start": 500_000_000,
    "build": 1_000_000_000,
    "scale": 200_000_000_000,
}

ANTHROPIC_MANAGED_AGENT_RUNNING_HOUR_MICRO_USD = 80_000


@dataclass(frozen=True)
class AnthropicRateSpec:
    model_id: str
    input_nano_usd: int
    output_nano_usd: int
    write_5m_nano_usd: int
    write_1h_nano_usd: int
    cache_read_nano_usd: int
    max_context_tokens: int
    supports_46_geo: bool
    supports_fast_mode: bool
    uses_47_tokenizer: bool
    cliff_tokens: int | None = None
    cliff_multiplier: int = 1


ANTHROPIC_FRONTIER_SPECS: dict[str, AnthropicRateSpec] = {
    "claude-fable-5.2": AnthropicRateSpec(
        model_id="claude-fable-5.2",
        input_nano_usd=8000,
        output_nano_usd=40000,
        write_5m_nano_usd=10000,
        write_1h_nano_usd=16000,
        cache_read_nano_usd=200,
        max_context_tokens=ANTHROPIC_1M_WINDOW_TOKENS,
        supports_46_geo=True,
        supports_fast_mode=True,
        uses_47_tokenizer=True,
    ),
    "claude-mythos-5.2": AnthropicRateSpec(
        model_id="claude-mythos-5.2",
        input_nano_usd=8000,
        output_nano_usd=40000,
        write_5m_nano_usd=10000,
        write_1h_nano_usd=16000,
        cache_read_nano_usd=200,
        max_context_tokens=ANTHROPIC_1M_WINDOW_TOKENS,
        supports_46_geo=True,
        supports_fast_mode=True,
        uses_47_tokenizer=True,
    ),
    "claude-opus-5.5": AnthropicRateSpec(
        model_id="claude-opus-5.5",
        input_nano_usd=4000,
        output_nano_usd=20000,
        write_5m_nano_usd=5000,
        write_1h_nano_usd=8000,
        cache_read_nano_usd=200,
        max_context_tokens=ANTHROPIC_1M_WINDOW_TOKENS,
        supports_46_geo=True,
        supports_fast_mode=True,
        uses_47_tokenizer=True,
    ),
    "claude-sonnet-5.5": AnthropicRateSpec(
        model_id="claude-sonnet-5.5",
        input_nano_usd=2000,
        output_nano_usd=10000,
        write_5m_nano_usd=2500,
        write_1h_nano_usd=4000,
        cache_read_nano_usd=100,
        max_context_tokens=ANTHROPIC_1M_WINDOW_TOKENS,
        supports_46_geo=True,
        supports_fast_mode=False,
        uses_47_tokenizer=True,
    ),
    "claude-haiku-5.5": AnthropicRateSpec(
        model_id="claude-haiku-5.5",
        input_nano_usd=100,
        output_nano_usd=500,
        write_5m_nano_usd=125,
        write_1h_nano_usd=200,
        cache_read_nano_usd=10,
        max_context_tokens=ANTHROPIC_1M_WINDOW_TOKENS,
        supports_46_geo=True,
        supports_fast_mode=False,
        uses_47_tokenizer=True,
        cliff_tokens=ANTHROPIC_HAIKU_55_CLIFF_TOKENS,
        cliff_multiplier=5,
    ),
    "claude-haiku-4.5": AnthropicRateSpec(
        model_id="claude-haiku-4.5",
        input_nano_usd=1000,
        output_nano_usd=5000,
        write_5m_nano_usd=1250,
        write_1h_nano_usd=2000,
        cache_read_nano_usd=100,
        max_context_tokens=200_000,
        supports_46_geo=False,
        supports_fast_mode=False,
        uses_47_tokenizer=False,
    ),
}


@dataclass(frozen=True)
class OpenAiRateSpec:
    model_id: str
    family: str
    input_nano_usd: int
    output_nano_usd: int
    cached_nano_usd: int
    write_30m_nano_usd: int
    write_12h_nano_usd: int
    max_context_tokens: int
    supports_long_context: bool
    supports_flex: bool
    supports_ultrafast: bool
    supports_background_batch: bool


OPENAI_FRONTIER_SPECS: dict[str, OpenAiRateSpec] = {
    "gpt-6.2-astra": OpenAiRateSpec(
        model_id="gpt-6.2-astra",
        family="gpt62_frontier",
        input_nano_usd=8000,
        output_nano_usd=40000,
        cached_nano_usd=400,
        write_30m_nano_usd=10000,
        write_12h_nano_usd=20000,
        max_context_tokens=OPENAI_FRONTIER_MAX_CONTEXT_TOKENS,
        supports_long_context=True,
        supports_flex=False,
        supports_ultrafast=True,
        supports_background_batch=True,
    ),
    "gpt-6.2-sol": OpenAiRateSpec(
        model_id="gpt-6.2-sol",
        family="gpt62_frontier",
        input_nano_usd=2000,
        output_nano_usd=10000,
        cached_nano_usd=100,
        write_30m_nano_usd=2500,
        write_12h_nano_usd=5000,
        max_context_tokens=OPENAI_FRONTIER_MAX_CONTEXT_TOKENS,
        supports_long_context=True,
        supports_flex=False,
        supports_ultrafast=True,
        supports_background_batch=True,
    ),
    "gpt-6.1-terra": OpenAiRateSpec(
        model_id="gpt-6.1-terra",
        family="gpt61_general",
        input_nano_usd=1000,
        output_nano_usd=5000,
        cached_nano_usd=50,
        write_30m_nano_usd=1250,
        write_12h_nano_usd=2500,
        max_context_tokens=OPENAI_FRONTIER_MAX_CONTEXT_TOKENS,
        supports_long_context=True,
        supports_flex=True,
        supports_ultrafast=False,
        supports_background_batch=True,
    ),
    "gpt-6-luna": OpenAiRateSpec(
        model_id="gpt-6-luna",
        family="gpt60_general",
        input_nano_usd=100,
        output_nano_usd=500,
        cached_nano_usd=10,
        write_30m_nano_usd=125,
        write_12h_nano_usd=250,
        max_context_tokens=OPENAI_FRONTIER_MAX_CONTEXT_TOKENS,
        supports_long_context=True,
        supports_flex=True,
        supports_ultrafast=False,
        supports_background_batch=True,
    ),
    "gpt-6-astra": OpenAiRateSpec(
        model_id="gpt-6-astra",
        family="gpt60_general",
        input_nano_usd=10000,
        output_nano_usd=50000,
        cached_nano_usd=1000,
        write_30m_nano_usd=12500,
        write_12h_nano_usd=25000,
        max_context_tokens=OPENAI_FRONTIER_MAX_CONTEXT_TOKENS,
        supports_long_context=True,
        supports_flex=True,
        supports_ultrafast=False,
        supports_background_batch=True,
    ),
    "gpt-5.6-cyber": OpenAiRateSpec(
        model_id="gpt-5.6-cyber",
        family="specialized_272k_capped",
        input_nano_usd=12500,
        output_nano_usd=75000,
        cached_nano_usd=1250,
        write_30m_nano_usd=12500,
        write_12h_nano_usd=12500,
        max_context_tokens=OPENAI_LONG_CONTEXT_CLIFF_TOKENS,
        supports_long_context=False,
        supports_flex=False,
        supports_ultrafast=False,
        supports_background_batch=False,
    ),
    "gpt-rosalind-research": OpenAiRateSpec(
        model_id="gpt-rosalind-research",
        family="specialized_272k_capped",
        input_nano_usd=5000,
        output_nano_usd=25000,
        cached_nano_usd=500,
        write_30m_nano_usd=5000,
        write_12h_nano_usd=5000,
        max_context_tokens=OPENAI_LONG_CONTEXT_CLIFF_TOKENS,
        supports_long_context=False,
        supports_flex=False,
        supports_ultrafast=False,
        supports_background_batch=False,
    ),
}


@dataclass(frozen=True)
class AnthropicFrontierDecision:
    allowed: bool
    http_status: int
    reason: str
    prompt_length_tokens: int
    itpm_counted_tokens: int
    cliff_triggered: bool
    estimated_micro_usd: int
    committed_micro_usd: int


@dataclass(frozen=True)
class AnthropicErrorVerdict:
    classification: str
    retryable: bool
    quarantine_scope: str


@dataclass(frozen=True)
class OpenAiFrontierDecision:
    allowed: bool
    http_status: int
    reason: str
    total_input_tokens: int
    long_context_triggered: bool
    ultrafast_multiplier: int
    estimated_micro_usd: int
    committed_micro_usd: int


@dataclass(frozen=True)
class TarpitInspection:
    admitted: bool
    poisoned: bool
    reason: str


def require_nonneg_strict_int(value: object, name: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{name} must be a strict int, got {type(value).__name__}")
    if value < 0:
        raise ValueError(f"{name} must be >= 0, got {value}")
    return value


def ceil_nano_to_micro_usd(nano_usd: int) -> int:
    require_nonneg_strict_int(nano_usd, "nano_usd")
    if nano_usd == 0:
        return 0
    return (nano_usd + 999) // 1000


def compute_anthropic_tool_overhead_tokens(
    uses_tools: bool,
    tool_choice: str = "auto",
    builtin_tools: tuple[str, ...] = (),
) -> int:
    if not uses_tools and not builtin_tools:
        return 0
    if tool_choice not in ANTHROPIC_TOOL_CHOICE_BASE_TOKENS:
        raise ValueError(f"Unsupported tool_choice: {tool_choice}")
    overhead = ANTHROPIC_TOOL_CHOICE_BASE_TOKENS[tool_choice]
    for tool_name in builtin_tools:
        if tool_name not in ANTHROPIC_BUILTIN_TOOL_OVERHEAD_TOKENS:
            raise ValueError(f"Unsupported builtin tool: {tool_name}")
        overhead += ANTHROPIC_BUILTIN_TOOL_OVERHEAD_TOKENS[tool_name]
    return overhead


def estimate_claude47_inflated_tokens(
    legacy_tokens: int,
    uses_tools: bool = False,
    tool_choice: str = "auto",
    builtin_tools: tuple[str, ...] = (),
) -> int:
    n = require_nonneg_strict_int(legacy_tokens, "legacy_tokens")
    inflated = (n * CLAUDE_47_TOKENIZER_INFLATION_NUM + (CLAUDE_47_TOKENIZER_INFLATION_DEN - 1)) // CLAUDE_47_TOKENIZER_INFLATION_DEN
    return inflated + compute_anthropic_tool_overhead_tokens(uses_tools, tool_choice, builtin_tools)


def evaluate_anthropic_frontier_call(
    model_id: str,
    uncached_in: int,
    cache_write_5m: int = 0,
    cache_write_1h: int = 0,
    cache_read: int = 0,
    tool_overhead_tokens: int = 0,
    max_output_tokens: int = 1024,
    mode: str = "standard",
    inference_geo: str = "global",
    itpm_remaining: int | None = None,
    managed_agent_phase: str | None = None,
    managed_agent_hours: int = 0,
    zero_cash_strict: bool = True,
    voucher_balance_micro_usd: int = 0,
) -> AnthropicFrontierDecision:
    u_in = require_nonneg_strict_int(uncached_in, "uncached_in")
    w_5m = require_nonneg_strict_int(cache_write_5m, "cache_write_5m")
    w_1h = require_nonneg_strict_int(cache_write_1h, "cache_write_1h")
    c_rd = require_nonneg_strict_int(cache_read, "cache_read")
    t_ov = require_nonneg_strict_int(tool_overhead_tokens, "tool_overhead_tokens")
    m_out = require_nonneg_strict_int(max_output_tokens, "max_output_tokens")
    m_hrs = require_nonneg_strict_int(managed_agent_hours, "managed_agent_hours")
    voucher = require_nonneg_strict_int(voucher_balance_micro_usd, "voucher_balance_micro_usd")

    if model_id not in ANTHROPIC_FRONTIER_SPECS:
        return AnthropicFrontierDecision(False, 400, "unknown_anthropic_model", 0, 0, False, 0, 0)
    spec = ANTHROPIC_FRONTIER_SPECS[model_id]

    prompt_len = u_in + w_5m + w_1h + c_rd + t_ov
    itpm_tokens = u_in + w_5m + w_1h + t_ov

    if prompt_len > spec.max_context_tokens:
        return AnthropicFrontierDecision(
            False, 400, "exceeds_max_context_window", prompt_len, itpm_tokens, False, 0, 0
        )

    if inference_geo not in ("global", "us"):
        return AnthropicFrontierDecision(
            False, 400, "invalid_inference_geo", prompt_len, itpm_tokens, False, 0, 0
        )
    if inference_geo == "us" and not spec.supports_46_geo:
        return AnthropicFrontierDecision(
            False, 400, "inference_geo_us_requires_claude_4_6_plus", prompt_len, itpm_tokens, False, 0, 0
        )

    if mode not in ("standard", "batch", "fast"):
        return AnthropicFrontierDecision(
            False, 400, "invalid_anthropic_mode", prompt_len, itpm_tokens, False, 0, 0
        )
    if mode == "fast" and not spec.supports_fast_mode:
        return AnthropicFrontierDecision(
            False, 400, "fast_mode_unsupported_for_model", prompt_len, itpm_tokens, False, 0, 0
        )

    session_micro_usd = 0
    if managed_agent_phase is not None:
        if managed_agent_phase not in ("running", "idle", "rescheduling"):
            return AnthropicFrontierDecision(
                False, 400, "invalid_managed_agent_phase", prompt_len, itpm_tokens, False, 0, 0
            )
        if mode == "batch":
            return AnthropicFrontierDecision(
                False, 400, "managed_agents_disallow_batch", prompt_len, itpm_tokens, False, 0, 0
            )
        if managed_agent_phase == "running":
            session_micro_usd = ANTHROPIC_MANAGED_AGENT_RUNNING_HOUR_MICRO_USD * m_hrs

    if itpm_remaining is not None:
        rem = require_nonneg_strict_int(itpm_remaining, "itpm_remaining")
        if mode != "batch" and itpm_tokens > rem:
            return AnthropicFrontierDecision(
                False, 429, "itpm_rate_limit_exceeded", prompt_len, itpm_tokens, False, 0, 0
            )

    cliff_hit = spec.cliff_tokens is not None and prompt_len > spec.cliff_tokens
    cliff_mult = spec.cliff_multiplier if cliff_hit else 1

    base_nano = (
        spec.input_nano_usd * (u_in + t_ov)
        + spec.write_5m_nano_usd * w_5m
        + spec.write_1h_nano_usd * w_1h
        + spec.cache_read_nano_usd * c_rd
        + spec.output_nano_usd * m_out
    ) * cliff_mult

    if mode == "batch":
        # Exact 0.5x across token buckets
        mode_num, mode_den = 1, 2
    elif mode == "fast":
        mode_num, mode_den = 2, 1
    else:
        mode_num, mode_den = 1, 1

    geo_num, geo_den = (11, 10) if inference_geo == "us" else (1, 1)
    num = base_nano * mode_num * geo_num
    den = mode_den * geo_den
    scaled_nano = (num + den - 1) // den if num > 0 else 0
    total_micro_usd = ceil_nano_to_micro_usd(scaled_nano) + session_micro_usd

    if zero_cash_strict and total_micro_usd > voucher:
        return AnthropicFrontierDecision(
            False,
            402,
            "zero_cash_voucher_insufficient",
            prompt_len,
            itpm_tokens,
            cliff_hit,
            total_micro_usd,
            0,
        )

    return AnthropicFrontierDecision(
        True,
        200,
        "admitted",
        prompt_len,
        itpm_tokens,
        cliff_hit,
        total_micro_usd,
        total_micro_usd,
    )


def classify_anthropic_spend_or_rate_error(
    http_status: int,
    error_type: str = "",
    error_code: str = "",
    message: str = "",
) -> AnthropicErrorVerdict:
    status = require_nonneg_strict_int(http_status, "http_status")
    msg_lower = message.lower()
    code_lower = error_code.lower()
    etype_lower = error_type.lower()

    if status == 200:
        return AnthropicErrorVerdict("OK", False, "none")
    if status == 429 and (
        code_lower == "enforced_spend_limit_reached"
        or "enforced_spend_limit_reached" in msg_lower
    ):
        return AnthropicErrorVerdict(
            "ORG_MONTHLY_SPEND_CAP_QUARANTINE", False, "org_calendar_month"
        )
    if status == 400 and (
        "api usage limits" in msg_lower
        or ("specified" in msg_lower and "usage limits" in msg_lower)
    ):
        return AnthropicErrorVerdict(
            "WORKSPACE_USER_SPEND_CAP_QUARANTINE", False, "workspace_budget"
        )
    if status == 429 and (etype_lower == "rate_limit_error" or "rate limit" in msg_lower or not code_lower):
        return AnthropicErrorVerdict("TRANSIENT_RATE_LIMIT_BACKOFF", True, "none")
    return AnthropicErrorVerdict("FATAL_NON_RETRYABLE_ERROR", False, "endpoint")


def evaluate_openai_frontier_call(
    model_id: str,
    uncached_in: int,
    cached_in: int = 0,
    write_30m_in: int = 0,
    write_12h_in: int = 0,
    max_output_tokens: int = 1024,
    service_tier: str = "standard",
    now_epoch_utc: int = 1_796_428_800,
    regional_residency: bool = False,
    zero_cash_strict: bool = True,
    voucher_balance_micro_usd: int = 0,
) -> OpenAiFrontierDecision:
    u_in = require_nonneg_strict_int(uncached_in, "uncached_in")
    c_in = require_nonneg_strict_int(cached_in, "cached_in")
    w_30m = require_nonneg_strict_int(write_30m_in, "write_30m_in")
    w_12h = require_nonneg_strict_int(write_12h_in, "write_12h_in")
    m_out = require_nonneg_strict_int(max_output_tokens, "max_output_tokens")
    now_ep = require_nonneg_strict_int(now_epoch_utc, "now_epoch_utc")
    voucher = require_nonneg_strict_int(voucher_balance_micro_usd, "voucher_balance_micro_usd")

    if model_id not in OPENAI_FRONTIER_SPECS:
        return OpenAiFrontierDecision(False, 400, "unknown_openai_model", 0, False, 1, 0, 0)
    spec = OPENAI_FRONTIER_SPECS[model_id]

    total_in = u_in + c_in + w_30m + w_12h
    if total_in > spec.max_context_tokens:
        reason = (
            "specialized_model_disallows_above_272k"
            if not spec.supports_long_context and total_in > OPENAI_LONG_CONTEXT_CLIFF_TOKENS
            else "exceeds_max_context_window"
        )
        return OpenAiFrontierDecision(False, 400, reason, total_in, False, 1, 0, 0)

    valid_tiers = ("standard", "flex", "background_2h", "background_8h", "batch", "ultrafast")
    if service_tier not in valid_tiers:
        return OpenAiFrontierDecision(False, 400, "invalid_service_tier", total_in, False, 1, 0, 0)
    if service_tier == "flex" and not spec.supports_flex:
        return OpenAiFrontierDecision(
            False, 400, "gpt62_or_specialized_excludes_flex_tier", total_in, False, 1, 0, 0
        )
    if service_tier == "ultrafast" and not spec.supports_ultrafast:
        return OpenAiFrontierDecision(
            False, 400, "ultrafast_unsupported_for_model", total_in, False, 1, 0, 0
        )
    if service_tier in ("background_2h", "background_8h", "batch") and not spec.supports_background_batch:
        return OpenAiFrontierDecision(
            False, 400, "async_discount_unsupported_for_model", total_in, False, 1, 0, 0
        )

    long_ctx = total_in > OPENAI_LONG_CONTEXT_CLIFF_TOKENS
    in_base = (
        spec.input_nano_usd * u_in
        + spec.cached_nano_usd * c_in
        + spec.write_30m_nano_usd * w_30m
        + spec.write_12h_nano_usd * w_12h
    )
    out_base = spec.output_nano_usd * m_out

    # Exact 2x input, 1.5x output above 272,000 input tokens
    if long_ctx:
        ctx_num = 4 * in_base + 3 * out_base
        ctx_den = 2
    else:
        ctx_num = in_base + out_base
        ctx_den = 1

    uf_mult = 1
    if service_tier == "standard":
        tier_num, tier_den = 1, 1
    elif service_tier == "flex":
        tier_num, tier_den = 1, 2
    elif service_tier == "batch":
        tier_num, tier_den = 1, 2
    elif service_tier == "background_2h":
        tier_num, tier_den = 7, 10
    elif service_tier == "background_8h":
        tier_num, tier_den = 6, 10
    else:
        uf_mult = 6 if now_ep >= OPENAI_ULTRAFAST_6X_EPOCH_UTC else 3
        tier_num, tier_den = uf_mult, 1

    reg_num, reg_den = (11, 10) if regional_residency else (1, 1)
    num = ctx_num * tier_num * reg_num
    den = ctx_den * tier_den * reg_den
    scaled_nano = (num + den - 1) // den if num > 0 else 0
    total_micro_usd = ceil_nano_to_micro_usd(scaled_nano)

    if zero_cash_strict and total_micro_usd > voucher:
        return OpenAiFrontierDecision(
            False,
            402,
            "zero_cash_voucher_insufficient",
            total_in,
            long_ctx,
            uf_mult,
            total_micro_usd,
            0,
        )

    return OpenAiFrontierDecision(
        True,
        200,
        "admitted",
        total_in,
        long_ctx,
        uf_mult,
        total_micro_usd,
        total_micro_usd,
    )


def detect_crawler_tarpit_response(
    http_status: int,
    content_type: str,
    body_preview: str,
    expect_json_api: bool = True,
) -> TarpitInspection:
    status = require_nonneg_strict_int(http_status, "http_status")
    ct_lower = content_type.strip().lower()
    body_lower = body_preview[:4096].lower()

    if "iocaine" in body_lower or ":42069" in body_lower:
        return TarpitInspection(False, True, "iocaine_markov_tarpit_detected")
    if expect_json_api and status in (301, 302, 303, 307, 308):
        return TarpitInspection(False, True, "unexpected_redirect_on_json_api")
    if status != 200:
        return TarpitInspection(False, False, f"non_200_http_status_{status}")
    if expect_json_api and "json" not in ct_lower:
        return TarpitInspection(False, True, "deceptive_http200_non_json_content_type")
    return TarpitInspection(True, False, "clean_json_api_response")


def frontier_context_cliff_gate_bps(
    b1: int, b2: int, b3: int, b4: int, b5: int, b6: int
) -> int:
    coords = [b1, b2, b3, b4, b5, b6]
    for idx, val in enumerate(coords, start=1):
        if isinstance(val, bool) or not isinstance(val, int):
            raise TypeError(f"b{idx} must be a strict int")
    if any(v < 0 or v > 100 for v in coords):
        return -31_000
    if any(v < 60 for v in coords):
        return -27_000
    u1, u2, u3, u4, u5, u6 = (v - 60 for v in coords)
    linear = 24 * u1 + 22 * u2 + 20 * u3 + 18 * u4 + 16 * u5 + 20 * u6
    pairs = (
        u1 * u2 + u1 * u3 + u1 * u4 + u1 * u5 + u1 * u6
        + u2 * u3 + u2 * u4 + u2 * u5 + u2 * u6
        + u3 * u4 + u3 * u5 + u3 * u6
        + u4 * u5 + u4 * u6
        + u5 * u6
    )
    return 65_000 + linear + 2 * pairs


def _det_u32(seed: int, label: str) -> int:
    digest = hashlib.sha256(f"{seed}:{label}".encode("utf-8")).digest()
    return int.from_bytes(digest[:4], "big")


def run_crn500_frontier_cliff_ablation(num_seeds: int = 500) -> dict[str, int]:
    n_seeds = require_nonneg_strict_int(num_seeds, "num_seeds")
    if n_seeds == 0:
        raise ValueError("num_seeds must be >= 1")

    naive_overage_micro_usd = 0
    guarded_overage_micro_usd = 0
    naive_wasted_retries = 0
    guarded_wasted_retries = 0
    naive_tarpit_ingestions = 0
    guarded_tarpit_ingestions = 0
    naive_flex_400_errors = 0
    guarded_flex_400_errors = 0

    for s in range(n_seeds):
        # 1) Claude Haiku 5.5 legacy-tokenizer + cache_read 100K cliff scenario
        legacy_prompt = 72_000 + (_det_u32(s, "haiku_leg") % 24_000)
        cache_read = 15_000 + (_det_u32(s, "haiku_cr") % 40_000)
        out_tok = 1_500 + (_det_u32(s, "haiku_out") % 2_500)
        inflated_uncached = estimate_claude47_inflated_tokens(
            legacy_prompt, uses_tools=True, tool_choice="any", builtin_tools=("browser_toolset_20260801",)
        )
        # Naive caller assumes short-tier Haiku 5.5 rate on legacy count and ignores cache_read cliff
        naive_budget_micro = ceil_nano_to_micro_usd(
            100 * legacy_prompt + 10 * cache_read + 500 * out_tok
        )
        actual_eval = evaluate_anthropic_frontier_call(
            model_id="claude-haiku-5.5",
            uncached_in=inflated_uncached,
            cache_read=cache_read,
            max_output_tokens=out_tok,
            zero_cash_strict=False,
        )
        if actual_eval.estimated_micro_usd > naive_budget_micro:
            naive_overage_micro_usd += actual_eval.estimated_micro_usd - naive_budget_micro

        guarded_eval = evaluate_anthropic_frontier_call(
            model_id="claude-haiku-5.5",
            uncached_in=inflated_uncached,
            cache_read=cache_read,
            max_output_tokens=out_tok,
            zero_cash_strict=True,
            voucher_balance_micro_usd=naive_budget_micro,
        )
        if guarded_eval.allowed and guarded_eval.committed_micro_usd > naive_budget_micro:
            guarded_overage_micro_usd += guarded_eval.committed_micro_usd - naive_budget_micro

        # 2) Anthropic 429 enforced_spend_limit_reached vs transient 429
        if (_det_u32(s, "spend_cap") % 4) == 0:
            naive_wasted_retries += 5
            verdict = classify_anthropic_spend_or_rate_error(
                429, "rate_limit_error", "enforced_spend_limit_reached", "Organization monthly spend limit reached"
            )
            if verdict.retryable:
                guarded_wasted_retries += 5

        # 3) OpenAI gpt-6.2-sol Flex exclusion + post-2027-03-01 Ultrafast 6x cliff
        if (_det_u32(s, "gpt62_flex") % 3) == 0:
            naive_flex_400_errors += 1
            flex_check = evaluate_openai_frontier_call(
                model_id="gpt-6.2-sol",
                uncached_in=50_000,
                max_output_tokens=1_000,
                service_tier="flex",
                zero_cash_strict=True,
                voucher_balance_micro_usd=500_000,
            )
            if flex_check.allowed:
                guarded_flex_400_errors += 1

        uf_epoch = OPENAI_ULTRAFAST_6X_EPOCH_UTC + (_det_u32(s, "uf_ep") % 86_400)
        pre_uf = evaluate_openai_frontier_call(
            model_id="gpt-6.2-sol",
            uncached_in=280_000,
            max_output_tokens=2_000,
            service_tier="ultrafast",
            now_epoch_utc=OPENAI_ULTRAFAST_6X_EPOCH_UTC - 60,
            zero_cash_strict=False,
        )
        post_uf = evaluate_openai_frontier_call(
            model_id="gpt-6.2-sol",
            uncached_in=280_000,
            max_output_tokens=2_000,
            service_tier="ultrafast",
            now_epoch_utc=uf_epoch,
            zero_cash_strict=False,
        )
        naive_overage_micro_usd += post_uf.estimated_micro_usd - pre_uf.estimated_micro_usd
        guarded_uf = evaluate_openai_frontier_call(
            model_id="gpt-6.2-sol",
            uncached_in=280_000,
            max_output_tokens=2_000,
            service_tier="ultrafast",
            now_epoch_utc=uf_epoch,
            zero_cash_strict=True,
            voucher_balance_micro_usd=pre_uf.estimated_micro_usd,
        )
        if guarded_uf.allowed and guarded_uf.committed_micro_usd > pre_uf.estimated_micro_usd:
            guarded_overage_micro_usd += guarded_uf.committed_micro_usd - pre_uf.estimated_micro_usd

        # 4) Codabench HTTP 200 text/html iocaine:42069 tarpit
        if (_det_u32(s, "tarpit") % 5) == 0:
            naive_tarpit_ingestions += 1
            insp = detect_crawler_tarpit_response(
                200,
                "text/html; charset=utf-8",
                "<html><body><!-- iocaine:42069 -->Markov prose</body></html>",
                expect_json_api=True,
            )
            if insp.admitted:
                guarded_tarpit_ingestions += 1

    return {
        "seeds": n_seeds,
        "naive_overage_micro_usd": naive_overage_micro_usd,
        "guarded_overage_micro_usd": guarded_overage_micro_usd,
        "naive_wasted_retries": naive_wasted_retries,
        "guarded_wasted_retries": guarded_wasted_retries,
        "naive_tarpit_ingestions": naive_tarpit_ingestions,
        "guarded_tarpit_ingestions": guarded_tarpit_ingestions,
        "naive_flex_400_errors": naive_flex_400_errors,
        "guarded_flex_400_errors": guarded_flex_400_errors,
    }
