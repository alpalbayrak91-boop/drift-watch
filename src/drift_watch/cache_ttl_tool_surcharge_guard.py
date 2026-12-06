# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Deterministic int64 guard for Prompt Cache TTLs, Storage Bypass, Built-in Tool Surcharges, and Monthly Cohort Windows.

Mirrors the 16 universal theorems in formal/DriftWatchCacheTtlToolSurchargeSoundness.lean
1-to-1 using pure integer arithmetic (zero floats, zero ast.Assert, zero ASCII-36).
"""

from __future__ import annotations

from dataclasses import dataclass

INT64_MIN: int = -(1 << 63)
INT64_MAX: int = (1 << 63) - 1

BPS_SCALE: int = 10_000
WRITE_5M_BPS: int = 12_500
WRITE_1H_BPS: int = 20_000
HIT_BPS: int = 1_000
UNCACHED_BPS: int = 10_000
BATCH_50_BPS: int = 5_000
TTL_5M_SEC: int = 300
TTL_1H_SEC: int = 3_600

HAIKU_5_5_MAX_PROMPT_TOKENS: int = 100_000

GEMINI_JAN2027_2X_EPOCH_UTC: int = 1_798_761_600  # 2027-01-01T00:00:00Z
SECONDS_PER_HOUR: int = 3_600
SECONDS_PER_DAY: int = 86_400

DEEPSEEK_PEAK_WINDOW_1_START_SEC: int = 3_600   # 01:00:00 UTC
DEEPSEEK_PEAK_WINDOW_1_END_SEC: int = 14_400    # 04:00:00 UTC
DEEPSEEK_PEAK_WINDOW_2_START_SEC: int = 21_600  # 06:00:00 UTC
DEEPSEEK_PEAK_WINDOW_2_END_SEC: int = 36_000    # 10:00:00 UTC
DEEPSEEK_PEAK_BPS: int = 10_000
DEEPSEEK_OFFPEAK_BPS: int = 5_000


def require_int64(value: object, name: str) -> int:
    """Validate that value is a strict Python int (not bool) within signed int64 bounds."""
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{name} must be a strict int, got {type(value).__name__}")
    if value < INT64_MIN or value > INT64_MAX:
        raise OverflowError(f"{name}={value} exceeds signed int64 bounds [{INT64_MIN}, {INT64_MAX}]")
    return value


def require_nat64(value: object, name: str) -> int:
    """Validate that value is a non-negative signed int64 integer."""
    checked = require_int64(value, name)
    if checked < 0:
        raise ValueError(f"{name} must be >= 0, got {checked}")
    return checked


def require_bool(value: object, name: str) -> bool:
    """Validate that value is a strict bool."""
    if not isinstance(value, bool):
        raise TypeError(f"{name} must be a bool, got {type(value).__name__}")
    return value


def _checked_int64_result(value: int, context: str) -> int:
    if value < INT64_MIN or value > INT64_MAX:
        raise OverflowError(f"{context} overflowed signed int64 bounds: {value}")
    return value


def ceil_div_nat64(numerator: int, denominator: int) -> int:
    """Exact ceiling division for non-negative numerator and positive denominator."""
    num = require_nat64(numerator, "numerator")
    den = require_nat64(denominator, "denominator")
    if den == 0:
        raise ValueError("denominator must be > 0")
    return _checked_int64_result((num + den - 1) // den, "ceil_div_nat64")


# ---------------------------------------------------------------------------
# 1. Prompt Cache TTL Envelope (T1-T4) & Haiku 5.5 100k Prompt Cap
# ---------------------------------------------------------------------------

def cache_step_bps(
    ttl_sec: int,
    write_bps: int,
    hit_rate_bps: int,
    delta_sec: int,
    is_first: bool,
) -> int:
    """Mirror Lean cacheStepBps."""
    ttl = require_nat64(ttl_sec, "ttl_sec")
    w_bps = require_nat64(write_bps, "write_bps")
    h_bps = require_nat64(hit_rate_bps, "hit_rate_bps")
    d_sec = require_nat64(delta_sec, "delta_sec")
    first = require_bool(is_first, "is_first")
    if first:
        return w_bps
    if d_sec <= ttl:
        return h_bps
    return w_bps


def sim_cache_trace_bps(
    ttl_sec: int,
    write_bps: int,
    hit_rate_bps: int,
    delta_sec: int,
    n: int,
) -> int:
    """Mirror Lean simCacheTraceBps iteratively with int64 overflow checks."""
    ttl = require_nat64(ttl_sec, "ttl_sec")
    w_bps = require_nat64(write_bps, "write_bps")
    h_bps = require_nat64(hit_rate_bps, "hit_rate_bps")
    d_sec = require_nat64(delta_sec, "delta_sec")
    steps = require_nat64(n, "n")
    if steps == 0:
        return 0
    first_cost = cache_step_bps(ttl, w_bps, h_bps, d_sec, True)
    if steps == 1:
        return first_cost
    subsequent_step = cache_step_bps(ttl, w_bps, h_bps, d_sec, False)
    total = first_cost + (steps - 1) * subsequent_step
    return _checked_int64_result(total, "sim_cache_trace_bps")


def sim_cache_5m_bps(delta_sec: int, n: int) -> int:
    """Mirror Lean simCache5mBps (TTL=300s, write=12500 bps, hit=1000 bps)."""
    return sim_cache_trace_bps(TTL_5M_SEC, WRITE_5M_BPS, HIT_BPS, delta_sec, n)


def sim_cache_1h_bps(delta_sec: int, n: int) -> int:
    """Mirror Lean simCache1hBps (TTL=3600s, write=20000 bps, hit=1000 bps)."""
    return sim_cache_trace_bps(TTL_1H_SEC, WRITE_1H_BPS, HIT_BPS, delta_sec, n)


def sim_uncached_bps(n: int) -> int:
    """Mirror Lean simUncachedBps (10000 bps per call)."""
    steps = require_nat64(n, "n")
    return _checked_int64_result(steps * UNCACHED_BPS, "sim_uncached_bps")


def sim_batch_50_bps(n: int) -> int:
    """Mirror Lean simBatch50Bps (5000 bps per call)."""
    steps = require_nat64(n, "n")
    return _checked_int64_result(steps * BATCH_50_BPS, "sim_batch_50_bps")


def is_haiku_5_5_model(model_id: str) -> bool:
    """Detect Anthropic Claude Haiku 5.5 model identifiers."""
    if not isinstance(model_id, str):
        raise TypeError(f"model_id must be str, got {type(model_id).__name__}")
    normalized = model_id.strip().lower().replace("_", "-")
    return ("haiku-5.5" in normalized) or ("haiku-5-5" in normalized)


@dataclass(frozen=True)
class AnthropicCacheSelection:
    allowed: bool
    selected_mode: str
    selected_trace_bps: int
    trace_5m_bps: int
    trace_1h_bps: int
    trace_uncached_bps: int
    trace_batch_50_bps: int
    scaled_prompt_token_units: int
    reason_code: str


def select_anthropic_cache_mode(
    model_id: str,
    total_prompt_tokens: int,
    num_requests: int,
    delta_sec: int,
    allow_batch: bool = False,
) -> AnthropicCacheSelection:
    """Select minimum-cost Anthropic mode (Batch50 / Uncached / 5m / 1h) with Haiku 5.5 100k cap."""
    prompt_tokens = require_nat64(total_prompt_tokens, "total_prompt_tokens")
    steps = require_nat64(num_requests, "num_requests")
    d_sec = require_nat64(delta_sec, "delta_sec")
    batch_ok = require_bool(allow_batch, "allow_batch")

    t_5m = sim_cache_5m_bps(d_sec, steps)
    t_1h = sim_cache_1h_bps(d_sec, steps)
    t_uncached = sim_uncached_bps(steps)
    t_batch = sim_batch_50_bps(steps)

    if is_haiku_5_5_model(model_id) and prompt_tokens > HAIKU_5_5_MAX_PROMPT_TOKENS:
        return AnthropicCacheSelection(
            allowed=False,
            selected_mode="BLOCKED_HAIKU_5_5_PROMPT_CAP",
            selected_trace_bps=0,
            trace_5m_bps=t_5m,
            trace_1h_bps=t_1h,
            trace_uncached_bps=t_uncached,
            trace_batch_50_bps=t_batch,
            scaled_prompt_token_units=0,
            reason_code="HAIKU_5_5_100K_PROMPT_LIMIT_EXCEEDED",
        )

    candidates: list[tuple[int, int, str]] = [
        (t_uncached, 1, "UNCACHED"),
        (t_5m, 2, "CACHE_5M"),
        (t_1h, 3, "CACHE_1H"),
    ]
    if batch_ok:
        candidates.insert(0, (t_batch, 0, "BATCH_50"))

    best_bps, _tie_rank, best_mode = min(candidates)
    scaled_units = ceil_div_nat64(_checked_int64_result(prompt_tokens * best_bps, "prompt_tokens*best_bps"), BPS_SCALE)
    return AnthropicCacheSelection(
        allowed=True,
        selected_mode=best_mode,
        selected_trace_bps=best_bps,
        trace_5m_bps=t_5m,
        trace_1h_bps=t_1h,
        trace_uncached_bps=t_uncached,
        trace_batch_50_bps=t_batch,
        scaled_prompt_token_units=scaled_units,
        reason_code="OK",
    )


# ---------------------------------------------------------------------------
# 2. Storage Surcharge, CACHE_BYPASS & Gemini Explicit Cache (T5-T7, T14, T16)
# ---------------------------------------------------------------------------

def storage_surcharge_micro_usd(storage_micro_usd_per_hr: int, hold_hours: int) -> int:
    """Mirror Lean storageSurchargeMicroUsd."""
    rate = require_nat64(storage_micro_usd_per_hr, "storage_micro_usd_per_hr")
    hours = require_nat64(hold_hours, "hold_hours")
    return _checked_int64_result(rate * hours, "storage_surcharge_micro_usd")


def total_cached_cost_micro_usd(
    token_cached_micro_usd: int,
    storage_micro_usd_per_hr: int,
    hold_hours: int,
) -> int:
    """Mirror Lean totalCachedCostMicroUsd."""
    tok = require_nat64(token_cached_micro_usd, "token_cached_micro_usd")
    surcharge = storage_surcharge_micro_usd(storage_micro_usd_per_hr, hold_hours)
    return _checked_int64_result(tok + surcharge, "total_cached_cost_micro_usd")


def net_cache_savings_micro_usd(
    uncached_micro_usd: int,
    token_cached_micro_usd: int,
    storage_micro_usd_per_hr: int,
    hold_hours: int,
) -> int:
    """Mirror Lean netCacheSavingsMicroUsd."""
    uncached = require_nat64(uncached_micro_usd, "uncached_micro_usd")
    cached_total = total_cached_cost_micro_usd(token_cached_micro_usd, storage_micro_usd_per_hr, hold_hours)
    return _checked_int64_result(uncached - cached_total, "net_cache_savings_micro_usd")


def should_cache_bypass(
    uncached_micro_usd: int,
    token_cached_micro_usd: int,
    storage_micro_usd_per_hr: int,
    hold_hours: int,
) -> bool:
    """Mirror Lean shouldCacheBypass (true iff netCacheSavingsMicroUsd <= 0)."""
    savings = net_cache_savings_micro_usd(
        uncached_micro_usd,
        token_cached_micro_usd,
        storage_micro_usd_per_hr,
        hold_hours,
    )
    return savings <= 0


def routed_effective_cost_micro_usd(
    uncached_micro_usd: int,
    token_cached_micro_usd: int,
    storage_micro_usd_per_hr: int,
    hold_hours: int,
) -> int:
    """Mirror Lean routedEffectiveCostMicroUsd."""
    uncached = require_nat64(uncached_micro_usd, "uncached_micro_usd")
    if should_cache_bypass(uncached, token_cached_micro_usd, storage_micro_usd_per_hr, hold_hours):
        return uncached
    return total_cached_cost_micro_usd(token_cached_micro_usd, storage_micro_usd_per_hr, hold_hours)


def implicit_zero_storage_scaled_cost_3600(expected_hits: int, p_in: int) -> int:
    """Mirror Lean implicitZeroStorageScaledCost3600."""
    hits = require_nat64(expected_hits, "expected_hits")
    pin = require_nat64(p_in, "p_in")
    return _checked_int64_result(hits * pin * SECONDS_PER_HOUR, "implicit_zero_storage_scaled_cost_3600")


def explicit_context_cache_scaled_cost_3600(
    expected_hits: int,
    p_hit: int,
    storage_hr: int,
    ttl_seconds: int,
) -> int:
    """Mirror Lean explicitContextCacheScaledCost3600."""
    hits = require_nat64(expected_hits, "expected_hits")
    phit = require_nat64(p_hit, "p_hit")
    shr = require_nat64(storage_hr, "storage_hr")
    ttl = require_nat64(ttl_seconds, "ttl_seconds")
    total = hits * phit * SECONDS_PER_HOUR + shr * ttl
    return _checked_int64_result(total, "explicit_context_cache_scaled_cost_3600")


def should_use_gemini_explicit_cache(
    expected_hits: int,
    p_in: int,
    p_hit: int,
    storage_hr: int,
    ttl_seconds: int,
) -> bool:
    """Mirror Lean shouldUseGeminiExplicitCache using saturating Nat subtraction on (p_in - p_hit)."""
    hits = require_nat64(expected_hits, "expected_hits")
    pin = require_nat64(p_in, "p_in")
    phit = require_nat64(p_hit, "p_hit")
    shr = require_nat64(storage_hr, "storage_hr")
    ttl = require_nat64(ttl_seconds, "ttl_seconds")
    diff_nat = pin - phit if pin >= phit else 0
    lhs = _checked_int64_result(shr * ttl, "storage_hr*ttl_seconds")
    rhs = _checked_int64_result(hits * diff_nat * SECONDS_PER_HOUR, "expected_hits*diff*3600")
    return lhs < rhs


def is_gemini_jan2027_2x_active(epoch_utc_sec: int) -> bool:
    """Return True when epoch_utc_sec >= 1798761600 (2027-01-01T00:00:00Z 2x cliff)."""
    epoch = require_nat64(epoch_utc_sec, "epoch_utc_sec")
    return epoch >= GEMINI_JAN2027_2X_EPOCH_UTC


@dataclass(frozen=True)
class GeminiExplicitCacheDecision:
    use_explicit_cache: bool
    cache_bypass: bool
    jan2027_2x_transition_flag: bool
    tariff_multiplier: int
    effective_p_in_micro_usd: int
    effective_p_hit_micro_usd: int
    implicit_scaled_cost_3600: int
    explicit_scaled_cost_3600: int
    routed_scaled_cost_3600: int


def evaluate_gemini_explicit_cache_gate(
    expected_hits: int,
    base_p_in_micro_usd: int,
    base_p_hit_micro_usd: int,
    storage_hr_micro_usd: int,
    ttl_seconds: int,
    epoch_utc_sec: int,
) -> GeminiExplicitCacheDecision:
    """Evaluate Gemini Explicit Context Caching 3600-scaled break-even + Jan 1 2027 2x cliff."""
    hits = require_nat64(expected_hits, "expected_hits")
    base_in = require_nat64(base_p_in_micro_usd, "base_p_in_micro_usd")
    base_hit = require_nat64(base_p_hit_micro_usd, "base_p_hit_micro_usd")
    shr = require_nat64(storage_hr_micro_usd, "storage_hr_micro_usd")
    ttl = require_nat64(ttl_seconds, "ttl_seconds")
    jan2027_flag = is_gemini_jan2027_2x_active(epoch_utc_sec)
    mult = 2 if jan2027_flag else 1
    eff_in = _checked_int64_result(base_in * mult, "effective_p_in_micro_usd")
    eff_hit = _checked_int64_result(base_hit * mult, "effective_p_hit_micro_usd")

    implicit_3600 = implicit_zero_storage_scaled_cost_3600(hits, eff_in)
    explicit_3600 = explicit_context_cache_scaled_cost_3600(hits, eff_hit, shr, ttl)
    use_explicit = should_use_gemini_explicit_cache(hits, eff_in, eff_hit, shr, ttl)
    bypass = not use_explicit
    routed_3600 = explicit_3600 if use_explicit else implicit_3600
    return GeminiExplicitCacheDecision(
        use_explicit_cache=use_explicit,
        cache_bypass=bypass,
        jan2027_2x_transition_flag=jan2027_flag,
        tariff_multiplier=mult,
        effective_p_in_micro_usd=eff_in,
        effective_p_hit_micro_usd=eff_hit,
        implicit_scaled_cost_3600=implicit_3600,
        explicit_scaled_cost_3600=explicit_3600,
        routed_scaled_cost_3600=routed_3600,
    )


# ---------------------------------------------------------------------------
# 3. Server-Side Built-in Tool Surcharge Gate (T8-T10)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class BuiltinToolTariffSpec:
    provider: str
    tool_name: str
    free_daily_limit: int
    fee_micro_usd_per_call: int


BUILTIN_TOOL_TARIFF_SPECS: dict[tuple[str, str], BuiltinToolTariffSpec] = {
    ("openai", "web_search"): BuiltinToolTariffSpec("openai", "web_search", 0, 10_000),
    ("openai", "web_search_preview_non_reasoning"): BuiltinToolTariffSpec(
        "openai", "web_search_preview_non_reasoning", 0, 25_000
    ),
    ("anthropic", "web_search"): BuiltinToolTariffSpec("anthropic", "web_search", 0, 10_000),
    ("gemini", "grounding"): BuiltinToolTariffSpec("gemini", "grounding", 500, 35_000),
    ("gemini", "web_search"): BuiltinToolTariffSpec("gemini", "web_search", 500, 35_000),
    ("deepseek", "web_search"): BuiltinToolTariffSpec("deepseek", "web_search", 0, 10_000),
}


def allow_builtin_tool_call(used_today: int, free_limit: int, zero_card_lock: bool) -> bool:
    """Mirror Lean allowBuiltinToolCall."""
    used = require_nat64(used_today, "used_today")
    limit = require_nat64(free_limit, "free_limit")
    locked = require_bool(zero_card_lock, "zero_card_lock")
    if used < limit:
        return True
    return not locked


def step_overage_micro_usd(
    used_today: int,
    free_limit: int,
    zero_card_lock: bool,
    fee_micro_usd: int,
) -> int:
    """Mirror Lean stepOverageMicroUsd."""
    used = require_nat64(used_today, "used_today")
    limit = require_nat64(free_limit, "free_limit")
    locked = require_bool(zero_card_lock, "zero_card_lock")
    fee = require_nat64(fee_micro_usd, "fee_micro_usd")
    if not allow_builtin_tool_call(used, limit, locked):
        return 0
    if used < limit:
        return 0
    return fee


def next_used_count(used_today: int, free_limit: int, zero_card_lock: bool) -> int:
    """Mirror Lean nextUsedCount."""
    used = require_nat64(used_today, "used_today")
    limit = require_nat64(free_limit, "free_limit")
    locked = require_bool(zero_card_lock, "zero_card_lock")
    if allow_builtin_tool_call(used, limit, locked):
        return _checked_int64_result(used + 1, "next_used_count")
    return used


def trace_overage_micro_usd(
    used_today: int,
    free_limit: int,
    zero_card_lock: bool,
    fee_micro_usd: int,
    num_requests: int,
) -> int:
    """Mirror Lean traceOverageMicroUsd iteratively over num_requests steps."""
    curr_used = require_nat64(used_today, "used_today")
    limit = require_nat64(free_limit, "free_limit")
    locked = require_bool(zero_card_lock, "zero_card_lock")
    fee = require_nat64(fee_micro_usd, "fee_micro_usd")
    steps = require_nat64(num_requests, "num_requests")
    total_overage = 0
    for _ in range(steps):
        total_overage = _checked_int64_result(
            total_overage + step_overage_micro_usd(curr_used, limit, locked, fee),
            "trace_overage_micro_usd",
        )
        curr_used = next_used_count(curr_used, limit, locked)
    return total_overage


@dataclass(frozen=True)
class BuiltinToolSurchargeDecision:
    allowed: bool
    provider: str
    tool_name: str
    used_today: int
    free_limit: int
    zero_card_lock: bool
    step_overage_micro_usd: int
    next_used_today: int
    reason_code: str


def evaluate_builtin_tool_surcharge_gate(
    provider: str,
    tool_name: str,
    used_today: int,
    zero_card_lock: bool = True,
    free_limit_override: int | None = None,
    fee_micro_usd_override: int | None = None,
) -> BuiltinToolSurchargeDecision:
    """Fail-closed built-in web_search / grounding surcharge gate for OpenAI, Anthropic, Gemini, DeepSeek."""
    if not isinstance(provider, str) or not isinstance(tool_name, str):
        raise TypeError("provider and tool_name must be str")
    used = require_nat64(used_today, "used_today")
    locked = require_bool(zero_card_lock, "zero_card_lock")
    key = (provider.strip().lower(), tool_name.strip().lower())
    spec = BUILTIN_TOOL_TARIFF_SPECS.get(key)
    if spec is None:
        return BuiltinToolSurchargeDecision(
            allowed=False,
            provider=key[0],
            tool_name=key[1],
            used_today=used,
            free_limit=0,
            zero_card_lock=locked,
            step_overage_micro_usd=0,
            next_used_today=used,
            reason_code="UNKNOWN_PROVIDER_OR_BUILTIN_TOOL_FAIL_CLOSED",
        )

    limit = spec.free_daily_limit if free_limit_override is None else require_nat64(free_limit_override, "free_limit_override")
    fee = spec.fee_micro_usd_per_call if fee_micro_usd_override is None else require_nat64(fee_micro_usd_override, "fee_micro_usd_override")
    allowed = allow_builtin_tool_call(used, limit, locked)
    overage = step_overage_micro_usd(used, limit, locked, fee)
    nxt = next_used_count(used, limit, locked)
    if not allowed:
        reason = "BLOCKED_ZERO_CARD_LOCK_QUOTA_EXHAUSTED"
    elif overage == 0:
        reason = "ALLOWED_WITHIN_FREE_QUOTA"
    else:
        reason = "ALLOWED_PAID_SURCHARGE"
    return BuiltinToolSurchargeDecision(
        allowed=allowed,
        provider=key[0],
        tool_name=key[1],
        used_today=used,
        free_limit=limit,
        zero_card_lock=locked,
        step_overage_micro_usd=overage,
        next_used_today=nxt,
        reason_code=reason,
    )


# ---------------------------------------------------------------------------
# 4. DeepSeek UTC Peak [01:00, 04:00) & [06:00, 10:00) vs Off-Peak 5000 bps
# ---------------------------------------------------------------------------

def is_deepseek_utc_peak_dual_band(epoch_utc_sec: int) -> bool:
    """Return True in DeepSeek UTC peak windows [01:00, 04:00) and [06:00, 10:00), else False."""
    epoch = require_nat64(epoch_utc_sec, "epoch_utc_sec")
    sec_of_day = epoch % SECONDS_PER_DAY
    in_band_1 = DEEPSEEK_PEAK_WINDOW_1_START_SEC <= sec_of_day < DEEPSEEK_PEAK_WINDOW_1_END_SEC
    in_band_2 = DEEPSEEK_PEAK_WINDOW_2_START_SEC <= sec_of_day < DEEPSEEK_PEAK_WINDOW_2_END_SEC
    return in_band_1 or in_band_2


def deepseek_tariff_multiplier_bps(epoch_utc_sec: int) -> int:
    """Return 10000 bps during DeepSeek UTC peak bands and 5000 bps off-peak."""
    return DEEPSEEK_PEAK_BPS if is_deepseek_utc_peak_dual_band(epoch_utc_sec) else DEEPSEEK_OFFPEAK_BPS


def apply_deepseek_utc_tariff_micro_usd(base_micro_usd: int, epoch_utc_sec: int) -> int:
    """Compute ceiling-rounded DeepSeek micro-USD cost under UTC peak/off-peak bps multiplier."""
    base = require_nat64(base_micro_usd, "base_micro_usd")
    bps = deepseek_tariff_multiplier_bps(epoch_utc_sec)
    return ceil_div_nat64(_checked_int64_result(base * bps, "base_micro_usd*bps"), BPS_SCALE)


# ---------------------------------------------------------------------------
# 5. First-Monday Monthly Cohort & Silent-Rejection Bound (T11-T13, T15)
# ---------------------------------------------------------------------------

def cohort_cutoff_timestamp(t_prev: int, t_next: int, period_days: int, t: int) -> int:
    """Mirror Lean cohortCutoffTimestamp."""
    prev_ts = require_nat64(t_prev, "t_prev")
    next_ts = require_nat64(t_next, "t_next")
    period = require_nat64(period_days, "period_days")
    obs_t = require_nat64(t, "t")
    if obs_t <= prev_ts:
        return prev_ts
    if obs_t <= next_ts:
        return next_ts
    return _checked_int64_result(next_ts + period, "cohort_cutoff_timestamp")


def cohort_decision_day(
    t_prev: int,
    t_next: int,
    period_days: int,
    review_sla: int,
    t: int,
) -> int:
    """Mirror Lean cohortDecisionDay."""
    cutoff = cohort_cutoff_timestamp(t_prev, t_next, period_days, t)
    sla = require_nat64(review_sla, "review_sla")
    return _checked_int64_result(cutoff + sla, "cohort_decision_day")


def cohort_decision_delay(
    t_prev: int,
    t_next: int,
    period_days: int,
    review_sla: int,
    t1: int,
    t2: int,
) -> int:
    """Mirror Lean cohortDecisionDelay."""
    d1 = cohort_decision_day(t_prev, t_next, period_days, review_sla, t1)
    d2 = cohort_decision_day(t_prev, t_next, period_days, review_sla, t2)
    return _checked_int64_result(d2 - d1, "cohort_decision_delay")


def misclass_bound_by_duration(
    init_bound_bps: int,
    step_decay_bps: int,
    duration_steps: int,
) -> int:
    """Mirror Lean misclassBoundByDuration with saturating Nat subtraction."""
    init_b = require_nat64(init_bound_bps, "init_bound_bps")
    decay = require_nat64(step_decay_bps, "step_decay_bps")
    dur = require_nat64(duration_steps, "duration_steps")
    total_decay = _checked_int64_result(dur * decay, "duration_steps*step_decay_bps")
    return init_b - total_decay if init_b > total_decay else 0


def silent_reject_false_class_bound_bps(
    init_bound_bps: int,
    step_decay_bps: int,
    t_prev: int,
    t: int,
) -> int:
    """Mirror Lean silentRejectFalseClassBoundBps."""
    init_b = require_nat64(init_bound_bps, "init_bound_bps")
    decay = require_nat64(step_decay_bps, "step_decay_bps")
    prev_ts = require_nat64(t_prev, "t_prev")
    obs_t = require_nat64(t, "t")
    elapsed = obs_t - prev_ts if obs_t >= prev_ts else 0
    return misclass_bound_by_duration(init_b, decay, elapsed)


def _days_from_civil(year: int, month: int, day: int) -> int:
    """Deterministic Howard Hinnant civil-to-epoch-days (1970-01-01 -> 0)."""
    y = require_int64(year, "year")
    m = require_int64(month, "month")
    d = require_int64(day, "day")
    if m < 1 or m > 12:
        raise ValueError(f"month must be in 1..12, got {m}")
    if d < 1 or d > 31:
        raise ValueError(f"day must be in 1..31, got {d}")
    y_adj = y - (1 if m <= 2 else 0)
    era = y_adj // 400
    yoe = y_adj - era * 400
    m_adj = m - 3 if m > 2 else m + 9
    doy = (153 * m_adj + 2) // 5 + d - 1
    doe = yoe * 365 + yoe // 4 - yoe // 100 + doy
    return era * 146_097 + doe - 719_468


def first_monday_day_of_month(year: int, month: int) -> int:
    """Return 1-indexed day-of-month (1..7) of the First Monday for (year, month)."""
    days_first = _days_from_civil(year, month, 1)
    # 1970-01-01 was Thursday (Monday = 0 in (days + 3) % 7).
    weekday_mon0 = (days_first + 3) % 7
    offset = (7 - weekday_mon0) % 7
    return 1 + offset


def first_monday_midnight_epoch_utc(year: int, month: int) -> int:
    """Return UTC midnight epoch seconds for the First Monday of (year, month)."""
    dom = first_monday_day_of_month(year, month)
    epoch_days = _days_from_civil(year, month, dom)
    epoch_sec = _checked_int64_result(epoch_days * SECONDS_PER_DAY, "first_monday_midnight_epoch_utc")
    if epoch_sec < 0:
        raise ValueError(f"First Monday for {year}-{month:02d} precedes Unix epoch")
    return epoch_sec


# ---------------------------------------------------------------------------
# 6. Unified CacheTtlToolSurchargeGuard Facade
# ---------------------------------------------------------------------------

class CacheTtlToolSurchargeGuard:
    """Unified deterministic int64 guard across TTL, Storage, Tool Surcharge, DeepSeek Peak, and Cohort gates."""

    def __init__(self, zero_card_lock: bool = True) -> None:
        self.zero_card_lock: bool = require_bool(zero_card_lock, "zero_card_lock")

    def select_anthropic_mode(
        self,
        model_id: str,
        total_prompt_tokens: int,
        num_requests: int,
        delta_sec: int,
        allow_batch: bool = False,
    ) -> AnthropicCacheSelection:
        return select_anthropic_cache_mode(
            model_id=model_id,
            total_prompt_tokens=total_prompt_tokens,
            num_requests=num_requests,
            delta_sec=delta_sec,
            allow_batch=allow_batch,
        )

    def evaluate_storage_bypass(
        self,
        uncached_micro_usd: int,
        token_cached_micro_usd: int,
        storage_micro_usd_per_hr: int,
        hold_hours: int,
    ) -> tuple[bool, int, int]:
        bypass = should_cache_bypass(
            uncached_micro_usd,
            token_cached_micro_usd,
            storage_micro_usd_per_hr,
            hold_hours,
        )
        routed = routed_effective_cost_micro_usd(
            uncached_micro_usd,
            token_cached_micro_usd,
            storage_micro_usd_per_hr,
            hold_hours,
        )
        savings = net_cache_savings_micro_usd(
            uncached_micro_usd,
            token_cached_micro_usd,
            storage_micro_usd_per_hr,
            hold_hours,
        )
        return bypass, routed, savings

    def evaluate_gemini_cache(
        self,
        expected_hits: int,
        base_p_in_micro_usd: int,
        base_p_hit_micro_usd: int,
        storage_hr_micro_usd: int,
        ttl_seconds: int,
        epoch_utc_sec: int,
    ) -> GeminiExplicitCacheDecision:
        return evaluate_gemini_explicit_cache_gate(
            expected_hits=expected_hits,
            base_p_in_micro_usd=base_p_in_micro_usd,
            base_p_hit_micro_usd=base_p_hit_micro_usd,
            storage_hr_micro_usd=storage_hr_micro_usd,
            ttl_seconds=ttl_seconds,
            epoch_utc_sec=epoch_utc_sec,
        )

    def evaluate_tool_surcharge(
        self,
        provider: str,
        tool_name: str,
        used_today: int,
        free_limit_override: int | None = None,
        fee_micro_usd_override: int | None = None,
    ) -> BuiltinToolSurchargeDecision:
        return evaluate_builtin_tool_surcharge_gate(
            provider=provider,
            tool_name=tool_name,
            used_today=used_today,
            zero_card_lock=self.zero_card_lock,
            free_limit_override=free_limit_override,
            fee_micro_usd_override=fee_micro_usd_override,
        )

    def evaluate_deepseek_tariff(self, base_micro_usd: int, epoch_utc_sec: int) -> tuple[bool, int, int]:
        peak = is_deepseek_utc_peak_dual_band(epoch_utc_sec)
        bps = deepseek_tariff_multiplier_bps(epoch_utc_sec)
        cost = apply_deepseek_utc_tariff_micro_usd(base_micro_usd, epoch_utc_sec)
        return peak, bps, cost


__all__ = [
    "AnthropicCacheSelection",
    "BPS_SCALE",
    "BUILTIN_TOOL_TARIFF_SPECS",
    "BATCH_50_BPS",
    "BuiltinToolSurchargeDecision",
    "BuiltinToolTariffSpec",
    "CacheTtlToolSurchargeGuard",
    "DEEPSEEK_OFFPEAK_BPS",
    "DEEPSEEK_PEAK_BPS",
    "DEEPSEEK_PEAK_WINDOW_1_END_SEC",
    "DEEPSEEK_PEAK_WINDOW_1_START_SEC",
    "DEEPSEEK_PEAK_WINDOW_2_END_SEC",
    "DEEPSEEK_PEAK_WINDOW_2_START_SEC",
    "GEMINI_JAN2027_2X_EPOCH_UTC",
    "GeminiExplicitCacheDecision",
    "HAIKU_5_5_MAX_PROMPT_TOKENS",
    "HIT_BPS",
    "INT64_MAX",
    "INT64_MIN",
    "SECONDS_PER_DAY",
    "SECONDS_PER_HOUR",
    "TTL_1H_SEC",
    "TTL_5M_SEC",
    "UNCACHED_BPS",
    "WRITE_1H_BPS",
    "WRITE_5M_BPS",
    "allow_builtin_tool_call",
    "apply_deepseek_utc_tariff_micro_usd",
    "cache_step_bps",
    "ceil_div_nat64",
    "cohort_cutoff_timestamp",
    "cohort_decision_day",
    "cohort_decision_delay",
    "deepseek_tariff_multiplier_bps",
    "evaluate_builtin_tool_surcharge_gate",
    "evaluate_gemini_explicit_cache_gate",
    "explicit_context_cache_scaled_cost_3600",
    "first_monday_day_of_month",
    "first_monday_midnight_epoch_utc",
    "implicit_zero_storage_scaled_cost_3600",
    "is_deepseek_utc_peak_dual_band",
    "is_gemini_jan2027_2x_active",
    "is_haiku_5_5_model",
    "misclass_bound_by_duration",
    "net_cache_savings_micro_usd",
    "next_used_count",
    "require_bool",
    "require_int64",
    "require_nat64",
    "routed_effective_cost_micro_usd",
    "select_anthropic_cache_mode",
    "should_cache_bypass",
    "should_use_gemini_explicit_cache",
    "silent_reject_false_class_bound_bps",
    "sim_batch_50_bps",
    "sim_cache_1h_bps",
    "sim_cache_5m_bps",
    "sim_cache_trace_bps",
    "sim_uncached_bps",
    "step_overage_micro_usd",
    "storage_surcharge_micro_usd",
    "total_cached_cost_micro_usd",
    "trace_overage_micro_usd",
]
