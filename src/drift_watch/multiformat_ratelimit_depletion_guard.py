# SPDX-License-Identifier: MIT
"""Multi-format HTTP rate-limit header normalizer and coupled multi-window quota depletion guard.

Unifies 7 live API rate-limit header and reset dialects into exact integer milliseconds:
1. Go duration dual-window headers (e.g., '2h45m12.34s', '2m59.56s', '12ms')
2. Float-delta headers with implicit unbounded max-output reservation cliff (16,384 tokens when unset)
3. Silent HTTP 200 + HTTP 429 Unix-epoch-millisecond reset headers with 10-USD credit RPD cliff (50 vs 1,000 RPD)
4. Silent HTTP 200 + America/Los_Angeles midnight RPD reset + RetryInfo 'retryDelay' payload
5. Sliding RPM coupled with non-replenishing monthly trial hard cap (1,000 calls/month)
6. Classic X-RateLimit-Reset auto-disambiguating delta seconds vs Unix epoch seconds vs Unix epoch milliseconds
7. IETF draft-ietf-httpapi-ratelimit-headers structured RateLimit / RateLimit-Policy fields

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID: 0009-0008-9737-4477)
Hygiene: Zero external dependencies, zero ast.Assert (python3 -O safe), zero ASCII-36 (USD text only).
"""

from __future__ import annotations

from dataclasses import dataclass
import datetime as dt
from decimal import Decimal, InvalidOperation, ROUND_CEILING
from fractions import Fraction
import hashlib
import json
import re
from typing import Dict, List, Mapping, Optional, Sequence, Tuple
from zoneinfo import ZoneInfo

PACIFIC_TZ = ZoneInfo("America/Los_Angeles")
DEFAULT_UNBOUNDED_OUTPUT_RESERVATION = 16384
DEFAULT_MAX_BACKOFF_MS = 86_400_000  # 24 hours ceiling against malformed epoch-as-delta headers

_GO_UNIT_TO_MS: Dict[str, Fraction] = {
    "h": Fraction(3_600_000, 1),
    "m": Fraction(60_000, 1),
    "s": Fraction(1_000, 1),
    "ms": Fraction(1, 1),
    "us": Fraction(1, 1_000),
    "µs": Fraction(1, 1_000),
    "ns": Fraction(1, 1_000_000),
}
_GO_TOKEN_RE = re.compile(r"(\d+(?:\.\d+)?)(ns|us|µs|ms|h|m|s)")
_IETF_KV_RE = re.compile(r"\b([qrtw])\s*=\s*(\d+)\b")


@dataclass(frozen=True)
class NormalizedQuotaWindow:
    window_name: str
    remaining_units: int
    limit_units: Optional[int]
    reset_after_ms: int
    dialect: str


@dataclass(frozen=True)
class DepletionGuardDecision:
    verdict: str  # 'ADMIT' | 'THROTTLE_WAIT_FOR_RESET' | 'BLOCK_INSUFFICIENT_QUOTA'
    bottleneck_window: Optional[str]
    wait_ms: int
    effective_request_tokens: int
    min_tte_ms: Optional[int]
    windows: Tuple[NormalizedQuotaWindow, ...]
    receipt_sha256: str


def parse_go_duration_ms(raw: str) -> int:
    """Parse a Go time.Duration string (e.g., '2m59.56s', '12ms', '1h2m3.5s') into ceiling integer milliseconds."""
    s = str(raw or "").strip()
    if not s:
        raise ValueError("Empty Go duration string")
    if s == "0":
        return 0
    if s.startswith("-"):
        return 0
    pos = 0
    total_ms = Fraction(0, 1)
    matches = list(_GO_TOKEN_RE.finditer(s))
    if not matches:
        # Fallback: plain numeric seconds
        return _parse_nonneg_seconds_to_ms(s)
    for m in matches:
        if m.start() != pos:
            raise ValueError(f"Malformed Go duration segment in {raw!r} at index {pos}")
        pos = m.end()
        num_str, unit = m.group(1), m.group(2)
        val = Fraction(Decimal(num_str))
        total_ms += val * _GO_UNIT_TO_MS[unit]
    if pos != len(s):
        raise ValueError(f"Trailing characters in Go duration {raw!r}")
    # Ceiling integer milliseconds
    q, r = divmod(total_ms.numerator, total_ms.denominator)
    return q + (1 if r > 0 else 0)


def _parse_nonneg_seconds_to_ms(raw: str) -> int:
    s = str(raw or "").strip()
    if s.endswith("s") and not s.endswith("ms"):
        s = s[:-1].strip()
    try:
        dec = Decimal(s)
    except InvalidOperation as exc:
        raise ValueError(f"Invalid numeric duration {raw!r}") from exc
    if dec <= 0:
        return 0
    ms_dec = (dec * Decimal(1000)).to_integral_value(rounding=ROUND_CEILING)
    return int(ms_dec)


def disambiguate_numeric_reset_ms(
    raw_value: str,
    now_epoch_ms: int,
    max_backoff_ms: int = DEFAULT_MAX_BACKOFF_MS,
) -> int:
    """Normalize delta-seconds, Unix-epoch-seconds, or Unix-epoch-milliseconds safely without 56-year sleeps."""
    if now_epoch_ms < 0:
        raise ValueError("now_epoch_ms must be non-negative")
    if max_backoff_ms <= 0:
        raise ValueError("max_backoff_ms must be positive")
    s = str(raw_value or "").strip()
    if not s:
        raise ValueError("Empty numeric reset header")
    try:
        dec = Decimal(s)
    except InvalidOperation as exc:
        raise ValueError(f"Non-numeric reset value {raw_value!r}") from exc
    if dec <= 0:
        return 0

    # Epoch milliseconds (>= 10^12, i.e., post-2001 in ms)
    if dec >= Decimal("1000000000000"):
        target_ms = int(dec.to_integral_value(rounding=ROUND_CEILING))
        delta = max(0, target_ms - now_epoch_ms)
        return min(delta, max_backoff_ms)

    # Epoch seconds (10^9 <= x < 10^12)
    if dec >= Decimal("1000000000"):
        target_ms = int((dec * Decimal(1000)).to_integral_value(rounding=ROUND_CEILING))
        delta = max(0, target_ms - now_epoch_ms)
        return min(delta, max_backoff_ms)

    # Relative delta seconds
    delta_ms = int((dec * Decimal(1000)).to_integral_value(rounding=ROUND_CEILING))
    return min(max(0, delta_ms), max_backoff_ms)


def next_pacific_midnight_reset_ms(now_epoch_ms: int) -> int:
    """Compute exact milliseconds until next 00:00:00 America/Los_Angeles (DST-aware PST/PDT)."""
    now_utc = dt.datetime.fromtimestamp(now_epoch_ms / 1000.0, tz=dt.timezone.utc)
    now_pac = now_utc.astimezone(PACIFIC_TZ)
    next_day = now_pac.date() + dt.timedelta(days=1)
    next_midnight_pac = dt.datetime(
        next_day.year,
        next_day.month,
        next_day.day,
        0,
        0,
        0,
        tzinfo=PACIFIC_TZ,
    )
    target_ms = int(round(next_midnight_pac.timestamp() * 1000))
    return max(0, target_ms - now_epoch_ms)


def next_utc_midnight_reset_ms(now_epoch_ms: int) -> int:
    """Compute exact milliseconds until next 00:00:00 UTC."""
    day_ms = 86_400_000
    rem = now_epoch_ms % day_ms
    return day_ms - rem if rem > 0 else day_ms


def compute_openrouter_free_rpd_limit(credit_balance_micro_usd: int) -> int:
    """Model the 10.00 USD credit balance cliff: 1,000 RPD when >= 10 USD, else 50 RPD."""
    ten_usd_micro = 10_000_000
    return 1000 if credit_balance_micro_usd >= ten_usd_micro else 50


def effective_token_reservation(
    prompt_tokens: int,
    explicit_max_completion_tokens: Optional[int],
    unbounded_default_tokens: int = DEFAULT_UNBOUNDED_OUTPUT_RESERVATION,
) -> int:
    """Compute server-side pre-dispatch token reservation (preventing 16K unbounded completion 429s)."""
    if prompt_tokens < 0:
        raise ValueError("prompt_tokens must be non-negative")
    if explicit_max_completion_tokens is None:
        return prompt_tokens + max(0, unbounded_default_tokens)
    if explicit_max_completion_tokens < 0:
        raise ValueError("explicit_max_completion_tokens must be non-negative")
    return prompt_tokens + explicit_max_completion_tokens


def normalize_provider_headers(
    provider: str,
    headers: Mapping[str, str],
    now_epoch_ms: int,
    *,
    retry_info_delay: Optional[str] = None,
    local_daily_used: int = 0,
    local_monthly_used: int = 0,
    credit_balance_micro_usd: int = 0,
    monthly_hard_cap: int = 1000,
    daily_default_cap: int = 250,
    max_backoff_ms: int = DEFAULT_MAX_BACKOFF_MS,
) -> Tuple[NormalizedQuotaWindow, ...]:
    """Normalize heterogeneous HTTP headers across 7 provider dialects into canonical NormalizedQuotaWindow records."""
    prov = provider.strip().lower()
    h = {str(k).strip().lower(): str(v).strip() for k, v in headers.items()}
    windows: List[NormalizedQuotaWindow] = []

    if prov == "groq":
        if "x-ratelimit-remaining-requests" in h:
            rem_r = max(0, int(h["x-ratelimit-remaining-requests"]))
            lim_r = int(h["x-ratelimit-limit-requests"]) if "x-ratelimit-limit-requests" in h else None
            rst_r = parse_go_duration_ms(h.get("x-ratelimit-reset-requests", "0s"))
            windows.append(NormalizedQuotaWindow("rpd", rem_r, lim_r, min(rst_r, max_backoff_ms), "go_duration_dual"))
        if "x-ratelimit-remaining-tokens" in h:
            rem_t = max(0, int(h["x-ratelimit-remaining-tokens"]))
            lim_t = int(h["x-ratelimit-limit-tokens"]) if "x-ratelimit-limit-tokens" in h else None
            rst_t = parse_go_duration_ms(h.get("x-ratelimit-reset-tokens", "0s"))
            windows.append(NormalizedQuotaWindow("tpm", rem_t, lim_t, min(rst_t, max_backoff_ms), "go_duration_dual"))
        return tuple(windows)

    if prov == "cerebras":
        if "x-ratelimit-remaining-requests-day" in h:
            rem_r = max(0, int(h["x-ratelimit-remaining-requests-day"]))
            lim_r = int(h["x-ratelimit-limit-requests-day"]) if "x-ratelimit-limit-requests-day" in h else None
            rst_r = disambiguate_numeric_reset_ms(h.get("x-ratelimit-reset-requests-day", "0"), now_epoch_ms, max_backoff_ms)
            windows.append(NormalizedQuotaWindow("rpd", rem_r, lim_r, rst_r, "float_delta_reservation"))
        if "x-ratelimit-remaining-tokens-minute" in h:
            rem_t = max(0, int(h["x-ratelimit-remaining-tokens-minute"]))
            lim_t = int(h["x-ratelimit-limit-tokens-minute"]) if "x-ratelimit-limit-tokens-minute" in h else None
            rst_t = disambiguate_numeric_reset_ms(h.get("x-ratelimit-reset-tokens-minute", "0"), now_epoch_ms, max_backoff_ms)
            windows.append(NormalizedQuotaWindow("tpm", rem_t, lim_t, rst_t, "float_delta_reservation"))
        return tuple(windows)

    if prov == "openrouter":
        rpd_cap = compute_openrouter_free_rpd_limit(credit_balance_micro_usd)
        rem_rpd = int(h["x-ratelimit-remaining"]) if "x-ratelimit-remaining" in h else max(0, rpd_cap - local_daily_used)
        if "x-ratelimit-reset" in h:
            rst_ms = disambiguate_numeric_reset_ms(h["x-ratelimit-reset"], now_epoch_ms, max_backoff_ms)
        else:
            rst_ms = min(next_utc_midnight_reset_ms(now_epoch_ms), max_backoff_ms)
        windows.append(NormalizedQuotaWindow("rpd", max(0, rem_rpd), rpd_cap, rst_ms, "epoch_ms_credit_tier"))
        return tuple(windows)

    if prov in ("google_ai_studio", "pacific_rpd"):
        pac_rst = min(next_pacific_midnight_reset_ms(now_epoch_ms), max_backoff_ms)
        rem_rpd = max(0, daily_default_cap - local_daily_used)
        if retry_info_delay:
            retry_ms = min(parse_go_duration_ms(retry_info_delay), max_backoff_ms)
            windows.append(NormalizedQuotaWindow("rpm_backoff", 0, None, retry_ms, "pacific_midnight_silent200"))
        elif "retry-after" in h:
            retry_ms = disambiguate_numeric_reset_ms(h["retry-after"], now_epoch_ms, max_backoff_ms)
            windows.append(NormalizedQuotaWindow("rpm_backoff", 0, None, retry_ms, "pacific_midnight_silent200"))
        windows.append(NormalizedQuotaWindow("rpd", rem_rpd, daily_default_cap, pac_rst, "pacific_midnight_silent200"))
        return tuple(windows)

    if prov == "cohere_trial":
        rem_month = max(0, monthly_hard_cap - local_monthly_used)
        # 30-day rolling/calendar conservatively modeled at max_backoff_ms horizon for pacing
        windows.append(NormalizedQuotaWindow("monthly_trial", rem_month, monthly_hard_cap, max_backoff_ms, "monthly_trial_hardcap"))
        if "x-endpoint-monthly-call-limit" in h:
            cap_hdr = int(h["x-endpoint-monthly-call-limit"])
            rem_hdr = max(0, cap_hdr - local_monthly_used)
            windows[0] = NormalizedQuotaWindow("monthly_trial", rem_hdr, cap_hdr, max_backoff_ms, "monthly_trial_hardcap")
        if "x-ratelimit-remaining" in h:
            rem_rpm = max(0, int(h["x-ratelimit-remaining"]))
            lim_rpm = int(h["x-ratelimit-limit"]) if "x-ratelimit-limit" in h else 20
            rst_rpm = disambiguate_numeric_reset_ms(h.get("x-ratelimit-reset", "60"), now_epoch_ms, max_backoff_ms)
            windows.append(NormalizedQuotaWindow("rpm", rem_rpm, lim_rpm, rst_rpm, "monthly_trial_hardcap"))
        return tuple(windows)

    if "ratelimit" in h or "ratelimit-policy" in h:
        rl_kv = {k: int(v) for k, v in _IETF_KV_RE.findall(h.get("ratelimit", ""))}
        pol_kv = {k: int(v) for k, v in _IETF_KV_RE.findall(h.get("ratelimit-policy", ""))}
        rem = rl_kv.get("r", pol_kv.get("q", 0))
        lim = pol_kv.get("q")
        rst_sec = rl_kv.get("t", pol_kv.get("w", 0))
        rst_ms = min(max(0, rst_sec * 1000), max_backoff_ms)
        windows.append(NormalizedQuotaWindow("ietf_quota", max(0, rem), lim, rst_ms, "ietf_structured_ratelimit"))
        return tuple(windows)

    # Classic X-RateLimit-* fallback
    if "x-ratelimit-remaining" in h:
        rem = max(0, int(h["x-ratelimit-remaining"]))
        lim = int(h["x-ratelimit-limit"]) if "x-ratelimit-limit" in h else None
        rst = disambiguate_numeric_reset_ms(h.get("x-ratelimit-reset", "0"), now_epoch_ms, max_backoff_ms)
        windows.append(NormalizedQuotaWindow("requests", rem, lim, rst, "standard_xratelimit_sec"))
    return tuple(windows)


def predict_conservative_tte_ms(
    remaining_units: int,
    observed_used_units: int,
    observed_elapsed_ms: int,
    prior_alpha_units: int = 1,
    min_elapsed_ms: int = 1_000,
) -> int:
    """Conservative Laplace-smoothed time-to-exhaustion in integer milliseconds (floor)."""
    if remaining_units <= 0:
        return 0
    eff_elapsed = max(min_elapsed_ms, observed_elapsed_ms)
    eff_burn = max(1, observed_used_units) + max(0, prior_alpha_units)
    return (remaining_units * eff_elapsed) // eff_burn


def evaluate_multiformat_depletion_guard(
    windows: Sequence[NormalizedQuotaWindow],
    *,
    prompt_tokens: int = 0,
    explicit_max_completion_tokens: Optional[int] = 1024,
    inflight_reserved_requests: int = 0,
    inflight_reserved_tokens: int = 0,
    observed_requests_used: int = 0,
    observed_tokens_used: int = 0,
    observed_elapsed_ms: int = 60_000,
    request_safety_floor: int = 1,
    token_safety_floor: int = 512,
) -> DepletionGuardDecision:
    """Evaluate multi-window quota admission and pre-reset depletion throttling deterministically."""
    req_tokens = effective_token_reservation(prompt_tokens, explicit_max_completion_tokens)
    verdict = "ADMIT"
    bottleneck: Optional[str] = None
    wait_ms = 0
    min_tte: Optional[int] = None

    for w in windows:
        is_token_win = w.window_name in ("tpm", "tokens")
        needed = (req_tokens + max(0, inflight_reserved_tokens)) if is_token_win else (1 + max(0, inflight_reserved_requests))
        floor = token_safety_floor if is_token_win else request_safety_floor
        used = observed_tokens_used if is_token_win else observed_requests_used

        if w.remaining_units < needed:
            verdict = "BLOCK_INSUFFICIENT_QUOTA"
            if w.reset_after_ms >= wait_ms:
                wait_ms = w.reset_after_ms
                bottleneck = w.window_name
            continue

        post_dispatch_rem = w.remaining_units - needed
        tte = predict_conservative_tte_ms(post_dispatch_rem, used, observed_elapsed_ms)
        if min_tte is None or tte < min_tte:
            min_tte = tte

        if verdict != "BLOCK_INSUFFICIENT_QUOTA" and post_dispatch_rem <= floor and tte < w.reset_after_ms:
            verdict = "THROTTLE_WAIT_FOR_RESET"
            if w.reset_after_ms > wait_ms:
                wait_ms = w.reset_after_ms
                bottleneck = w.window_name

    payload = {
        "bottleneck_window": bottleneck,
        "effective_request_tokens": req_tokens,
        "min_tte_ms": min_tte,
        "verdict": verdict,
        "wait_ms": wait_ms,
        "windows": [
            {
                "dialect": w.dialect,
                "limit_units": w.limit_units,
                "remaining_units": w.remaining_units,
                "reset_after_ms": w.reset_after_ms,
                "window_name": w.window_name,
            }
            for w in windows
        ],
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    receipt = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    return DepletionGuardDecision(
        verdict=verdict,
        bottleneck_window=bottleneck,
        wait_ms=wait_ms,
        effective_request_tokens=req_tokens,
        min_tte_ms=min_tte,
        windows=tuple(windows),
        receipt_sha256=receipt,
    )


__all__ = [
    "DEFAULT_MAX_BACKOFF_MS",
    "DEFAULT_UNBOUNDED_OUTPUT_RESERVATION",
    "DepletionGuardDecision",
    "NormalizedQuotaWindow",
    "compute_openrouter_free_rpd_limit",
    "disambiguate_numeric_reset_ms",
    "effective_token_reservation",
    "evaluate_multiformat_depletion_guard",
    "next_pacific_midnight_reset_ms",
    "next_utc_midnight_reset_ms",
    "normalize_provider_headers",
    "parse_go_duration_ms",
    "predict_conservative_tte_ms",
]
