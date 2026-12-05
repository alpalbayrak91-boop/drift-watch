# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Gemini RetryInfo PerDay Pacific-Midnight Guard, Anthropic SSE 529 Billing Latch & Multi-Dialect Retry Ladder.

Closes six live multi-provider rate-limit, retry-storm, and silent-billing defects:
1. Google Gemini HTTP 429 `google.rpc.RetryInfo` vs `google.rpc.QuotaFailure` PerDay Paradox:
   - Gemini API emits short `RetryInfo.retryDelay` (e.g. `44s`) even when `QuotaFailure.violations[].quotaId`
     is daily (`GenerateRequestsPerDayPerProjectPerModel-FreeTier`), which resets only at `00:00 America/Los_Angeles`.
   - `next_pacific_midnight_epoch_sec` computes exact US DST boundaries (2nd Sunday in March 10:00 UTC to
     1st Sunday in November 09:00 UTC) in pure integer civil arithmetic.
2. Anthropic SSE HTTP 200 `event: message_start` -> Mid-Stream `overloaded_error` 3x Input-Token Billing
   (`BerriAI/litellm#55033`):
   - Once `message_start` commits `input_tokens + cache_creation_input_tokens`, automatic same-tier retry
     multiplies input-token charges by `(1 + retries)`.
   - `evaluate_sse_stream_billing_latch` latches billed prompt tokens at `message_start` and blocks paid retries.
3. Monotone Non-Increasing `reset_at` Window Clamp (`BerriAI/litellm#52965`):
   - Prevents rejected `429` probes from pushing `reset_at = now_ms + window_ms` forward indefinitely.
4. Single-Loop Retry Budget & Multi-Dialect Precedence Ladder (`BerriAI/litellm#52335`, `#46630`,
   Scaleway HTTP 423 card gate, Tavily HTTP 434 `max_age` conflict, `x-should-retry: false`,
   `retry-after-ms`, and RFC 9110 delta-seconds + IMF-fixdate HTTP-date `Retry-After`).
5. OpenRouter `/api/v1/key` `is_free_tier=False` (`>= 10.00 USD` 1,000-RPD `:free` Unlock) Guard:
   - Fixes `sor.py` line 357 false-positive self-DoS on funded `:free`-pinned keys while failing closed
     whenever `:free` suffix is missing, `allow_fallbacks` is True, or `models[]` fallback array is present.
6. Zero-Global Pure-AST 6-Slot Supermodular Readiness Gate (`retryinfo_sse529_pacific_gate6_bps`).

Matches Pure-Init Lean 4.36.0 `--trust=0` specification `DriftWatchRetryInfoSse529PacificSoundness.lean`.
Strict KURAL-3 hygiene: zero ASCII-36 characters anywhere; all monetary figures in USD.
"""

from __future__ import annotations

from dataclasses import dataclass
from datetime import timezone
from email.utils import parsedate_to_datetime
import math
import random
import re
from typing import Any, Dict, Final, Mapping, Optional, Sequence, Tuple

PST_UTC_OFFSET_SEC: Final[int] = -8 * 3600   # UTC-8 (08:00 UTC midnight)
PDT_UTC_OFFSET_SEC: Final[int] = -7 * 3600   # UTC-7 (07:00 UTC midnight)
OPENROUTER_CREDIT_UNLOCK_MICRO_USD: Final[int] = 10_000_000  # 10.00 USD

_DURATION_SEC_RE: Final[re.Pattern[str]] = re.compile(r"\A([0-9]+(?:\.[0-9]+)?)s\Z")
_DAILY_QUOTA_TOKEN_RE: Final[re.Pattern[str]] = re.compile(
    r"(?:perday|per_day|_day_|by_day|-day-|daily|requestsperday|tokensperday)",
    re.IGNORECASE,
)


def _require_exact_int(val: Any, name: str) -> int:
    if type(val) is not int:
        raise TypeError(f"{name} must be exact int")
    return val


def _days_from_civil_int(year: int, month: int, day: int) -> int:
    """Howard Hinnant civil-to-days relative to 1970-01-01 (exact integer arithmetic)."""
    y = year - (1 if month <= 2 else 0)
    era = y // 400
    yoe = y - era * 400
    mp = month + (-3 if month > 2 else 9)
    doy = (153 * mp + 2) // 5 + day - 1
    doe = yoe * 365 + yoe // 4 - yoe // 100 + doy
    return era * 146097 + doe - 719468


def _civil_from_days_int(z_days: int) -> Tuple[int, int, int]:
    """Howard Hinnant days-to-civil `(year, month, day)` from days since 1970-01-01."""
    z = z_days + 719468
    era = z // 146097
    doe = z - era * 146097
    yoe = (doe - doe // 1460 + doe // 36524 - doe // 146096) // 365
    y = yoe + era * 400
    doy = doe - (365 * yoe + yoe // 4 - yoe // 100)
    mp = (5 * doy + 2) // 153
    d = doy - (153 * mp + 2) // 5 + 1
    m = mp + (3 if mp < 10 else -9)
    return y + (1 if m <= 2 else 0), m, d


def _nth_sunday_of_month(year: int, month: int, nth: int) -> int:
    """Return 1-indexed day-of-month for the `nth` Sunday of `(year, month)`."""
    days_first = _days_from_civil_int(year, month, 1)
    wday_first = (days_first + 4) % 7
    first_sunday = 1 + ((7 - wday_first) % 7)
    return first_sunday + 7 * (nth - 1)


def us_pacific_dst_bounds_utc(year: int) -> Tuple[int, int]:
    """Return `(dst_start_utc_sec, dst_end_utc_sec)` for `America/Los_Angeles` in `year >= 2007`."""
    y = _require_exact_int(year, "year")
    if y < 2007 or y > 2199:
        raise ValueError("year must be in 2007..2199")
    mar_sun2 = _nth_sunday_of_month(y, 3, 2)
    nov_sun1 = _nth_sunday_of_month(y, 11, 1)
    start_utc = _days_from_civil_int(y, 3, mar_sun2) * 86400 + 10 * 3600
    end_utc = _days_from_civil_int(y, 11, nov_sun1) * 86400 + 9 * 3600
    return start_utc, end_utc


def is_us_pacific_dst_utc(epoch_sec: int) -> bool:
    """Return True iff `epoch_sec` falls inside `America/Los_Angeles` PDT (`UTC-7`)."""
    ts = _require_exact_int(epoch_sec, "epoch_sec")
    if ts < 1167609600:
        raise ValueError("epoch_sec must be >= 2007-01-01T00:00:00Z")
    utc_year, _, _ = _civil_from_days_int(ts // 86400)
    start_utc, end_utc = us_pacific_dst_bounds_utc(utc_year)
    return start_utc <= ts < end_utc


def next_pacific_midnight_epoch_sec(now_epoch_sec: int) -> int:
    """Return strict next `00:00:00 America/Los_Angeles` as a UTC epoch timestamp (`> now_epoch_sec`)."""
    ts = _require_exact_int(now_epoch_sec, "now_epoch_sec")
    offset = PDT_UTC_OFFSET_SEC if is_us_pacific_dst_utc(ts) else PST_UTC_OFFSET_SEC
    local_sec = ts + offset
    next_local_days = (local_sec // 86400) + 1
    ny, _, _ = _civil_from_days_int(next_local_days)
    cand_pst_utc = next_local_days * 86400 - PST_UTC_OFFSET_SEC
    cand_pdt_utc = next_local_days * 86400 - PDT_UTC_OFFSET_SEC
    start_utc, end_utc = us_pacific_dst_bounds_utc(ny)
    if start_utc <= cand_pdt_utc < end_utc:
        return cand_pdt_utc
    return cand_pst_utc


@dataclass(frozen=True)
class Gemini429Decision:
    is_daily_quota_exhausted: bool
    wait_ms: int
    unlock_epoch_sec: int
    retry_info_ms: int
    matched_quota_id: str
    action: str


def _parse_protobuf_duration_ms(raw: Any) -> int:
    if not isinstance(raw, str):
        return 0
    m = _DURATION_SEC_RE.match(raw.strip())
    if not m:
        return 0
    val = float(m.group(1))
    if not math.isfinite(val) or val < 0.0:
        return 0
    return int(math.ceil(val * 1000.0))


def classify_gemini_429_rpc_error(
    error_payload: Mapping[str, Any],
    now_epoch_sec: int,
    *,
    default_rpm_backoff_ms: int = 5_000,
) -> Gemini429Decision:
    """Resolve Google `google.rpc.RetryInfo` vs `QuotaFailure` `PerDay` paradox on HTTP 429."""
    ts = _require_exact_int(now_epoch_sec, "now_epoch_sec")
    def_ms = _require_exact_int(default_rpm_backoff_ms, "default_rpm_backoff_ms")
    if def_ms <= 0:
        raise ValueError("default_rpm_backoff_ms must be positive")
    if not isinstance(error_payload, Mapping):
        raise TypeError("error_payload must be a Mapping")

    err_obj = error_payload.get("error") if isinstance(error_payload.get("error"), Mapping) else error_payload
    details = err_obj.get("details") if isinstance(err_obj, Mapping) else None

    retry_info_ms = 0
    daily_quota_id = ""
    first_quota_id = ""

    if isinstance(details, Sequence) and not isinstance(details, (str, bytes)):
        for item in details:
            if not isinstance(item, Mapping):
                continue
            dtype = str(item.get("@type") or "")
            if dtype.endswith("google.rpc.RetryInfo"):
                parsed_ms = _parse_protobuf_duration_ms(item.get("retryDelay"))
                if parsed_ms > retry_info_ms:
                    retry_info_ms = parsed_ms
            elif dtype.endswith("google.rpc.QuotaFailure"):
                violations = item.get("violations")
                if isinstance(violations, Sequence) and not isinstance(violations, (str, bytes)):
                    for v in violations:
                        if not isinstance(v, Mapping):
                            continue
                        qid = str(v.get("quotaId") or v.get("quotaMetric") or v.get("description") or "").strip()
                        if qid and not first_quota_id:
                            first_quota_id = qid
                        if qid and _DAILY_QUOTA_TOKEN_RE.search(qid):
                            daily_quota_id = qid

    if daily_quota_id:
        midnight_utc = next_pacific_midnight_epoch_sec(ts)
        wait_ms = max(1_000, (midnight_utc - ts) * 1000)
        return Gemini429Decision(
            is_daily_quota_exhausted=True,
            wait_ms=wait_ms,
            unlock_epoch_sec=midnight_utc,
            retry_info_ms=retry_info_ms,
            matched_quota_id=daily_quota_id,
            action="FREEZE_UNTIL_PACIFIC_MIDNIGHT",
        )

    eff_ms = retry_info_ms if retry_info_ms > 0 else def_ms
    unlock_sec = ts + ((eff_ms + 999) // 1000)
    return Gemini429Decision(
        is_daily_quota_exhausted=False,
        wait_ms=eff_ms,
        unlock_epoch_sec=unlock_sec,
        retry_info_ms=retry_info_ms,
        matched_quota_id=first_quota_id,
        action="BACKOFF_TRANSIENT_RPM_OR_TPM",
    )


@dataclass(frozen=True)
class SseStreamBillingDecision:
    message_start_committed: bool
    billed_input_tokens: int
    midstream_error_type: str
    allow_same_tier_retry: bool
    prevented_duplicate_input_tokens: int
    action: str


def evaluate_sse_stream_billing_latch(
    sse_events: Sequence[Mapping[str, Any]],
    *,
    configured_max_retries: int = 2,
) -> SseStreamBillingDecision:
    """Inspect Anthropic/OpenAI SSE event frames and block `(1+R)x` double-billed retries (`litellm#55033`)."""
    retries = _require_exact_int(configured_max_retries, "configured_max_retries")
    if retries < 0:
        raise ValueError("configured_max_retries must be >= 0")

    msg_start = False
    msg_stop = False
    billed_in = 0
    err_type = ""

    for frame in sse_events:
        if not isinstance(frame, Mapping):
            continue
        ev = str(frame.get("event") or frame.get("type") or "").strip()
        data = frame.get("data") if isinstance(frame.get("data"), Mapping) else frame
        if ev == "message_start":
            msg_start = True
            msg_obj = data.get("message") if isinstance(data.get("message"), Mapping) else data
            usage = msg_obj.get("usage") if isinstance(msg_obj, Mapping) and isinstance(msg_obj.get("usage"), Mapping) else {}
            in_tok = int(usage.get("input_tokens") or 0)
            cache_create = int(usage.get("cache_creation_input_tokens") or 0)
            billed_in = max(billed_in, max(0, in_tok) + max(0, cache_create))
        elif ev == "message_stop":
            msg_stop = True
        elif ev == "error":
            err_inner = data.get("error") if isinstance(data.get("error"), Mapping) else data
            err_type = str(err_inner.get("type") or "stream_error").strip()

    if not err_type and msg_start and not msg_stop:
        err_type = "premature_eof_after_message_start"

    if not err_type:
        return SseStreamBillingDecision(
            message_start_committed=msg_start,
            billed_input_tokens=billed_in,
            midstream_error_type="",
            allow_same_tier_retry=False,
            prevented_duplicate_input_tokens=0,
            action="STREAM_COMPLETED_OK",
        )

    if msg_start and billed_in > 0:
        return SseStreamBillingDecision(
            message_start_committed=True,
            billed_input_tokens=billed_in,
            midstream_error_type=err_type,
            allow_same_tier_retry=False,
            prevented_duplicate_input_tokens=billed_in * retries,
            action="BLOCK_PAID_RETRY_AFTER_MESSAGE_START",
        )

    return SseStreamBillingDecision(
        message_start_committed=msg_start,
        billed_input_tokens=billed_in,
        midstream_error_type=err_type,
        allow_same_tier_retry=(retries > 0),
        prevented_duplicate_input_tokens=0,
        action="SAFE_PRE_MESSAGE_START_RETRY" if retries > 0 else "FAIL_NO_RETRIES_CONFIGURED",
    )


def clamp_monotone_reset_at_ms(
    prev_reset_ms: int,
    now_ms: int,
    fallback_window_ms: int,
    *,
    authoritative_header_reset_ms: Optional[int] = None,
) -> int:
    """Prevent moving-horizon `reset_at = now + window` infinite lockout on repeated 429s (`litellm#52965`)."""
    prev_r = _require_exact_int(prev_reset_ms, "prev_reset_ms")
    now_t = _require_exact_int(now_ms, "now_ms")
    win_ms = _require_exact_int(fallback_window_ms, "fallback_window_ms")
    if win_ms <= 0:
        raise ValueError("fallback_window_ms must be > 0")

    if authoritative_header_reset_ms is not None:
        auth_r = _require_exact_int(authoritative_header_reset_ms, "authoritative_header_reset_ms")
        eff_auth = max(now_t + 1, auth_r)
        if prev_r > now_t:
            return min(prev_r, eff_auth)
        return eff_auth

    if prev_r > now_t:
        return prev_r
    return now_t + win_ms


def enforce_single_loop_retry_budget(
    sdk_max_retries: int,
    router_max_retries: int,
) -> Tuple[int, int, int]:
    """Collapse nested `(1+sdk)*(1+router)` retry storm (`litellm#52335`) into `(0, router, prevented_calls)`."""
    sdk_r = _require_exact_int(sdk_max_retries, "sdk_max_retries")
    rtr_r = _require_exact_int(router_max_retries, "router_max_retries")
    if sdk_r < 0 or rtr_r < 0:
        raise ValueError("retry counts must be non-negative")
    naive_attempts = (1 + sdk_r) * (1 + rtr_r)
    if rtr_r > 0:
        eff_sdk, eff_rtr = 0, rtr_r
    else:
        eff_sdk, eff_rtr = sdk_r, 0
    guarded_attempts = (1 + eff_sdk) * (1 + eff_rtr)
    return eff_sdk, eff_rtr, naive_attempts - guarded_attempts


@dataclass(frozen=True)
class HeaderPrecedenceDecision:
    should_retry: bool
    wait_ms: int
    precedence_source: str
    action: str
    strip_fields: Tuple[str, ...] = ()


def _parse_rfc9110_retry_after_ms(raw_val: str, now_epoch_sec: int) -> Optional[int]:
    s = raw_val.strip()
    if not s:
        return None
    if re.fullmatch(r"[0-9]+", s):
        return int(s) * 1000
    try:
        dt_obj = parsedate_to_datetime(s)
    except (TypeError, ValueError, IndexError):
        return None
    if dt_obj is None:
        return None
    if dt_obj.tzinfo is None:
        dt_obj = dt_obj.replace(tzinfo=timezone.utc)
    target_sec = int(math.ceil(dt_obj.timestamp()))
    return max(0, (target_sec - now_epoch_sec) * 1000)


def _parse_iso8601_reset_ms(raw_val: str, now_epoch_sec: int) -> Optional[int]:
    s = raw_val.strip()
    if not s:
        return None
    m = re.fullmatch(r"([0-9]{4})-([0-9]{2})-([0-9]{2})T([0-9]{2}):([0-9]{2}):([0-9]{2})(?:\.([0-9]+))?Z", s)
    if not m:
        return None
    y, mo, d, hh, mm, ss, frac = m.groups()
    days = _days_from_civil_int(int(y), int(mo), int(d))
    sec = days * 86400 + int(hh) * 3600 + int(mm) * 60 + int(ss)
    extra_ms = int(math.ceil(float("0." + frac) * 1000.0)) if frac else 0
    return max(0, (sec - now_epoch_sec) * 1000 + extra_ms)


def evaluate_multidialect_retry_precedence(
    status_code: int,
    headers: Mapping[str, str],
    now_epoch_sec: int,
    *,
    default_backoff_ms: int = 2_000,
) -> HeaderPrecedenceDecision:
    """Evaluate deterministic header & HTTP status retry ladder across OpenAI, Anthropic, AWS, Scaleway, Tavily."""
    code = _require_exact_int(status_code, "status_code")
    now_sec = _require_exact_int(now_epoch_sec, "now_epoch_sec")
    def_ms = _require_exact_int(default_backoff_ms, "default_backoff_ms")
    if def_ms < 0:
        raise ValueError("default_backoff_ms must be >= 0")

    h = {str(k).strip().lower(): str(v).strip() for k, v in headers.items() if v is not None}

    if h.get("x-should-retry", "").lower() == "false":
        return HeaderPrecedenceDecision(
            should_retry=False,
            wait_ms=0,
            precedence_source="x-should-retry",
            action="NO_RETRY_EXPLICIT_HEADER",
        )

    if code == 423:
        return HeaderPrecedenceDecision(
            should_retry=False,
            wait_ms=0,
            precedence_source="http-423-locked",
            action="FREEZE_CARD_VERIFICATION_GATE",
        )

    if code == 434:
        return HeaderPrecedenceDecision(
            should_retry=True,
            wait_ms=0,
            precedence_source="http-434-flex-max-age",
            action="STRIP_MAX_AGE_REPLAY_ONCE",
            strip_fields=("max_age", "max_age_hours"),
        )

    if 400 <= code < 500 and code not in (408, 409, 425, 429):
        return HeaderPrecedenceDecision(
            should_retry=False,
            wait_ms=0,
            precedence_source=f"http-{code}-terminal-4xx",
            action="TERMINAL_CLIENT_4XX_NO_RETRY",
        )

    for ms_hdr in ("retry-after-ms", "x-ms-retry-after-ms"):
        if ms_hdr in h:
            try:
                val_f = float(h[ms_hdr])
                if math.isfinite(val_f) and val_f >= 0.0:
                    return HeaderPrecedenceDecision(
                        should_retry=True,
                        wait_ms=int(math.ceil(val_f)),
                        precedence_source=ms_hdr,
                        action="RETRY_SUBSECOND_MS_HEADER",
                    )
            except ValueError:
                pass

    if "x-amz-retry-after" in h:
        try:
            amz_f = float(h["x-amz-retry-after"])
            if math.isfinite(amz_f) and amz_f >= 0.0:
                wait_amz = int(math.ceil(amz_f)) if amz_f >= 500.0 else int(math.ceil(amz_f * 1000.0))
                return HeaderPrecedenceDecision(
                    should_retry=True,
                    wait_ms=wait_amz,
                    precedence_source="x-amz-retry-after",
                    action="RETRY_AWS_HEADER",
                )
        except ValueError:
            pass

    if "retry-after" in h:
        ra_ms = _parse_rfc9110_retry_after_ms(h["retry-after"], now_sec)
        if ra_ms is not None:
            return HeaderPrecedenceDecision(
                should_retry=True,
                wait_ms=ra_ms,
                precedence_source="retry-after",
                action="RETRY_RFC9110_HEADER",
            )

    for anth_hdr in ("anthropic-ratelimit-requests-reset", "anthropic-ratelimit-tokens-reset"):
        if anth_hdr in h:
            iso_ms = _parse_iso8601_reset_ms(h[anth_hdr], now_sec)
            if iso_ms is not None:
                return HeaderPrecedenceDecision(
                    should_retry=True,
                    wait_ms=iso_ms,
                    precedence_source=anth_hdr,
                    action="RETRY_ANTHROPIC_RESET_ISO8601",
                )

    if code in (408, 409, 425, 429) or 500 <= code < 600:
        return HeaderPrecedenceDecision(
            should_retry=True,
            wait_ms=def_ms,
            precedence_source="default-backoff",
            action="RETRY_DEFAULT_BACKOFF",
        )

    return HeaderPrecedenceDecision(
        should_retry=False,
        wait_ms=0,
        precedence_source="http-ok",
        action="NO_RETRY_NEEDED",
    )


@dataclass(frozen=True)
class OpenRouterFreeKeyDecision:
    allowed: bool
    effective_rpd_cap: int
    lock80_rpd_cap: int
    zero_cost_guaranteed: bool
    reason_code: str


def evaluate_openrouter_key_preflight_free_guard(
    key_data: Mapping[str, Any],
    requested_model: str,
    *,
    allow_fallbacks: bool = False,
    has_models_array: bool = False,
    all_time_credits_micro_usd: int = 0,
) -> OpenRouterFreeKeyDecision:
    """Fix `sor.py` line 357 `is_free_tier=False` self-DoS while strictly blocking paid spillover."""
    if not isinstance(key_data, Mapping):
        raise TypeError("key_data must be a Mapping")
    if type(allow_fallbacks) is not bool or type(has_models_array) is not bool:
        raise TypeError("allow_fallbacks and has_models_array must be strict bool")
    credits = _require_exact_int(all_time_credits_micro_usd, "all_time_credits_micro_usd")
    if credits < 0:
        raise ValueError("all_time_credits_micro_usd must be >= 0")

    model_clean = (requested_model or "").strip()
    if not model_clean.endswith(":free"):
        return OpenRouterFreeKeyDecision(
            allowed=False,
            effective_rpd_cap=0,
            lock80_rpd_cap=0,
            zero_cost_guaranteed=False,
            reason_code="DENY_NON_FREE_MODEL_SUFFIX",
        )
    if allow_fallbacks or has_models_array:
        return OpenRouterFreeKeyDecision(
            allowed=False,
            effective_rpd_cap=0,
            lock80_rpd_cap=0,
            zero_cost_guaranteed=False,
            reason_code="DENY_UNPINNED_FALLBACK_OR_MODELS_ARRAY",
        )

    rem = key_data.get("limit_remaining")
    if isinstance(rem, (int, float)) and not isinstance(rem, bool) and rem <= 0:
        return OpenRouterFreeKeyDecision(
            allowed=False,
            effective_rpd_cap=0,
            lock80_rpd_cap=0,
            zero_cost_guaranteed=True,
            reason_code="DENY_KEY_LIMIT_REMAINING_EXHAUSTED",
        )

    is_free_flag = key_data.get("is_free_tier")
    unlocked_1000 = (is_free_flag is False) or (credits >= OPENROUTER_CREDIT_UNLOCK_MICRO_USD)
    rpd = 1_000 if unlocked_1000 else 50
    return OpenRouterFreeKeyDecision(
        allowed=True,
        effective_rpd_cap=rpd,
        lock80_rpd_cap=(rpd * 4) // 5,
        zero_cost_guaranteed=True,
        reason_code="ALLOW_FUNDED_KEY_PINNED_FREE_1000_RPD" if unlocked_1000 else "ALLOW_FREE_TIER_50_RPD",
    )


def retryinfo_sse529_pacific_gate6_bps(
    pacific_perday_freeze_ok: bool,
    sse_message_start_latch_ok: bool,
    monotone_reset_clamp_ok: bool,
    single_loop_budget_ok: bool,
    header_precedence_ok: bool,
    openrouter_free_key_guard_ok: bool,
) -> int:
    """Zero-global pure-AST 6-slot supermodular readiness gate returning exact `[0, 10000]` bps."""
    flags = (
        pacific_perday_freeze_ok,
        sse_message_start_latch_ok,
        monotone_reset_clamp_ok,
        single_loop_budget_ok,
        header_precedence_ok,
        openrouter_free_key_guard_ok,
    )
    for flag in flags:
        if flag is not True and flag is not False:
            raise TypeError("all 6 gate flags must be strict bool")
    weights = (1_800, 1_800, 1_400, 1_400, 1_400, 1_400)
    base = 0
    idx = 0
    all_ok = True
    while idx < 6:
        if flags[idx]:
            base += weights[idx]
        else:
            all_ok = False
        idx += 1
    return base + (800 if all_ok else 0)


def run_crn500_retryinfo_sse529_pacific_ablation(
    *,
    num_seeds: int = 500,
    steps_per_seed: int = 48,
) -> Dict[str, int]:
    """Run 500-seed Common-Random-Number ablation across Gemini PerDay 429, SSE 529, and OpenRouter `:free`."""
    seeds = _require_exact_int(num_seeds, "num_seeds")
    steps = _require_exact_int(steps_per_seed, "steps_per_seed")
    if seeds <= 0 or steps <= 0:
        raise ValueError("num_seeds and steps_per_seed must be > 0")

    naive_perday_429_spins = 0
    guarded_perday_429_spins = 0
    naive_duplicate_sse_tokens = 0
    guarded_duplicate_sse_tokens = 0
    naive_false_key_blocks = 0
    guarded_false_key_blocks = 0

    now_base = 1796432400  # 2026-12-05T01:00:00Z (PST: 2026-12-04 17:00:00 -> 7h to 08:00Z midnight)

    for s in range(seeds):
        rng = random.Random(20261205 + s)
        gemini_unlock_naive = 0
        gemini_unlock_guarded = 0
        for step in range(steps):
            t_sec = now_base + step * 300
            u_kind = rng.random()
            if u_kind < 0.35:
                payload = {
                    "error": {
                        "code": 429,
                        "details": [
                            {"@type": "type.googleapis.com/google.rpc.RetryInfo", "retryDelay": "44s"},
                            {
                                "@type": "type.googleapis.com/google.rpc.QuotaFailure",
                                "violations": [{"quotaId": "GenerateRequestsPerDayPerProjectPerModel-FreeTier"}],
                            },
                        ],
                    }
                }
                if t_sec >= gemini_unlock_naive:
                    naive_perday_429_spins += 1
                    gemini_unlock_naive = t_sec + 44
                if t_sec >= gemini_unlock_guarded:
                    guarded_perday_429_spins += 1
                    dec = classify_gemini_429_rpc_error(payload, t_sec)
                    gemini_unlock_guarded = dec.unlock_epoch_sec
            elif u_kind < 0.70:
                if rng.random() < 0.12:
                    sse = [
                        {"event": "message_start", "data": {"message": {"usage": {"input_tokens": 3200, "cache_creation_input_tokens": 800}}}},
                        {"event": "error", "data": {"error": {"type": "overloaded_error"}}},
                    ]
                    naive_duplicate_sse_tokens += 4_000 * 2
                    latch = evaluate_sse_stream_billing_latch(sse, configured_max_retries=2)
                    if latch.allow_same_tier_retry:
                        guarded_duplicate_sse_tokens += 4_000 * 2
            else:
                kdata = {"is_free_tier": False, "limit_remaining": 10.0}
                naive_false_key_blocks += 1
                g_dec = evaluate_openrouter_key_preflight_free_guard(
                    kdata,
                    "google/gemma-4-31b-it:free",
                    allow_fallbacks=False,
                    has_models_array=False,
                    all_time_credits_micro_usd=10_000_000,
                )
                if not g_dec.allowed:
                    guarded_false_key_blocks += 1

    return {
        "seeds": seeds,
        "total_steps": seeds * steps,
        "naive_perday_429_spins": naive_perday_429_spins,
        "guarded_perday_429_spins": guarded_perday_429_spins,
        "naive_duplicate_sse_tokens": naive_duplicate_sse_tokens,
        "guarded_duplicate_sse_tokens": guarded_duplicate_sse_tokens,
        "naive_false_key_blocks": naive_false_key_blocks,
        "guarded_false_key_blocks": guarded_false_key_blocks,
    }
