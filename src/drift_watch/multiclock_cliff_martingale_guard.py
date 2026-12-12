# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Multi-clock quota capacity, silent HTTP error quarantine, SaaS billing cliff, and Ville martingale guard.

Provides four composable primitives for resilient API and inference routing:
1. ``classify_upstream_response``: Detects silent HTTP-200 embedded 429/402/410 payloads
   (including JSON bodies and SSE ``data:`` frames), quarantines HTTP 402 / billing code 2314
   walls and HTTP 410 deprecated endpoints, and parses multi-dialect ``Retry-After`` and
   ``x-ratelimit-reset-*`` headers.
2. ``compute_effective_daily_capacity``: Computes true integer daily request capacity across
   coupled 4-clock limits ``(rpd, rpm, tpd, tpm)`` and optional neuron budgets, catching
   ``SINGLE_REQUEST_TPM_LOCKOUT`` when ``tokens_per_request > tpm`` and preventing fixed-RPD
   overestimation on neuron-metered endpoints.
3. ``evaluate_billing_cliff``: Guards against non-linear SaaS tariff discontinuities across
   ``RETROACTIVE_FIRST_CENT``, ``STEP_SUBSCRIPTION_JUMP``, and ``UNBOUNDED_OVERAGE`` regimes
   using exact integer ``cents`` and basis-point ``safety_margin_bps`` arithmetic.
4. ``VilleRateLimitCircuitBreaker``: Anytime-valid sequential circuit breaker backed by exact
   ``fractions.Fraction`` rational arithmetic on the Ville (1939) betting martingale
   ``W_t = W_{t-1} * (1 + lam * (X_t - p0))``, tripping to ``OPEN`` when ``W_t >= 1 / alpha``.
"""

from __future__ import annotations

import ast
from dataclasses import dataclass
from datetime import datetime, timezone
from email.utils import parsedate_to_datetime
from fractions import Fraction
import json
import math
import re
from typing import Any, Dict, List, Mapping, Optional, Tuple, Union

BPS_FULL_SCALE: int = 10_000
MINUTES_PER_DAY_MAX: int = 1_440
MAX_RETRY_WINDOW_SECONDS: float = 2_592_000.0
EPOCH_SECONDS_PIVOT: float = 1_000_000_000.0
EPOCH_MILLISECONDS_PIVOT: float = 100_000_000_000.0

RESPONSE_OK: str = "OK"
RESPONSE_TRANSIENT_RATE_LIMIT: str = "TRANSIENT_RATE_LIMIT"
RESPONSE_HARD_QUARANTINE_BILLING: str = "HARD_QUARANTINE_BILLING"
RESPONSE_HARD_QUARANTINE_DEPRECATED: str = "HARD_QUARANTINE_DEPRECATED"
RESPONSE_HARD_QUARANTINE_AUTH: str = "HARD_QUARANTINE_AUTH"
RESPONSE_UPSTREAM_SERVER_ERROR: str = "UPSTREAM_SERVER_ERROR"
RESPONSE_CLIENT_REQUEST_ERROR: str = "CLIENT_REQUEST_ERROR"

CLOCK_LOCKOUT_SINGLE_REQ_TPM: str = "SINGLE_REQUEST_TPM_LOCKOUT"
CLOCK_LOCKOUT_SINGLE_REQ_TPD: str = "SINGLE_REQUEST_TPD_LOCKOUT"

CLIFF_MODE_RETROACTIVE_FIRST_CENT: str = "RETROACTIVE_FIRST_CENT"
CLIFF_MODE_STEP_SUBSCRIPTION_JUMP: str = "STEP_SUBSCRIPTION_JUMP"
CLIFF_MODE_UNBOUNDED_OVERAGE: str = "UNBOUNDED_OVERAGE"

BREAKER_STATE_CLOSED: str = "CLOSED"
BREAKER_STATE_OPEN: str = "OPEN"

_BILLING_ERROR_CODES: frozenset[str] = frozenset(
    {
        "2314",
        "402",
        "billing_hard_limit_reached",
        "billing_not_active",
        "credit_exhausted",
        "enforced_spend_limit_reached",
        "insufficient_balance",
        "insufficient_credits",
        "insufficient_quota",
        "openrouter_credits",
        "payment_required",
    }
)

_DEPRECATED_ERROR_CODES: frozenset[str] = frozenset(
    {
        "410",
        "deprecated_endpoint",
        "endpoint_deprecated",
        "endpoint_retired",
        "model_decommissioned",
        "model_deprecated",
        "model_not_supported_retired",
        "model_retired",
    }
)

_RATE_LIMIT_ERROR_CODES: frozenset[str] = frozenset(
    {
        "429",
        "3036",
        "4006",
        "rate_limit_error",
        "rate_limit_exceeded",
        "resource_exhausted",
        "too_many_requests",
    }
)

_ALL_KNOWN_ERROR_CODES: frozenset[str] = (
    _BILLING_ERROR_CODES | _DEPRECATED_ERROR_CODES | _RATE_LIMIT_ERROR_CODES
)

_GO_DURATION_UNITS_SEC: Dict[str, float] = {
    "ns": 1e-9,
    "us": 1e-6,
    "ms": 1e-3,
    "s": 1.0,
    "m": 60.0,
    "h": 3_600.0,
}
_GO_DURATION_TOKEN_RE = re.compile(r"([0-9]+(?:\.[0-9]+)?)(ns|us|ms|s|m|h)")

_RESET_HEADER_PAIRS: Tuple[Tuple[str, Optional[str]], ...] = (
    ("x-ratelimit-reset-requests", "x-ratelimit-remaining-requests"),
    ("x-ratelimit-reset-tokens", "x-ratelimit-remaining-tokens"),
    ("x-ratelimit-reset-day", "x-ratelimit-remaining-requests-day"),
    ("x-ratelimit-reset", "x-ratelimit-remaining"),
    ("ratelimit-reset", "ratelimit-remaining"),
)


def _require_strict_int(value: Any, name: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{name} must be a strict int, got {type(value).__name__}")
    return value


def _require_nonneg_int(value: Any, name: str) -> int:
    iv = _require_strict_int(value, name)
    if iv < 0:
        raise ValueError(f"{name} must be >= 0, got {iv}")
    return iv


def _require_positive_int(value: Any, name: str) -> int:
    iv = _require_strict_int(value, name)
    if iv <= 0:
        raise ValueError(f"{name} must be > 0, got {iv}")
    return iv


def _require_finite_nonneg_float(value: Any, name: str) -> float:
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise TypeError(f"{name} must be a finite int or float, got {type(value).__name__}")
    fv = float(value)
    if not math.isfinite(fv) or fv < 0.0:
        raise ValueError(f"{name} must be finite and >= 0.0, got {value!r}")
    return fv


def _to_exact_fraction(value: Union[Fraction, int, float, str], name: str) -> Fraction:
    if isinstance(value, bool):
        raise TypeError(f"{name} cannot be bool")
    if isinstance(value, Fraction):
        return value
    if isinstance(value, int):
        return Fraction(value, 1)
    if isinstance(value, float):
        if not math.isfinite(value):
            raise ValueError(f"{name} must be finite, got {value!r}")
        return Fraction(str(value))
    if isinstance(value, str):
        stripped = value.strip()
        if not stripped:
            raise ValueError(f"{name} string cannot be empty")
        return Fraction(stripped)
    raise TypeError(f"{name} must be Fraction, int, float, or str, got {type(value).__name__}")


@dataclass(frozen=True)
class UpstreamResponseClassification:
    category: str
    http_status: int
    effective_status: int
    is_ok: bool
    should_retry: bool
    quarantine: bool
    is_silent_http200_error: bool
    retry_after_sec: Optional[float]
    provider_error_code: Optional[str]
    reason: str


@dataclass(frozen=True)
class EffectiveCapacityResult:
    effective_daily_requests: int
    limiting_clock: str
    clock_ceilings: Dict[str, int]
    tokens_per_request: int
    neurons_per_request: Optional[int]
    is_locked_out: bool


@dataclass(frozen=True)
class BillingCliffDecision:
    mode: str
    admitted: bool
    cliff_triggered: bool
    unbounded_warning: bool
    bill_before_cents: int
    bill_after_cents: int
    marginal_cost_cents: int
    preventive_cutoff_limit: int
    projected_total: int
    action: str
    reason: str


@dataclass(frozen=True)
class VilleMartingaleStep:
    step: int
    x_t: int
    wealth: Fraction
    threshold: Fraction
    state: str
    tripped: bool
    confidence: Fraction


@dataclass(frozen=True)
class SourceHygieneReport:
    is_clean: bool
    assert_node_count: int
    ascii_36_byte_count: int


def parse_reset_header_seconds(raw_value: Any, now_epoch_sec: float = 0.0) -> Optional[float]:
    if raw_value is None or isinstance(raw_value, bool):
        return None
    now_f = _require_finite_nonneg_float(now_epoch_sec, "now_epoch_sec")
    text = str(raw_value).strip()
    if not text:
        return None

    try:
        numeric = float(text)
        if not math.isfinite(numeric) or numeric < 0.0:
            return None
        if numeric >= EPOCH_MILLISECONDS_PIVOT:
            if now_f <= 0.0:
                return None
            return max(0.0, min(MAX_RETRY_WINDOW_SECONDS, (numeric / 1_000.0) - now_f))
        if numeric >= EPOCH_SECONDS_PIVOT:
            if now_f <= 0.0:
                return None
            return max(0.0, min(MAX_RETRY_WINDOW_SECONDS, numeric - now_f))
        return max(0.0, min(MAX_RETRY_WINDOW_SECONDS, numeric))
    except ValueError:
        pass

    pos = 0
    total_sec = 0.0
    matched_go = False
    for match in _GO_DURATION_TOKEN_RE.finditer(text):
        if match.start() != pos:
            matched_go = False
            break
        matched_go = True
        pos = match.end()
        total_sec += float(match.group(1)) * _GO_DURATION_UNITS_SEC[match.group(2)]
    if matched_go and pos == len(text):
        return max(0.0, min(MAX_RETRY_WINDOW_SECONDS, total_sec))

    if now_f > 0.0:
        iso_candidate = text[:-1] + "+00:00" if text.endswith("Z") else text
        try:
            dt_iso = datetime.fromisoformat(iso_candidate)
            if dt_iso.tzinfo is None:
                dt_iso = dt_iso.replace(tzinfo=timezone.utc)
            return max(0.0, min(MAX_RETRY_WINDOW_SECONDS, dt_iso.timestamp() - now_f))
        except ValueError:
            pass
        try:
            dt_http = parsedate_to_datetime(text)
            if dt_http.tzinfo is None:
                dt_http = dt_http.replace(tzinfo=timezone.utc)
            return max(0.0, min(MAX_RETRY_WINDOW_SECONDS, dt_http.timestamp() - now_f))
        except (TypeError, ValueError):
            pass

    return None


def _normalize_headers(headers: Optional[Mapping[str, Any]]) -> Dict[str, str]:
    if headers is None:
        return {}
    if not isinstance(headers, Mapping):
        raise TypeError("headers must be a Mapping or None")
    out: Dict[str, str] = {}
    for k, v in headers.items():
        if v is not None and not isinstance(v, bool):
            out[str(k).strip().lower()] = str(v).strip()
    return out


def _extract_retry_after_seconds(
    norm_headers: Mapping[str, str],
    embedded_headers: Mapping[str, str],
    now_epoch_sec: float,
) -> Optional[float]:
    merged: Dict[str, str] = dict(embedded_headers)
    merged.update(norm_headers)

    if "retry-after-ms" in merged:
        try:
            ms_val = float(merged["retry-after-ms"])
            if math.isfinite(ms_val) and ms_val >= 0.0:
                return max(0.0, min(MAX_RETRY_WINDOW_SECONDS, ms_val / 1_000.0))
        except ValueError:
            pass

    if "retry-after" in merged:
        parsed_ra = parse_reset_header_seconds(merged["retry-after"], now_epoch_sec)
        if parsed_ra is not None:
            return parsed_ra

    exhausted_candidates: List[float] = []
    all_candidates: List[float] = []
    for reset_key, rem_key in _RESET_HEADER_PAIRS:
        if reset_key not in merged:
            continue
        parsed_val = parse_reset_header_seconds(merged[reset_key], now_epoch_sec)
        if parsed_val is None:
            continue
        all_candidates.append(parsed_val)
        if rem_key is not None and rem_key in merged:
            try:
                if float(merged[rem_key]) <= 0.0:
                    exhausted_candidates.append(parsed_val)
            except ValueError:
                pass

    if exhausted_candidates:
        return max(exhausted_candidates)
    if all_candidates:
        return max(all_candidates)
    return None


def _extract_body_dicts(body: Union[str, bytes, Mapping[str, Any], None]) -> List[Mapping[str, Any]]:
    if body is None:
        return []
    if isinstance(body, Mapping):
        return [body]
    if isinstance(body, bytes):
        text = body.decode("utf-8", errors="replace")
    elif isinstance(body, str):
        text = body
    else:
        raise TypeError(f"Unsupported body type: {type(body).__name__}")

    stripped = text.strip()
    if not stripped:
        return []

    parsed_objects: List[Mapping[str, Any]] = []
    if stripped.startswith("{"):
        try:
            obj = json.loads(stripped)
            if isinstance(obj, Mapping):
                return [obj]
        except ValueError:
            pass

    for line in stripped.splitlines():
        line_s = line.strip()
        if not line_s.startswith("data:"):
            continue
        payload = line_s[5:].strip()
        if not payload or payload == "[DONE]":
            continue
        if payload.startswith("{"):
            try:
                chunk_obj = json.loads(payload)
                if isinstance(chunk_obj, Mapping):
                    parsed_objects.append(chunk_obj)
            except ValueError:
                continue
    return parsed_objects


def _inspect_embedded_error(
    payloads: List[Mapping[str, Any]],
    http_status: int,
) -> Tuple[bool, Optional[str], Optional[int], str, Dict[str, str]]:
    is_2xx = 200 <= http_status <= 299
    for obj in payloads:
        err_node = obj.get("error")
        errors_list = obj.get("errors")
        has_error_key = (
            "error" in obj
            and err_node is not None
            and err_node is not False
            and err_node != ""
            and err_node != {}
        ) or (isinstance(errors_list, list) and len(errors_list) > 0)
        explicit_failure_flag = (
            obj.get("ok") is False
            or obj.get("success") is False
            or str(obj.get("status", "")).strip().lower() in ("error", "failed")
        )

        candidates: List[Mapping[str, Any]] = []
        if isinstance(err_node, Mapping):
            candidates.append(err_node)
        if isinstance(errors_list, list):
            for item in errors_list:
                if isinstance(item, Mapping):
                    candidates.append(item)
        if not candidates and (has_error_key or explicit_failure_flag or "code" in obj or "message" in obj):
            candidates.append(obj)

        raw_code: Optional[Any] = None
        raw_type: Optional[Any] = None
        raw_msg: str = ""
        embedded_hdrs: Dict[str, str] = {}

        if isinstance(err_node, str) and err_node.strip():
            raw_msg = err_node.strip()

        for node in candidates:
            if raw_code is None and node.get("code") is not None and not isinstance(node.get("code"), bool):
                raw_code = node.get("code")
            if raw_type is None and node.get("type") is not None and not isinstance(node.get("type"), bool):
                raw_type = node.get("type")
            if not raw_msg:
                for msg_key in ("message", "detail", "error_description"):
                    val = node.get(msg_key)
                    if isinstance(val, str) and val.strip():
                        raw_msg = val.strip()
                        break
            meta = node.get("metadata")
            if isinstance(meta, Mapping) and isinstance(meta.get("headers"), Mapping):
                embedded_hdrs.update(_normalize_headers(meta["headers"]))

        code_str: Optional[str] = None
        numeric_status: Optional[int] = None
        if raw_code is not None:
            code_str = str(raw_code).strip()
            try:
                parsed_int = int(code_str)
                if 100 <= parsed_int <= 599:
                    numeric_status = parsed_int
            except ValueError:
                pass
        elif raw_type is not None:
            code_str = str(raw_type).strip()

        if is_2xx and not has_error_key and not explicit_failure_flag:
            code_l = code_str.lower() if code_str is not None else ""
            if code_l not in _ALL_KNOWN_ERROR_CODES and (numeric_status is None or numeric_status < 400):
                continue
        elif not has_error_key and not explicit_failure_flag and code_str is None and not raw_msg:
            continue

        return True, code_str, numeric_status, raw_msg, embedded_hdrs

    return False, None, None, "", {}


def classify_upstream_response(
    status_code: int,
    headers: Optional[Mapping[str, Any]] = None,
    body: Union[str, bytes, Mapping[str, Any], None] = None,
    *,
    now_epoch_sec: float = 0.0,
) -> UpstreamResponseClassification:
    http_status = _require_strict_int(status_code, "status_code")
    if http_status < 100 or http_status > 599:
        raise ValueError(f"status_code must be in 100..599, got {http_status}")
    now_f = _require_finite_nonneg_float(now_epoch_sec, "now_epoch_sec")

    norm_headers = _normalize_headers(headers)
    payloads = _extract_body_dicts(body)
    has_emb_err, err_code, emb_http_status, err_msg, emb_headers = _inspect_embedded_error(
        payloads, http_status
    )

    code_lower = err_code.lower() if err_code is not None else ""
    msg_lower = err_msg.lower()
    retry_sec = _extract_retry_after_seconds(norm_headers, emb_headers, now_f)

    is_2xx = 200 <= http_status <= 299
    silent_200 = is_2xx and has_emb_err
    effective_status = emb_http_status if (silent_200 and emb_http_status is not None) else http_status

    is_billing_code = (
        code_lower in _BILLING_ERROR_CODES
        or "code 2314" in msg_lower
        or "payment required" in msg_lower
        or "insufficient credit" in msg_lower
        or "billing hard limit" in msg_lower
    )
    if effective_status == 402 or is_billing_code:
        if silent_200 and effective_status == http_status:
            effective_status = 402
        return UpstreamResponseClassification(
            category=RESPONSE_HARD_QUARANTINE_BILLING,
            http_status=http_status,
            effective_status=effective_status,
            is_ok=False,
            should_retry=False,
            quarantine=True,
            is_silent_http200_error=silent_200,
            retry_after_sec=None,
            provider_error_code=err_code,
            reason=err_msg or "Billing wall or exhausted prepaid credit detected",
        )

    is_deprecated_code = (
        code_lower in _DEPRECATED_ERROR_CODES
        or "decommissioned" in msg_lower
        or "model is deprecated" in msg_lower
        or "model has been retired" in msg_lower
        or "endpoint is retired" in msg_lower
    )
    if effective_status == 410 or is_deprecated_code:
        if silent_200 and effective_status == http_status:
            effective_status = 410
        return UpstreamResponseClassification(
            category=RESPONSE_HARD_QUARANTINE_DEPRECATED,
            http_status=http_status,
            effective_status=effective_status,
            is_ok=False,
            should_retry=False,
            quarantine=True,
            is_silent_http200_error=silent_200,
            retry_after_sec=None,
            provider_error_code=err_code,
            reason=err_msg or "Model or endpoint retired (HTTP 410)",
        )

    is_rate_limit_code = (
        code_lower in _RATE_LIMIT_ERROR_CODES
        or "rate limit" in msg_lower
        or "rate-limit" in msg_lower
        or "too many requests" in msg_lower
        or "10,000 neurons" in msg_lower
        or "10000 neurons" in msg_lower
    )
    if effective_status == 429 or (has_emb_err and is_rate_limit_code):
        if silent_200 and effective_status == http_status:
            effective_status = 429
        return UpstreamResponseClassification(
            category=RESPONSE_TRANSIENT_RATE_LIMIT,
            http_status=http_status,
            effective_status=effective_status,
            is_ok=False,
            should_retry=True,
            quarantine=False,
            is_silent_http200_error=silent_200,
            retry_after_sec=retry_sec,
            provider_error_code=err_code,
            reason=err_msg or "Transient rate limit detected",
        )

    if effective_status in (401, 403):
        return UpstreamResponseClassification(
            category=RESPONSE_HARD_QUARANTINE_AUTH,
            http_status=http_status,
            effective_status=effective_status,
            is_ok=False,
            should_retry=False,
            quarantine=True,
            is_silent_http200_error=silent_200,
            retry_after_sec=None,
            provider_error_code=err_code,
            reason=err_msg or f"Authentication or permission denied (HTTP {effective_status})",
        )

    if effective_status >= 500 or silent_200:
        if silent_200 and effective_status < 400:
            effective_status = 502
        return UpstreamResponseClassification(
            category=RESPONSE_UPSTREAM_SERVER_ERROR,
            http_status=http_status,
            effective_status=effective_status,
            is_ok=False,
            should_retry=True,
            quarantine=False,
            is_silent_http200_error=silent_200,
            retry_after_sec=retry_sec,
            provider_error_code=err_code,
            reason=err_msg or f"Upstream server error (HTTP {effective_status})",
        )

    if 400 <= effective_status <= 499:
        return UpstreamResponseClassification(
            category=RESPONSE_CLIENT_REQUEST_ERROR,
            http_status=http_status,
            effective_status=effective_status,
            is_ok=False,
            should_retry=False,
            quarantine=False,
            is_silent_http200_error=False,
            retry_after_sec=None,
            provider_error_code=err_code,
            reason=err_msg or f"Client request error (HTTP {effective_status})",
        )

    return UpstreamResponseClassification(
        category=RESPONSE_OK,
        http_status=http_status,
        effective_status=http_status,
        is_ok=True,
        should_retry=False,
        quarantine=False,
        is_silent_http200_error=False,
        retry_after_sec=None,
        provider_error_code=None,
        reason="Upstream response healthy",
    )


def compute_effective_daily_capacity(
    rpd: Optional[int] = None,
    rpm: Optional[int] = None,
    tpd: Optional[int] = None,
    tpm: Optional[int] = None,
    tokens_per_request: Optional[int] = None,
    daily_neurons: Optional[int] = None,
    neurons_per_1m_in: Optional[Union[int, float, Fraction]] = None,
    neurons_per_1m_out: Optional[Union[int, float, Fraction]] = None,
    in_tokens: Optional[int] = None,
    out_tokens: Optional[int] = None,
    *,
    minutes_per_day: int = MINUTES_PER_DAY_MAX,
    minute_window_mode: str = "fixed_window",
) -> EffectiveCapacityResult:
    mins = _require_positive_int(minutes_per_day, "minutes_per_day")
    if mins > MINUTES_PER_DAY_MAX:
        raise ValueError(f"minutes_per_day cannot exceed {MINUTES_PER_DAY_MAX}, got {mins}")
    if minute_window_mode not in ("token_bucket", "fixed_window"):
        raise ValueError(f"Unsupported minute_window_mode: {minute_window_mode!r}")

    rpd_v = _require_nonneg_int(rpd, "rpd") if rpd is not None else None
    rpm_v = _require_nonneg_int(rpm, "rpm") if rpm is not None else None
    tpd_v = _require_nonneg_int(tpd, "tpd") if tpd is not None else None
    tpm_v = _require_nonneg_int(tpm, "tpm") if tpm is not None else None
    neurons_v = _require_nonneg_int(daily_neurons, "daily_neurons") if daily_neurons is not None else None

    if rpd_v is None and rpm_v is None and tpd_v is None and tpm_v is None and neurons_v is None:
        raise ValueError("At least one quota clock or daily_neurons must be provided")

    in_tok_v = _require_nonneg_int(in_tokens, "in_tokens") if in_tokens is not None else None
    out_tok_v = _require_nonneg_int(out_tokens, "out_tokens") if out_tokens is not None else None

    if tokens_per_request is not None:
        tok_per_req = _require_positive_int(tokens_per_request, "tokens_per_request")
    elif in_tok_v is not None or out_tok_v is not None:
        tok_per_req = (in_tok_v or 0) + (out_tok_v or 0)
        if tok_per_req <= 0:
            raise ValueError("in_tokens + out_tokens must be > 0 when tokens_per_request is omitted")
    else:
        raise ValueError("tokens_per_request or positive in_tokens + out_tokens is required")

    neurons_per_req: Optional[int] = None
    if neurons_v is not None:
        if neurons_per_1m_in is None or neurons_per_1m_out is None:
            raise ValueError("neurons_per_1m_in and neurons_per_1m_out are required when daily_neurons is set")
        if in_tok_v is None or out_tok_v is None:
            raise ValueError("in_tokens and out_tokens are required when daily_neurons is set")
        rate_in = _to_exact_fraction(neurons_per_1m_in, "neurons_per_1m_in")
        rate_out = _to_exact_fraction(neurons_per_1m_out, "neurons_per_1m_out")
        if rate_in < 0 or rate_out < 0:
            raise ValueError("Neuron rates per 1M tokens must be >= 0")
        exact_neurons = (
            Fraction(in_tok_v, 1) * rate_in + Fraction(out_tok_v, 1) * rate_out
        ) / Fraction(1_000_000, 1)
        neurons_per_req = math.ceil(exact_neurons)
        if neurons_per_req <= 0:
            raise ValueError("Computed neurons_per_request must be > 0")

    clock_ceilings: Dict[str, int] = {}
    if rpd_v is not None:
        clock_ceilings["RPD"] = rpd_v
    if rpm_v is not None:
        clock_ceilings["RPM"] = rpm_v * mins
    if tpd_v is not None:
        clock_ceilings["TPD"] = tpd_v // tok_per_req
    if tpm_v is not None:
        if tok_per_req > tpm_v:
            clock_ceilings["TPM"] = 0
        elif minute_window_mode == "fixed_window":
            clock_ceilings["TPM"] = (tpm_v // tok_per_req) * mins
        else:
            clock_ceilings["TPM"] = (tpm_v * mins) // tok_per_req
    if neurons_v is not None and neurons_per_req is not None:
        clock_ceilings["NEURONS"] = neurons_v // neurons_per_req

    if tpm_v is not None and tok_per_req > tpm_v:
        return EffectiveCapacityResult(
            effective_daily_requests=0,
            limiting_clock=CLOCK_LOCKOUT_SINGLE_REQ_TPM,
            clock_ceilings=clock_ceilings,
            tokens_per_request=tok_per_req,
            neurons_per_request=neurons_per_req,
            is_locked_out=True,
        )

    if tpd_v is not None and tok_per_req > tpd_v:
        return EffectiveCapacityResult(
            effective_daily_requests=0,
            limiting_clock=CLOCK_LOCKOUT_SINGLE_REQ_TPD,
            clock_ceilings=clock_ceilings,
            tokens_per_request=tok_per_req,
            neurons_per_request=neurons_per_req,
            is_locked_out=True,
        )

    priority_order = ("RPD", "RPM", "TPD", "TPM", "NEURONS")
    ordered_items = [
        (k, clock_ceilings[k]) for k in priority_order if k in clock_ceilings
    ]
    lim_clock, min_cap = min(ordered_items, key=lambda kv: kv[1])
    return EffectiveCapacityResult(
        effective_daily_requests=min_cap,
        limiting_clock=lim_clock,
        clock_ceilings=clock_ceilings,
        tokens_per_request=tok_per_req,
        neurons_per_request=neurons_per_req,
        is_locked_out=(min_cap == 0),
    )


def evaluate_billing_cliff(
    mode: str,
    current_usage: int,
    delta_usage: int,
    *,
    waiver_threshold_cents: int = 500,
    max_free_units: int = 2,
    base_plan_fee_cents: int = 2_500,
    extra_unit_fee_cents: int = 1_000,
    soft_budget_cents: int = 1_000,
    hard_spend_cap_cents: Optional[int] = None,
    safety_margin_bps: int = 8_000,
) -> BillingCliffDecision:
    cur = _require_nonneg_int(current_usage, "current_usage")
    delta = _require_nonneg_int(delta_usage, "delta_usage")
    margin_bps = _require_strict_int(safety_margin_bps, "safety_margin_bps")
    if margin_bps <= 0 or margin_bps > BPS_FULL_SCALE:
        raise ValueError(f"safety_margin_bps must be in 1..{BPS_FULL_SCALE}, got {margin_bps}")
    projected = cur + delta

    if mode == CLIFF_MODE_RETROACTIVE_FIRST_CENT:
        tau = _require_positive_int(waiver_threshold_cents, "waiver_threshold_cents")
        cutoff = (tau * margin_bps) // BPS_FULL_SCALE
        bill_before = 0 if cur <= tau else cur
        bill_after = 0 if projected <= tau else projected
        marginal = bill_after - bill_before
        cliff_hit = cur <= tau and projected > tau
        admitted = projected <= cutoff
        action = "ADMIT" if admitted else ("BLOCK_RETROACTIVE_CLIFF" if projected > tau else "BLOCK_SAFETY_MARGIN")
        return BillingCliffDecision(
            mode=mode,
            admitted=admitted,
            cliff_triggered=cliff_hit,
            unbounded_warning=False,
            bill_before_cents=bill_before,
            bill_after_cents=bill_after,
            marginal_cost_cents=marginal,
            preventive_cutoff_limit=cutoff,
            projected_total=projected,
            action=action,
            reason=(
                f"Retroactive first-cent waiver tau={tau} cents; projected={projected} cents, "
                f"bill_after={bill_after} cents, cutoff={cutoff} cents"
            ),
        )

    if mode == CLIFF_MODE_STEP_SUBSCRIPTION_JUMP:
        k_free = _require_nonneg_int(max_free_units, "max_free_units")
        base_fee = _require_nonneg_int(base_plan_fee_cents, "base_plan_fee_cents")
        unit_fee = _require_nonneg_int(extra_unit_fee_cents, "extra_unit_fee_cents")
        bill_before = 0 if cur <= k_free else base_fee + unit_fee * (cur - k_free)
        bill_after = 0 if projected <= k_free else base_fee + unit_fee * (projected - k_free)
        marginal = bill_after - bill_before
        cliff_hit = cur <= k_free and projected > k_free
        admitted = projected <= k_free
        return BillingCliffDecision(
            mode=mode,
            admitted=admitted,
            cliff_triggered=cliff_hit,
            unbounded_warning=False,
            bill_before_cents=bill_before,
            bill_after_cents=bill_after,
            marginal_cost_cents=marginal,
            preventive_cutoff_limit=k_free,
            projected_total=projected,
            action="ADMIT" if admitted else "BLOCK_STEP_TIER_JUMP",
            reason=(
                f"Step tier free_units={k_free}; projected={projected} units triggers "
                f"bill_after={bill_after} cents (marginal={marginal} cents)"
            ),
        )

    if mode == CLIFF_MODE_UNBOUNDED_OVERAGE:
        soft_b = _require_positive_int(soft_budget_cents, "soft_budget_cents")
        has_hard = hard_spend_cap_cents is not None
        eff_cap = _require_positive_int(hard_spend_cap_cents, "hard_spend_cap_cents") if has_hard else soft_b
        cutoff = (eff_cap * margin_bps) // BPS_FULL_SCALE
        admitted = projected <= cutoff
        return BillingCliffDecision(
            mode=mode,
            admitted=admitted,
            cliff_triggered=projected > eff_cap,
            unbounded_warning=(not has_hard),
            bill_before_cents=cur,
            bill_after_cents=projected,
            marginal_cost_cents=delta,
            preventive_cutoff_limit=cutoff,
            projected_total=projected,
            action="ADMIT" if admitted else "BLOCK_PREVENTIVE_CUTOFF",
            reason=(
                f"Unbounded overage guard (hard_cap_configured={has_hard}); "
                f"projected={projected} cents vs preventive_cutoff={cutoff} cents"
            ),
        )

    raise ValueError(f"Unsupported billing cliff mode: {mode!r}")


class VilleRateLimitCircuitBreaker:
    """Exact rational Ville (1939) test-martingale circuit breaker against H0: P(X_t=1) <= p0."""

    def __init__(
        self,
        p0: Union[Fraction, int, float, str] = Fraction(1, 20),
        alpha: Union[Fraction, int, float, str] = Fraction(1, 20),
        lam: Union[Fraction, int, float, str] = Fraction(1, 1),
    ) -> None:
        p0_f = _to_exact_fraction(p0, "p0")
        alpha_f = _to_exact_fraction(alpha, "alpha")
        lam_f = _to_exact_fraction(lam, "lam")

        if p0_f <= 0 or p0_f >= 1:
            raise ValueError(f"p0 must be strictly in (0, 1), got {p0_f}")
        if alpha_f <= 0 or alpha_f >= 1:
            raise ValueError(f"alpha must be strictly in (0, 1), got {alpha_f}")
        max_lam = Fraction(1, 1) / p0_f
        if lam_f <= 0 or lam_f > max_lam:
            raise ValueError(f"lam must satisfy 0 < lam <= 1/p0 ({max_lam}) to preserve W_t >= 0, got {lam_f}")

        self._p0: Fraction = p0_f
        self._alpha: Fraction = alpha_f
        self._lam: Fraction = lam_f
        self._threshold: Fraction = Fraction(1, 1) / alpha_f
        self._wealth: Fraction = Fraction(1, 1)
        self._steps: int = 0
        self._tripped: bool = False

    @property
    def p0(self) -> Fraction:
        return self._p0

    @property
    def alpha(self) -> Fraction:
        return self._alpha

    @property
    def lam(self) -> Fraction:
        return self._lam

    @property
    def threshold(self) -> Fraction:
        return self._threshold

    @property
    def wealth(self) -> Fraction:
        return self._wealth

    @property
    def steps(self) -> int:
        return self._steps

    @property
    def state(self) -> str:
        return BREAKER_STATE_OPEN if self._tripped else BREAKER_STATE_CLOSED

    @property
    def tripped(self) -> bool:
        return self._tripped

    def reset(self) -> None:
        self._wealth = Fraction(1, 1)
        self._steps = 0
        self._tripped = False

    def observe(self, is_rate_limited: Union[int, bool]) -> VilleMartingaleStep:
        if isinstance(is_rate_limited, bool):
            x_t = 1 if is_rate_limited else 0
        else:
            x_t = _require_strict_int(is_rate_limited, "is_rate_limited")
            if x_t not in (0, 1):
                raise ValueError(f"is_rate_limited must be 0, 1, or bool, got {x_t}")

        factor = Fraction(1, 1) + self._lam * (Fraction(x_t, 1) - self._p0)
        if factor < 0:
            raise RuntimeError("Ville martingale multiplier became negative")
        self._wealth = self._wealth * factor
        self._steps += 1
        if self._wealth >= self._threshold:
            self._tripped = True

        return VilleMartingaleStep(
            step=self._steps,
            x_t=x_t,
            wealth=self._wealth,
            threshold=self._threshold,
            state=self.state,
            tripped=self._tripped,
            confidence=Fraction(1, 1) - self._alpha,
        )


def verify_module_source_hygiene(source_text: str) -> SourceHygieneReport:
    tree = ast.parse(source_text)
    assert_count = sum(1 for node in ast.walk(tree) if isinstance(node, ast.Assert))
    ascii36_count = source_text.count(chr(36))
    return SourceHygieneReport(
        is_clean=(assert_count == 0 and ascii36_count == 0),
        assert_node_count=assert_count,
        ascii_36_byte_count=ascii36_count,
    )


__all__ = [
    "BPS_FULL_SCALE",
    "BREAKER_STATE_CLOSED",
    "BREAKER_STATE_OPEN",
    "BillingCliffDecision",
    "CLIFF_MODE_RETROACTIVE_FIRST_CENT",
    "CLIFF_MODE_STEP_SUBSCRIPTION_JUMP",
    "CLIFF_MODE_UNBOUNDED_OVERAGE",
    "CLOCK_LOCKOUT_SINGLE_REQ_TPD",
    "CLOCK_LOCKOUT_SINGLE_REQ_TPM",
    "EffectiveCapacityResult",
    "MINUTES_PER_DAY_MAX",
    "RESPONSE_CLIENT_REQUEST_ERROR",
    "RESPONSE_HARD_QUARANTINE_AUTH",
    "RESPONSE_HARD_QUARANTINE_BILLING",
    "RESPONSE_HARD_QUARANTINE_DEPRECATED",
    "RESPONSE_OK",
    "RESPONSE_TRANSIENT_RATE_LIMIT",
    "RESPONSE_UPSTREAM_SERVER_ERROR",
    "SourceHygieneReport",
    "UpstreamResponseClassification",
    "VilleMartingaleStep",
    "VilleRateLimitCircuitBreaker",
    "classify_upstream_response",
    "compute_effective_daily_capacity",
    "evaluate_billing_cliff",
    "parse_reset_header_seconds",
    "verify_module_source_hygiene",
]
