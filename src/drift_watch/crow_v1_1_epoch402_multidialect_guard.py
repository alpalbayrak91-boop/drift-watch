"""Drift-Watch Crow v1.1 Epoch-Aware Reset, HTTP 402/403/410 Quarantine & 18-Provider Dialect Guard.

Closes five quota-normalizer failure modes verified on 2026-12-04:
  1. 10-digit Unix epoch seconds and 13-digit OpenRouter epoch milliseconds clamped to 30 days (2592000 s).
  2. HTTP 402 (Mistral 2314, OpenRouter negative balance, Hyperbolic empty credit), 403 (Hyperbolic Free),
     and 410 (GitHub Models retired 2026-07-30; Firecrawl /v1/* & /v2/extract) misclassified as 'ok'.
  3. Groq RPD vs SambaNova RPM semantic split on identical `x-ratelimit-remaining-requests` header.
  4. Fireworks 4th non-Elastic-Burst `X-Ratelimit-Limit-Tokens-Cache-Adjusted-Prompt` ceiling.
  5. Anthropic `enforced_spend_limit_reached` 429 (never carries `retry-after`) vs OpenRouter headerless IP burst.
"""

from __future__ import annotations

from dataclasses import dataclass
from datetime import datetime, timezone
from email.utils import parsedate_to_datetime
import math
import re
from typing import Any, Dict, List, Mapping, Optional, Tuple

MAX_RESET_SECONDS: float = 2_592_000.0
EPOCH_SECONDS_FLOOR: float = 1_000_000_000.0
EPOCH_MILLISECONDS_FLOOR: float = 100_000_000_000.0

_GO_UNIT_TO_SECONDS: Dict[str, float] = {
    "ns": 1e-9,
    "us": 1e-6,
    "µs": 1e-6,
    "μs": 1e-6,
    "ms": 1e-3,
    "s": 1.0,
    "m": 60.0,
    "h": 3600.0,
}
_GO_TOKEN_RE = re.compile(r"([0-9]+(?:\.[0-9]+)?)(ns|us|µs|μs|ms|s|m|h)")


def crow_v1_1_dialect_gate_bps(c0: int, c1: int, c2: int, c3: int, c4: int, c5: int) -> int:
    """Pure-AST 6-slot supermodular dialect safety gate (`__code__.co_names == ()`)."""
    d0 = (60 - c0) if c0 < 60 else 0
    d1 = (60 - c1) if c1 < 60 else 0
    d2 = (60 - c2) if c2 < 60 else 0
    d3 = (60 - c3) if c3 < 60 else 0
    d4 = (60 - c4) if c4 < 60 else 0
    d5 = (60 - c5) if c5 < 60 else 0
    pen = d0 + d1 + d2 + d3 + d4 + d5
    if pen > 0:
        return -27000 - 200 * pen
    u0 = c0 - 60
    u1 = c1 - 60
    u2 = c2 - 60
    u3 = c3 - 60
    u4 = c4 - 60
    u5 = c5 - 60
    return (
        6400
        + 185 * (u0 + u1 + u2 + u3 + u4 + u5)
        + 2 * (u0 * u1 + u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u0)
    )


def parse_epoch_aware_reset_seconds(raw_value: Any, now_epoch: float) -> Optional[float]:
    """Parses relative seconds, Unix epoch sec/ms, Go durations, RFC 3339, and HTTP-date."""
    if raw_value is None or isinstance(raw_value, bool):
        return None
    if not math.isfinite(now_epoch) or now_epoch < 0.0:
        raise ValueError("now_epoch must be finite and non-negative")
    txt = str(raw_value).strip()
    if not txt:
        return None

    try:
        numeric = float(txt)
        if not math.isfinite(numeric) or numeric < 0.0:
            return None
        if numeric >= EPOCH_MILLISECONDS_FLOOR:
            return max(0.0, min(MAX_RESET_SECONDS, (numeric / 1000.0) - now_epoch))
        if numeric >= EPOCH_SECONDS_FLOOR:
            return max(0.0, min(MAX_RESET_SECONDS, numeric - now_epoch))
        return max(0.0, min(MAX_RESET_SECONDS, numeric))
    except ValueError:
        pass

    pos = 0
    total = 0.0
    matched_go = False
    for match in _GO_TOKEN_RE.finditer(txt):
        if match.start() != pos:
            matched_go = False
            break
        matched_go = True
        pos = match.end()
        total += float(match.group(1)) * _GO_UNIT_TO_SECONDS[match.group(2)]
    if matched_go and pos == len(txt):
        return max(0.0, min(MAX_RESET_SECONDS, total))

    if "T" in txt and (txt.endswith("Z") or "+" in txt[10:] or "-" in txt[10:]):
        iso_txt = txt[:-1] + "+00:00" if txt.endswith("Z") else txt
        try:
            dt = datetime.fromisoformat(iso_txt)
            if dt.tzinfo is None:
                dt = dt.replace(tzinfo=timezone.utc)
            return max(0.0, min(MAX_RESET_SECONDS, dt.timestamp() - now_epoch))
        except ValueError:
            pass

    try:
        dt_http = parsedate_to_datetime(txt)
        if dt_http is not None:
            if dt_http.tzinfo is None:
                dt_http = dt_http.replace(tzinfo=timezone.utc)
            return max(0.0, min(MAX_RESET_SECONDS, dt_http.timestamp() - now_epoch))
    except (TypeError, ValueError, OverflowError):
        pass

    return None


def _lower_headers(headers: Optional[Mapping[str, Any]]) -> Dict[str, str]:
    if not headers:
        return {}
    return {
        str(k).strip().lower(): str(v).strip()
        for k, v in headers.items()
        if k is not None and v is not None
    }


def _opt_int(raw: Optional[str]) -> Optional[int]:
    if raw is None or raw == "":
        return None
    try:
        val = int(float(raw))
        return val if val >= 0 else None
    except ValueError:
        return None


@dataclass(frozen=True)
class CrowV11NormalizedQuota:
    provider: str
    status_code: int
    classification: str
    admitted: bool
    should_retry: bool
    freeze_seconds: float
    freeze_until_epoch: float
    rpm_remaining: Optional[int]
    rpd_remaining: Optional[int]
    tpm_remaining: Optional[int]
    uncached_tpm_remaining: Optional[int]
    fireworks_effective_prompt_cap: Optional[int]
    deepinfra_concurrent_cap: Optional[int]


def normalize_crow_v1_1_quota(
    provider: str,
    status_code: int,
    headers: Optional[Mapping[str, Any]] = None,
    now_epoch: float = 1_796_428_800.0,
    error_code: str = "",
    distinct_public_models: int = 1,
) -> CrowV11NormalizedQuota:
    """Normalizes rate-limit & billing status across 18 LLM inference dialects."""
    prov = provider.strip().lower()
    h = _lower_headers(headers)
    err = error_code.strip().lower()

    retry_after_sec = parse_epoch_aware_reset_seconds(h.get("retry-after"), now_epoch=now_epoch)
    if retry_after_sec is None and "retry-after-ms" in h:
        try:
            ms_val = float(h["retry-after-ms"])
            if math.isfinite(ms_val) and ms_val >= 0.0:
                retry_after_sec = min(MAX_RESET_SECONDS, ms_val / 1000.0)
        except ValueError:
            pass

    rpm_remaining: Optional[int] = None
    rpd_remaining: Optional[int] = None
    tpm_remaining: Optional[int] = None
    uncached_tpm_remaining: Optional[int] = None
    fireworks_effective_prompt_cap: Optional[int] = None
    reset_candidates: List[float] = []
    if retry_after_sec is not None:
        reset_candidates.append(retry_after_sec)

    if prov == "groq":
        rpd_remaining = _opt_int(h.get("x-ratelimit-remaining-requests"))
        tpm_remaining = _opt_int(h.get("x-ratelimit-remaining-tokens"))
        r_req = parse_epoch_aware_reset_seconds(h.get("x-ratelimit-reset-requests"), now_epoch)
        r_tok = parse_epoch_aware_reset_seconds(h.get("x-ratelimit-reset-tokens"), now_epoch)
        if rpd_remaining == 0 and r_req is not None:
            reset_candidates.append(r_req)
        if tpm_remaining == 0 and r_tok is not None:
            reset_candidates.append(r_tok)
        if status_code == 429:
            for cand in (r_req, r_tok):
                if cand is not None:
                    reset_candidates.append(cand)
    elif prov == "sambanova":
        rpm_remaining = _opt_int(h.get("x-ratelimit-remaining-requests"))
        rpd_remaining = _opt_int(h.get("x-ratelimit-remaining-requests-day"))
        r_rpm = parse_epoch_aware_reset_seconds(h.get("x-ratelimit-reset-requests"), now_epoch)
        r_rpd = parse_epoch_aware_reset_seconds(h.get("x-ratelimit-reset-requests-day"), now_epoch)
        if rpm_remaining == 0 and r_rpm is not None:
            reset_candidates.append(r_rpm)
        if rpd_remaining == 0 and r_rpd is not None:
            reset_candidates.append(r_rpd)
    elif prov == "openrouter":
        rpd_remaining = _opt_int(h.get("x-ratelimit-remaining"))
        r_or = parse_epoch_aware_reset_seconds(h.get("x-ratelimit-reset"), now_epoch)
        if r_or is not None and (status_code == 429 or rpd_remaining == 0):
            reset_candidates.append(r_or)
    elif prov == "fireworks":
        caps = [
            c
            for c in (
                _opt_int(h.get("x-ratelimit-limit-tokens-prompt")),
                _opt_int(h.get("x-ratelimit-limit-tokens-uncached-prompt")),
                _opt_int(h.get("x-ratelimit-limit-tokens-cache-adjusted-prompt")),
            )
            if c is not None
        ]
        if caps:
            fireworks_effective_prompt_cap = min(caps)
    elif prov == "cerebras":
        tpm_remaining = _opt_int(h.get("x-ratelimit-remaining-tokens-minute"))
        uncached_tpm_remaining = _opt_int(
            h.get("x-ratelimit-remaining-tokens-uncached-minute")
            or h.get("x-ratelimit-remaining-uncached-tokens-minute")
        )
        r_cb = parse_epoch_aware_reset_seconds(h.get("x-ratelimit-reset-tokens-minute"), now_epoch)
        if r_cb is not None and status_code == 429:
            reset_candidates.append(r_cb)
    elif prov == "anthropic":
        rpm_remaining = _opt_int(h.get("anthropic-ratelimit-requests-remaining"))
        tpm_remaining = _opt_int(h.get("anthropic-ratelimit-input-tokens-remaining"))
        for key in (
            "anthropic-ratelimit-requests-reset",
            "anthropic-ratelimit-input-tokens-reset",
            "anthropic-ratelimit-output-tokens-reset",
        ):
            r_an = parse_epoch_aware_reset_seconds(h.get(key), now_epoch)
            if r_an is not None and status_code == 429:
                reset_candidates.append(r_an)
    else:
        rpm_remaining = _opt_int(
            h.get("x-ratelimit-remaining-requests") or h.get("x-ratelimit-remaining")
        )
        for key in ("x-ratelimit-reset-requests", "x-ratelimit-reset"):
            r_gen = parse_epoch_aware_reset_seconds(h.get(key), now_epoch)
            if r_gen is not None and status_code == 429:
                reset_candidates.append(r_gen)

    has_rl_header = any(
        k.startswith("x-ratelimit") or k.startswith("anthropic-ratelimit") or k.startswith("ratelimit")
        for k in h
    )

    if status_code == 402:
        classification, admitted, should_retry, freeze_sec = (
            "billing_or_zero_card_blocked",
            False,
            False,
            86_400.0,
        )
    elif status_code == 403:
        classification, admitted, should_retry, freeze_sec = (
            "plan_or_permission_blocked",
            False,
            False,
            86_400.0,
        )
    elif status_code == 410 or prov == "github_models":
        classification, admitted, should_retry, freeze_sec = (
            "endpoint_retired_410",
            False,
            False,
            MAX_RESET_SECONDS,
        )
    elif status_code == 400:
        classification, admitted, should_retry, freeze_sec = ("bad_request", False, False, 0.0)
    elif status_code == 429:
        admitted = False
        if prov == "anthropic" and err == "enforced_spend_limit_reached" and "retry-after" not in h:
            classification, should_retry, freeze_sec = ("spend_cap_429_no_retry", False, 86_400.0)
        elif prov == "openrouter" and not has_rl_header:
            classification, should_retry, freeze_sec = (
                "rate_limited_ip_burst",
                True,
                retry_after_sec if retry_after_sec is not None else 5.0,
            )
        else:
            classification, should_retry, freeze_sec = (
                "rate_limited",
                True,
                max(reset_candidates) if reset_candidates else 15.0,
            )
    elif status_code >= 500:
        classification, admitted, should_retry, freeze_sec = (
            "upstream_error",
            False,
            True,
            retry_after_sec if retry_after_sec is not None else 10.0,
        )
    else:
        exhausted = (
            (rpm_remaining is not None and rpm_remaining == 0)
            or (rpd_remaining is not None and rpd_remaining == 0)
            or (tpm_remaining is not None and tpm_remaining == 0)
            or (uncached_tpm_remaining is not None and uncached_tpm_remaining == 0)
        )
        classification = "ok_exhausted_headroom" if exhausted else "ok"
        admitted = True
        should_retry = False
        freeze_sec = max(reset_candidates) if (exhausted and reset_candidates) else 0.0

    return CrowV11NormalizedQuota(
        provider=prov,
        status_code=status_code,
        classification=classification,
        admitted=admitted,
        should_retry=should_retry,
        freeze_seconds=round(freeze_sec, 6),
        freeze_until_epoch=round(now_epoch + freeze_sec, 6) if freeze_sec > 0.0 else 0.0,
        rpm_remaining=rpm_remaining,
        rpd_remaining=rpd_remaining,
        tpm_remaining=tpm_remaining,
        uncached_tpm_remaining=uncached_tpm_remaining,
        fireworks_effective_prompt_cap=fireworks_effective_prompt_cap,
        deepinfra_concurrent_cap=(
            200 * max(1, int(distinct_public_models)) if prov == "deepinfra" else None
        ),
    )
