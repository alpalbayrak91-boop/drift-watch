#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT OR Apache-2.0
"""Quota-vs-Infrastructure Counter Isolation, Reset-Window Parser, and
Payload-Cliff Zero-Overage Capability Router.

Prevents two production failure modes in multi-provider autonomous LLM workers:
  1. Quota exhaustion (`QUOTA_LIMIT_EXHAUSTED` / HTTP 429 window caps) falsely
     incrementing infrastructure dead-letter counters (`infra_failures -> 8/8`)
     or polling blindly every 3600s when human-readable reset strings are stored.
  2. Routing large or ZDR-sensitive payloads to free-tier endpoints with hidden
     payload cliffs (e.g. >8 KiB empty responses), non-ZDR training policies,
     global card-triggered PAYG conversion, or pre-sunset cutoffs.
"""

from __future__ import annotations

from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
import re
from typing import Any, Dict, List, Mapping, Optional, Tuple
from zoneinfo import ZoneInfo

GUARD_VERSION = "1.0.0"

_RESET_UTC_HHMM_RE = re.compile(r"\b(\d{1,2}):(\d{2})\s*UTC\b", re.IGNORECASE)
_RESET_SAME_DAY_RE = re.compile(
    r"Resets\s+at\s+(\d{1,2}):(\d{2})\s*(AM|PM)\b",
    re.IGNORECASE,
)
_RESET_MONTH_DAY_RE = re.compile(
    r"Resets\s+([A-Za-z]{3})\s+(\d{1,2})\s+at\s+(\d{1,2}):(\d{2})\s*(AM|PM)\b",
    re.IGNORECASE,
)
_MONTH_MAP: Dict[str, int] = {
    "jan": 1, "feb": 2, "mar": 3, "apr": 4, "may": 5, "jun": 6,
    "jul": 7, "aug": 8, "sep": 9, "oct": 10, "nov": 11, "dec": 12,
}


@dataclass(frozen=True)
class EndpointQuotaCapabilitySpec:
    route_id: str
    card_required: bool
    hard_cap_zero_overage: bool
    commercial_allowed: bool
    zdr_compliant: bool
    has_active_sunset: bool
    rpm_cap: int
    tpm_cap: int
    rpd_cap: int
    max_payload_bytes: int
    p95_latency_10kb_sec: float
    error_rate_24h: float
    supports_short_reply: bool
    supports_read_10kb: bool
    supports_tool_call: bool


def parse_quota_reset_text_to_utc(
    reset_text: Optional[str],
    *,
    now_utc: datetime,
    default_tz_name: str = "UTC",
    post_reset_buffer_sec: int = 90,
    fallback_sec: int = 3_600,
) -> Tuple[datetime, str]:
    """Parse human-readable quota reset text into a UTC wakeup timestamp."""
    if now_utc.tzinfo is None:
        raise ValueError("now_utc must be timezone-aware")
    if post_reset_buffer_sec < 1 or fallback_sec < 1:
        raise ValueError("post_reset_buffer_sec and fallback_sec must be >= 1")

    now_u = now_utc.astimezone(timezone.utc)
    raw = (reset_text or "").strip()
    if not raw:
        return now_u + timedelta(seconds=fallback_sec), "FALLBACK_EMPTY_RESET_TEXT"

    m_utc = _RESET_UTC_HHMM_RE.search(raw)
    if m_utc:
        hh, mm = int(m_utc.group(1)), int(m_utc.group(2))
        if 0 <= hh <= 23 and 0 <= mm <= 59:
            cand = now_u.replace(hour=hh, minute=mm, second=0, microsecond=0)
            if cand <= now_u:
                cand += timedelta(days=1)
            return cand + timedelta(seconds=post_reset_buffer_sec), "PARSED_EXPLICIT_UTC"

    local_tz = ZoneInfo(default_tz_name)
    now_local = now_u.astimezone(local_tz)

    m_md = _RESET_MONTH_DAY_RE.search(raw)
    if m_md:
        mon_str, day_s, hh_s, mm_s, ampm = m_md.groups()
        mon = _MONTH_MAP.get(mon_str.lower())
        if mon is not None:
            hh24 = (int(hh_s) % 12) + (12 if ampm.upper() == "PM" else 0)
            year = now_local.year
            cand_local = datetime(year, mon, int(day_s), hh24, int(mm_s), 0, tzinfo=local_tz)
            if cand_local < now_local - timedelta(days=180):
                cand_local = datetime(year + 1, mon, int(day_s), hh24, int(mm_s), 0, tzinfo=local_tz)
            cand_u = cand_local.astimezone(timezone.utc)
            if cand_u <= now_u:
                return now_u + timedelta(seconds=post_reset_buffer_sec), "PARSED_MONTH_DAY_LOCAL"
            return cand_u + timedelta(seconds=post_reset_buffer_sec), "PARSED_MONTH_DAY_LOCAL"

    m_sd = _RESET_SAME_DAY_RE.search(raw)
    if m_sd:
        hh_s, mm_s, ampm = m_sd.groups()
        hh24 = (int(hh_s) % 12) + (12 if ampm.upper() == "PM" else 0)
        cand_local = now_local.replace(hour=hh24, minute=int(mm_s), second=0, microsecond=0)
        if cand_local <= now_local:
            cand_local += timedelta(days=1)
        return cand_local.astimezone(timezone.utc) + timedelta(seconds=post_reset_buffer_sec), "PARSED_SAME_DAY_LOCAL"

    return now_u + timedelta(seconds=fallback_sec), "FALLBACK_UNPARSEABLE_RESET_TEXT"


def evaluate_quota_vs_infra_transition(
    *,
    is_quota_exhausted: bool,
    infra_failures: int,
    quota_deferrals: int,
    max_infra_failures: int = 8,
    live_reset_text: Optional[str] = None,
    cached_reset_text: Optional[str] = None,
    now_utc: datetime,
    account_tz_name: str = "UTC",
) -> Dict[str, Any]:
    """Isolate quota exhaustion from dead-letter infrastructure retry counters."""
    if infra_failures < 0 or quota_deferrals < 0 or max_infra_failures < 1:
        raise ValueError("Invalid counter bounds")

    if is_quota_exhausted:
        chosen_text = (live_reset_text or "").strip() or (cached_reset_text or "").strip()
        wake_utc, source = parse_quota_reset_text_to_utc(
            chosen_text,
            now_utc=now_utc,
            default_tz_name=account_tz_name,
        )
        wait_sec = max(0, int((wake_utc - now_utc.astimezone(timezone.utc)).total_seconds()))
        dead_letter = infra_failures >= max_infra_failures
        return {
            "next_state": "DEAD_LETTER_MANUAL_REVIEW" if dead_letter else "DEFERRED_QUOTA_WAIT",
            "next_infra_failures": infra_failures,
            "next_quota_deferrals": quota_deferrals + 1,
            "dead_letter_triggered": dead_letter,
            "wake_at_utc": wake_utc.isoformat(),
            "wait_seconds": wait_sec,
            "reset_source": source,
        }

    next_infra = infra_failures + 1
    dead_letter = next_infra >= max_infra_failures
    backoff_sec = min(3_600, 60 * (2 ** min(6, infra_failures)))
    wake_utc = now_utc.astimezone(timezone.utc) + timedelta(seconds=backoff_sec)
    return {
        "next_state": "DEAD_LETTER_MANUAL_REVIEW" if dead_letter else "INFRA_BACKOFF_RETRY",
        "next_infra_failures": next_infra,
        "next_quota_deferrals": quota_deferrals,
        "dead_letter_triggered": dead_letter,
        "wake_at_utc": wake_utc.isoformat(),
        "wait_seconds": backoff_sec,
        "reset_source": "INFRA_EXPONENTIAL_BACKOFF",
    }


def rank_zero_overage_capability_routes(
    specs: List[EndpointQuotaCapabilitySpec],
    *,
    probe_kind: str,
    payload_bytes: int,
    estimated_tokens: int,
    requires_zdr: bool,
    commercial_workload: bool,
    max_latency_sec: float = 30.0,
    usage_by_route: Optional[Mapping[str, Tuple[int, int]]] = None,
) -> List[Dict[str, Any]]:
    """Filter and rank cardless zero-overage endpoints under Lock-80 TPM/RPD guards."""
    if probe_kind not in ("short_reply", "read_10kb", "tool_call"):
        raise ValueError(f"Unsupported probe_kind: {probe_kind}")
    if payload_bytes < 0 or estimated_tokens < 0:
        raise ValueError("payload_bytes and estimated_tokens must be non-negative")

    usage = usage_by_route or {}
    scored: List[Tuple[float, Dict[str, Any]]] = []

    for sp in specs:
        if sp.card_required or (not sp.hard_cap_zero_overage) or sp.has_active_sunset:
            continue
        if commercial_workload and not sp.commercial_allowed:
            continue
        if requires_zdr and not sp.zdr_compliant:
            continue
        if payload_bytes > sp.max_payload_bytes:
            continue
        if probe_kind == "short_reply" and not sp.supports_short_reply:
            continue
        if probe_kind == "read_10kb" and not sp.supports_read_10kb:
            continue
        if probe_kind == "tool_call" and not sp.supports_tool_call:
            continue
        if sp.p95_latency_10kb_sec > max_latency_sec and payload_bytes >= 8_192:
            continue

        used_tpm, used_rpd = usage.get(sp.route_id, (0, 0))
        lock80_tpm = (80 * sp.tpm_cap) // 100
        lock80_rpd = max(1, (80 * sp.rpd_cap) // 100)
        if used_tpm + estimated_tokens > lock80_tpm:
            continue
        if used_rpd + 1 > lock80_rpd:
            continue

        safe_cpm = max(1, min(sp.rpm_cap, lock80_tpm // max(1, estimated_tokens)))
        score = round((1.0 - sp.error_rate_24h) * 100.0 - 1.8 * sp.p95_latency_10kb_sec, 4)
        scored.append((
            score,
            {
                "route_id": sp.route_id,
                "score": score,
                "lock80_tpm": lock80_tpm,
                "lock80_rpd": lock80_rpd,
                "safe_calls_per_min": safe_cpm,
            },
        ))

    scored.sort(key=lambda item: (-item[0], item[1]["route_id"]))
    return [row for _, row in scored]
