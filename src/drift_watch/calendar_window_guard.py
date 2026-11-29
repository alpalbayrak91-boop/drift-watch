# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
r"""Pure-integer Gregorian calendar bijection, ISO-8601 UTC validator, and quota cooldown guard.

Closes regex-only calendar spoofing (e.g. ``2026-02-29``, ``2026-02-31``, ``2026-11-31``,
``2100-02-29``) and asymmetric backdated cooldown bypasses in cloud free-tier quota ledgers.
Backed by 12 Pure-Init Lean 4 theorems in ``formal/DriftWatchCalendarWindowSoundness.lean``.
"""
from __future__ import annotations

import hashlib
import re
from dataclasses import dataclass
from typing import Any

from .merkle_transparency import jcs_canonical_bytes

ISO8601_UTC_RE = re.compile(
    r"\A([0-9]{4})-([0-9]{2})-([0-9]{2})T([0-9]{2}):([0-9]{2}):([0-9]{2})(?:\.([0-9]{3}))?Z\Z"
)
SAFE_ASCII_TOKEN_RE = re.compile(r"\A[A-Za-z0-9_.:-]{1,96}\Z")

FORBIDDEN_INVISIBLE_ORDS = frozenset({
    127, 160, 173, 1564,
    8203, 8204, 8205, 8206, 8207,
    8232, 8233, 8234, 8235, 8236, 8237, 8238,
    8288, 8294, 8295, 8296, 8297, 65279,
})

EPOCH_2026_START_MS = 1_767_225_600_000
EPOCH_2100_END_MS = 4_102_444_800_000


def _require_exact_int(value: Any, name: str) -> int:
    if type(value) is not int:
        raise TypeError(f"{name} must be an exact int, got {type(value).__name__}")
    return value


def has_invisible_or_control_chars(text: str) -> bool:
    for ch in text:
        code = ord(ch)
        if code <= 31 or (127 <= code <= 159) or code in FORBIDDEN_INVISIBLE_ORDS:
            return True
    return False


def is_gregorian_leap(year: int) -> bool:
    y = _require_exact_int(year, "year")
    return (y % 4 == 0) and ((y % 100 != 0) or (y % 400 == 0))


def days_in_gregorian_month(year: int, month: int) -> int:
    y = _require_exact_int(year, "year")
    m = _require_exact_int(month, "month")
    if m in (1, 3, 5, 7, 8, 10, 12):
        return 31
    if m in (4, 6, 9, 11):
        return 30
    if m == 2:
        return 29 if is_gregorian_leap(y) else 28
    return 0


def is_valid_gregorian_date(year: Any, month: Any, day: Any) -> bool:
    if type(year) is not int or type(month) is not int or type(day) is not int:
        return False
    if year < 1 or month < 1 or month > 12:
        return False
    return 1 <= day <= days_in_gregorian_month(year, month)


def days_from_civil(year: int, month: int, day: int) -> int:
    """Howard Hinnant proleptic Gregorian civil date -> days since 1970-01-01."""
    if not is_valid_gregorian_date(year, month, day):
        raise ValueError(f"Invalid Gregorian date: {year}-{month}-{day}")
    y_adj = year - 1 if month <= 2 else year
    era = y_adj // 400
    yoe = y_adj - era * 400
    mp = month - 3 if month > 2 else month + 9
    doy = (153 * mp + 2) // 5 + day - 1
    doe = yoe * 365 + yoe // 4 - yoe // 100 + doy
    return era * 146097 + doe - 719468


def civil_from_days(epoch_days: int) -> tuple[int, int, int]:
    """Howard Hinnant epoch days since 1970-01-01 -> ``(year, month, day)``."""
    z = _require_exact_int(epoch_days, "epoch_days")
    z_shift = z + 719468
    era = z_shift // 146097
    doe = z_shift - era * 146097
    yoe = (doe - doe // 1460 + doe // 36524 - doe // 146096) // 365
    y_adj = yoe + era * 400
    doy = doe - (365 * yoe + yoe // 4 - yoe // 100)
    mp = (5 * doy + 2) // 153
    day = doy - (153 * mp + 2) // 5 + 1
    month = mp + 3 if mp < 10 else mp - 9
    year = y_adj + 1 if month <= 2 else y_adj
    return (year, month, day)


@dataclass(frozen=True)
class ParsedUtcTimestamp:
    raw: str
    utc_day: str
    utc_month: str
    year: int
    month: int
    day: int
    epoch_days: int
    epoch_ms: int


def parse_strict_iso8601_utc(
    timestamp: Any,
    min_year: int = 2026,
    max_year: int = 2099,
) -> ParsedUtcTimestamp:
    _require_exact_int(min_year, "min_year")
    _require_exact_int(max_year, "max_year")
    if type(timestamp) is not str or has_invisible_or_control_chars(timestamp):
        raise ValueError("Timestamp must be a clean ASCII string without control or invisible chars")
    m = ISO8601_UTC_RE.match(timestamp)
    if not m:
        raise ValueError("Timestamp must match YYYY-MM-DDTHH:MM:SS[.mmm]Z")
    year = int(m.group(1))
    month = int(m.group(2))
    day = int(m.group(3))
    hour = int(m.group(4))
    minute = int(m.group(5))
    second = int(m.group(6))
    millis = int(m.group(7)) if m.group(7) is not None else 0
    if year < min_year or year > max_year:
        raise ValueError(f"Timestamp year {year} outside [{min_year}..{max_year}]")
    if not is_valid_gregorian_date(year, month, day):
        raise ValueError(f"Impossible Gregorian date: {timestamp[:10]}")
    if hour > 23 or minute > 59 or second > 59:
        raise ValueError("Invalid UTC time-of-day component")
    epoch_days = days_from_civil(year, month, day)
    if civil_from_days(epoch_days) != (year, month, day):
        raise ValueError("Gregorian calendar bijection invariant violated")
    epoch_ms = ((epoch_days * 86400 + hour * 3600 + minute * 60 + second) * 1000) + millis
    return ParsedUtcTimestamp(
        raw=timestamp,
        utc_day=f"{year:04d}-{month:02d}-{day:02d}",
        utc_month=f"{year:04d}-{month:02d}",
        year=year,
        month=month,
        day=day,
        epoch_days=epoch_days,
        epoch_ms=epoch_ms,
    )


def is_within_symmetric_day_window(day_a: int, day_b: int, window_days: int) -> bool:
    a = _require_exact_int(day_a, "day_a")
    b = _require_exact_int(day_b, "day_b")
    w = _require_exact_int(window_days, "window_days")
    if w <= 0:
        raise ValueError("window_days must be positive")
    return (a - b < w) and (b - a < w)


def lock80_daily_cap_allows(used_writes_today: int, writes_for_event: int, free_tier_daily_cap: int) -> bool:
    u = _require_exact_int(used_writes_today, "used_writes_today")
    w = _require_exact_int(writes_for_event, "writes_for_event")
    cap = _require_exact_int(free_tier_daily_cap, "free_tier_daily_cap")
    if u < 0 or w < 0 or cap <= 0:
        raise ValueError("Invalid Lock-80 write parameters")
    return (u + w) * 5 <= cap * 4


class QuotaWindowLedger:
    """In-memory deterministic quota-window & symmetric cooldown ledger with RFC 8785 JCS receipts."""

    def __init__(
        self,
        free_tier_daily_writes: int = 100_000,
        writes_per_event: int = 3,
        cooldown_days: int = 90,
    ) -> None:
        self.free_tier_daily_writes = _require_exact_int(free_tier_daily_writes, "free_tier_daily_writes")
        self.writes_per_event = _require_exact_int(writes_per_event, "writes_per_event")
        self.cooldown_days = _require_exact_int(cooldown_days, "cooldown_days")
        if self.free_tier_daily_writes <= 0 or self.writes_per_event <= 0 or self.cooldown_days <= 0:
            raise ValueError("QuotaWindowLedger limits must be positive integers")
        self._records_by_idem: dict[str, dict[str, Any]] = {}
        self._daily_writes: dict[str, int] = {}
        self._cooldown_days_by_subject: dict[str, list[int]] = {}

    def record_event(
        self,
        *,
        subject_id: str,
        cycle_id: str,
        action: str,
        created_at_utc: str,
        enforce_cooldown: bool = False,
        metadata: dict[str, Any] | None = None,
    ) -> dict[str, Any]:
        for name, token in (("subject_id", subject_id), ("cycle_id", cycle_id), ("action", action)):
            if type(token) is not str or has_invisible_or_control_chars(token) or not SAFE_ASCII_TOKEN_RE.match(token):
                raise ValueError(f"Invalid {name}")
        if type(enforce_cooldown) is not bool:
            raise TypeError("enforce_cooldown must be bool")
        meta = dict(metadata) if metadata is not None else {}
        ts = parse_strict_iso8601_utc(created_at_utc)
        idem_key = hashlib.sha256(f"{subject_id}|{cycle_id}".encode("utf-8")).hexdigest()[:24]

        existing = self._records_by_idem.get(idem_key)
        if existing is not None:
            if existing["action"] == action and existing["metadata"] == meta:
                return {
                    "ok": True,
                    "status": 200,
                    "idempotent_replay": True,
                    "billed_writes": 0,
                    "idempotency_key": idem_key,
                    "jcs_sha256": existing["jcs_sha256"],
                }
            return {
                "ok": False,
                "status": 409,
                "error": "IDEMPOTENCY_FIELD_CONFLICT",
                "billed_writes": 0,
                "idempotency_key": idem_key,
            }

        if enforce_cooldown:
            prior_days = self._cooldown_days_by_subject.get(subject_id, [])
            if any(is_within_symmetric_day_window(ts.epoch_days, d, self.cooldown_days) for d in prior_days):
                return {
                    "ok": False,
                    "status": 409,
                    "error": "SYMMETRIC_COOLDOWN_ACTIVE",
                    "billed_writes": 0,
                    "idempotency_key": idem_key,
                }

        used_today = self._daily_writes.get(ts.utc_day, 0)
        if not lock80_daily_cap_allows(used_today, self.writes_per_event, self.free_tier_daily_writes):
            return {
                "ok": False,
                "status": 429,
                "error": "LOCK80_DAILY_WRITE_CAP_EXCEEDED",
                "billed_writes": 0,
                "idempotency_key": idem_key,
            }

        canonical_payload = {
            "action": action,
            "created_at_utc": ts.raw,
            "cycle_id": cycle_id,
            "metadata": meta,
            "subject_id": subject_id,
            "utc_day": ts.utc_day,
        }
        jcs_hex = hashlib.sha256(jcs_canonical_bytes(canonical_payload)).hexdigest()
        sealed = {
            "action": action,
            "metadata": meta,
            "utc_day": ts.utc_day,
            "epoch_days": ts.epoch_days,
            "jcs_sha256": jcs_hex,
        }
        self._records_by_idem[idem_key] = sealed
        self._daily_writes[ts.utc_day] = used_today + self.writes_per_event
        if enforce_cooldown:
            self._cooldown_days_by_subject.setdefault(subject_id, []).append(ts.epoch_days)
        return {
            "ok": True,
            "status": 201,
            "idempotent_replay": False,
            "billed_writes": self.writes_per_event,
            "idempotency_key": idem_key,
            "utc_day": ts.utc_day,
            "epoch_days": ts.epoch_days,
            "jcs_sha256": jcs_hex,
        }
