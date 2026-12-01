"""IETF RateLimit v5 (draft-ietf-httpapi-ratelimit-headers-12) and RFC 9110 ETag Guard.

Zero-dependency Python 3.12 protocol guard implementing:
- RFC 9651 Structured Field List parser for RateLimit (a, w, c, pk) and
  RateLimit-Policy (case-insensitive duplicate policy detection).
- RateLimit-Partition lexicographical dimension sorting, 0x1F Unit Separator
  framing, raw 0x1F injection rejection, and Base64 Byte Sequence (:...:) pk.
- HTTP 3xx redirect (excluding 304 Not Modified) RateLimit ignore rule.
- Strict Retry-After precedence over window w, plus upper window clamp.
- Malformed or negative-quota fail-open header sanitization.
- RFC 9457 application/problem+json (#quota-exceeded, #temporary-reduced-capacity,
  #abnormal-usage-detected) classification and monotone exponential backoff.
- RFC 9110 weak/strong ETag 304 Not Modified validation, Age > 0 stale header
  protection, and Whittle Lock-80 (5 * used <= 4 * limit) zero-overage guard.
"""

from __future__ import annotations

import base64
from dataclasses import dataclass
# agy 2026-12-01: Python 3.10 compatibility fallback for StrEnum (added in 3.11)
try:
    from enum import StrEnum
except ImportError:
    from enum import Enum

    class StrEnum(str, Enum):
        def __str__(self) -> str:
            return str(self.value)
import json
import re
from typing import Final, Mapping, Sequence

UNIT_SEPARATOR: Final[bytes] = b"\x1f"
DEFAULT_MAX_WINDOW_CAP_SEC: Final[int] = 600
DEFAULT_MAX_RPS_CAP: Final[float] = 50.0


class ProblemTypeUri(StrEnum):
    """Standardized RFC 9457 problem+json URIs in IETF RateLimit draft-12."""

    QUOTA_EXCEEDED = "https://iana.org/assignments/http-problem-types#quota-exceeded"
    TEMPORARY_REDUCED_CAPACITY = (
        "https://iana.org/assignments/http-problem-types#temporary-reduced-capacity"
    )
    ABNORMAL_USAGE_DETECTED = (
        "https://iana.org/assignments/http-problem-types#abnormal-usage-detected"
    )
    UNKNOWN = "about:blank"


@dataclass(frozen=True, slots=True)
class RateLimitItem:
    """Parsed RFC 9651 RateLimit policy entry from draft-12."""

    policy: str
    available: int
    window_sec: int | None = None
    cost: int = 1
    partition_key: bytes | None = None


@dataclass(frozen=True, slots=True)
class GuardDecision:
    """Deterministic HTTP response rate-limit and conditional-cache decision."""

    action: str
    wait_seconds: int
    header_accepted: bool
    ratelimit_ignored: bool
    etag_matched: bool
    preserved_body: bytes
    paced_rps: float | None = None
    precedence_source: str = "none"
    problem_type: ProblemTypeUri = ProblemTypeUri.UNKNOWN


_POLICY_HEAD_RE: Final[re.Pattern[str]] = re.compile(
    r'\A(?:"([A-Za-z0-9_.-]+)"|([A-Za-z0-9_.-]+))\Z'
)
_INT_RE: Final[re.Pattern[str]] = re.compile(r"\A-?[0-9]+\Z")
_B64_SEQ_RE: Final[re.Pattern[str]] = re.compile(r"\A:([A-Za-z0-9+/=]*):\Z")


def build_partition_key(
    declared_dimensions: Sequence[str],
    dimension_values: Mapping[str, str],
) -> str:
    """Construct RFC 9651 Byte Sequence (:base64:) pk via sorted 0x1F join."""
    sorted_dims = sorted(set(declared_dimensions))
    if not sorted_dims:
        raise ValueError("declared_dimensions must be non-empty")
    parts: list[bytes] = []
    for dim in sorted_dims:
        if dim not in dimension_values:
            raise KeyError(f"Missing partition dimension value: {dim}")
        raw = dimension_values[dim].encode("utf-8")
        if UNIT_SEPARATOR in raw:
            raise ValueError("REJECT_UNESCAPED_0X1F_IN_DIMENSION")
        parts.append(raw)
    joined = UNIT_SEPARATOR.join(parts)
    encoded = base64.b64encode(joined).decode("ascii")
    return f":{encoded}:"


def validate_ratelimit_policy_list(raw_policy_header: str) -> tuple[bool, str]:
    """Reject case-insensitive duplicate policy names per draft-12 Sec. 2.1."""
    seen: set[str] = set()
    for entry in raw_policy_header.split(","):
        head = entry.strip().split(";", 1)[0].strip()
        match = _POLICY_HEAD_RE.match(head)
        if not match:
            return False, "REJECT_MALFORMED_POLICY_IDENTIFIER"
        norm = (match.group(1) or match.group(2)).lower()
        if norm in seen:
            return False, "REJECT_DUPLICATE_CASE_INSENSITIVE_POLICY"
        seen.add(norm)
    return True, "ACCEPT_POLICY_LIST"


def parse_ratelimit_header(raw_header: str) -> tuple[RateLimitItem, ...] | None:
    """Parse RFC 9651 RateLimit List; return None on syntax or domain violation."""
    if not raw_header or not raw_header.strip():
        return None
    items: list[RateLimitItem] = []
    seen_policies: set[str] = set()

    for raw_member in raw_header.split(","):
        segments = [seg.strip() for seg in raw_member.strip().split(";") if seg.strip()]
        if len(segments) < 2:
            return None
        head_match = _POLICY_HEAD_RE.match(segments[0])
        if not head_match:
            return None
        policy_name = (head_match.group(1) or head_match.group(2)).lower()
        if policy_name in seen_policies:
            return None
        seen_policies.add(policy_name)

        avail: int | None = None
        win: int | None = None
        cost: int = 1
        pk_bytes: bytes | None = None

        for param in segments[1:]:
            if "=" not in param:
                return None
            k, v = [p.strip() for p in param.split("=", 1)]
            if k in ("r", "t"):
                # Legacy draft-08..11 parameters rejected in strict draft-12 mode
                return None
            if k == "a":
                if not _INT_RE.match(v):
                    return None
                avail = int(v)
                if avail < 0:
                    return None
            elif k == "w":
                if not _INT_RE.match(v):
                    return None
                win = int(v)
                if win < 0:
                    return None
            elif k == "c":
                if not _INT_RE.match(v):
                    return None
                cost = int(v)
                if cost < 0:
                    return None
            elif k == "pk":
                b64_m = _B64_SEQ_RE.match(v)
                if not b64_m:
                    return None
                try:
                    pk_bytes = base64.b64decode(b64_m.group(1), validate=True)
                except Exception:
                    return None

        if avail is None:
            return None
        items.append(
            RateLimitItem(
                policy=policy_name,
                available=avail,
                window_sec=win,
                cost=cost,
                partition_key=pk_bytes,
            )
        )

    return tuple(items) if items else None


def weak_etag_matches(tag_a: str, tag_b: str) -> bool:
    """RFC 9110 Section 8.8.3.2 weak comparison function."""
    a = tag_a.strip()
    b = tag_b.strip()
    if not a or not b:
        return False
    if a.startswith("W/"):
        a = a[2:].strip()
    if b.startswith("W/"):
        b = b[2:].strip()
    return len(a) >= 2 and a.startswith('"') and a.endswith('"') and a == b


def whittle_lock80_allow(used_units: int, limit_units: int) -> bool:
    """Exact integer Lock-80 safety guard: 5 * used <= 4 * limit."""
    if type(used_units) is not int or type(limit_units) is not int:
        raise TypeError("used_units and limit_units must be exact ints")
    if used_units < 0 or limit_units <= 0:
        return False
    return 5 * used_units <= 4 * limit_units


def parse_rfc9457_problem_type(raw_body: bytes) -> ProblemTypeUri:
    """Extract standardized rate-limit problem URI from RFC 9457 JSON body."""
    if not raw_body:
        return ProblemTypeUri.UNKNOWN
    try:
        doc = json.loads(raw_body.decode("utf-8"))
    except Exception:
        return ProblemTypeUri.UNKNOWN
    if not isinstance(doc, dict):
        return ProblemTypeUri.UNKNOWN
    raw_type = str(doc.get("type", "")).strip()
    if raw_type.endswith("#quota-exceeded"):
        return ProblemTypeUri.QUOTA_EXCEEDED
    if raw_type.endswith("#temporary-reduced-capacity"):
        return ProblemTypeUri.TEMPORARY_REDUCED_CAPACITY
    if raw_type.endswith("#abnormal-usage-detected"):
        return ProblemTypeUri.ABNORMAL_USAGE_DETECTED
    return ProblemTypeUri.UNKNOWN


def compute_rfc9457_backoff_sec(
    problem_type: ProblemTypeUri,
    base_sec: int,
    attempt: int,
    max_cap_sec: int = DEFAULT_MAX_WINDOW_CAP_SEC,
) -> int:
    """Severity-weighted monotone exponential backoff capped at max_cap_sec."""
    if base_sec <= 0 or max_cap_sec <= 0:
        return 0
    step = max(0, attempt)
    if problem_type == ProblemTypeUri.ABNORMAL_USAGE_DETECTED:
        mult = 4
    elif problem_type == ProblemTypeUri.QUOTA_EXCEEDED:
        mult = 2
    else:
        mult = 1
    raw = mult * base_sec * (1 << min(step, 16))
    return min(raw, max_cap_sec)


def evaluate_http_response(
    status_code: int,
    headers: Mapping[str, str],
    body: bytes = b"",
    cached_etag: str | None = None,
    cached_body: bytes = b"",
    attempt: int = 0,
    max_window_cap_sec: int = DEFAULT_MAX_WINDOW_CAP_SEC,
    max_rps_cap: float = DEFAULT_MAX_RPS_CAP,
) -> GuardDecision:
    """Evaluate HTTP response under IETF RateLimit draft-12 & RFC 9110 ETag rules."""
    norm_headers = {k.lower(): v for k, v in headers.items()}

    # 1. Redirect 3xx (except 304 Not Modified): ignore RateLimit completely
    if 300 <= status_code < 400 and status_code != 304:
        return GuardDecision(
            action="FOLLOW_REDIRECT_IMMEDIATELY",
            wait_seconds=0,
            header_accepted=True,
            ratelimit_ignored=True,
            etag_matched=False,
            preserved_body=body,
        )

    # 2. HTTP 304 Not Modified: weak ETag validation & stale Age > 0 guard
    if status_code == 304:
        matched = (
            weak_etag_matches(norm_headers.get("etag", ""), cached_etag)
            if cached_etag is not None
            else False
        )
        raw_age = norm_headers.get("age", "0").strip()
        age_sec = int(raw_age) if _INT_RE.match(raw_age) and int(raw_age) > 0 else 0
        out_body = cached_body if matched else body
        if age_sec > 0:
            return GuardDecision(
                action="REUSE_CACHED_304_IGNORE_STALE_RATELIMIT",
                wait_seconds=0,
                header_accepted=True,
                ratelimit_ignored=True,
                etag_matched=matched,
                preserved_body=out_body,
            )
        return GuardDecision(
            action="REUSE_CACHED_304",
            wait_seconds=0,
            header_accepted=True,
            ratelimit_ignored=False,
            etag_matched=matched,
            preserved_body=out_body,
        )

    prob_type = parse_rfc9457_problem_type(body) if status_code in (429, 503) else ProblemTypeUri.UNKNOWN

    # 3. Retry-After always overrides RateLimit window w
    if "retry-after" in norm_headers:
        ra_str = norm_headers["retry-after"].strip()
        if _INT_RE.match(ra_str) and int(ra_str) >= 0:
            wait_sec = min(int(ra_str), max_window_cap_sec)
            return GuardDecision(
                action="BACKOFF_RETRY_AFTER",
                wait_seconds=wait_sec,
                header_accepted=True,
                ratelimit_ignored=False,
                etag_matched=False,
                preserved_body=body,
                precedence_source="Retry-After",
                problem_type=prob_type,
            )

    # 4. Parse RateLimit header (fail-open if malformed or negative quota)
    raw_rl = norm_headers.get("ratelimit")
    if raw_rl is not None:
        parsed_items = parse_ratelimit_header(raw_rl)
        if parsed_items is None:
            fallback_wait = (
                compute_rfc9457_backoff_sec(prob_type, 2, attempt, max_window_cap_sec)
                if status_code in (429, 503)
                else 0
            )
            return GuardDecision(
                action="FAIL_OPEN_IGNORE_MALFORMED_RATELIMIT",
                wait_seconds=fallback_wait,
                header_accepted=False,
                ratelimit_ignored=True,
                etag_matched=False,
                preserved_body=body,
                problem_type=prob_type,
            )

        exhausted_waits = [
            min(it.window_sec, max_window_cap_sec)
            for it in parsed_items
            if it.available == 0 and it.window_sec is not None
        ]
        if exhausted_waits or status_code in (429, 503):
            base_w = max(exhausted_waits) if exhausted_waits else 2
            if prob_type != ProblemTypeUri.UNKNOWN:
                wait_sec = max(
                    base_w,
                    compute_rfc9457_backoff_sec(prob_type, base_w, attempt, max_window_cap_sec),
                )
            else:
                wait_sec = min(base_w, max_window_cap_sec)
            return GuardDecision(
                action="BACKOFF_RATELIMIT_WINDOW",
                wait_seconds=min(wait_sec, max_window_cap_sec),
                header_accepted=True,
                ratelimit_ignored=False,
                etag_matched=False,
                preserved_body=body,
                precedence_source="RateLimit.w",
                problem_type=prob_type,
            )

        rates = [
            it.available / it.window_sec
            for it in parsed_items
            if it.available > 0 and it.window_sec is not None and it.window_sec > 0
        ]
        paced = min(min(rates), max_rps_cap) if rates else max_rps_cap
        return GuardDecision(
            action="PROCEED_PACED",
            wait_seconds=0,
            header_accepted=True,
            ratelimit_ignored=False,
            etag_matched=False,
            preserved_body=body,
            paced_rps=paced,
            precedence_source="RateLimit.a/w",
        )

    return GuardDecision(
        action="PROCEED_DEFAULT",
        wait_seconds=0,
        header_accepted=True,
        ratelimit_ignored=False,
        etag_matched=False,
        preserved_body=body,
        problem_type=prob_type,
    )
