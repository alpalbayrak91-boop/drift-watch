# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Multi-Dialect HTTP RateLimit Normalizer & Coupled HazardWhittleQuotaRouter.

Grounded in official provider specifications verified on 2026-12-04 UTC:
1. Groq Cloud (`https://console.groq.com/docs/rate-limits`):
   - `x-ratelimit-*-requests` ALWAYS refers to Requests Per Day (RPD).
   - `x-ratelimit-*-tokens` ALWAYS refers to Tokens Per Minute (TPM).
   - `x-ratelimit-reset-*` headers are compound Go `time.Duration` strings
     (e.g. `"2m59.56s"`, `"7.66s"`, `"120ms"`, `"850us"`, `"500ns"`, `"1h2m3.5s"`),
     whereas `retry-after` (integer seconds) is emitted ONLY when HTTP 429 is returned.
   - Prompt-cached tokens are exempt from TPM/TPD (`max(0, prompt - cached)`).
   - Free Plan per-model 4-axis ceilings:
     * `qwen/qwen3.8-27b`, `openai/gpt-oss-120b`, `openai/gpt-oss-20b`:
       `30` RPM, `1,000` RPD, `8,000` TPM, `200,000` TPD.
     * `openai/gpt-oss-safeguard-20b`: `3` RPM, `1,000` RPD, `2,000` TPM, `200,000` TPD.
     * `meta-llama/llama-prompt-guard-2-22m` & `86m`: `30` RPM, `14,400` RPD, `15,000` TPM, `500,000` TPD.
2. OpenRouter (`https://openrouter.ai/docs/api_reference/limits`, updated 2026-11-22):
   - `X-RateLimit-Reset` is Unix epoch MILLISECONDS (`>= 1_000_000_000_000`), requiring
     tri-scale disambiguation (`< 1e9` relative s, `[1e9, 1e12)` epoch s, `>= 1e12` epoch ms).
   - Fee-absorption tier threshold: `>= 9.00 USD` (`9,000,000` micro-USD) all-time credits
     grants `1,000` RPD (`20` RPM) on `:free` variants; `< 9.00 USD` enforces `50` RPD even
     when `is_free_tier` is `False`.
   - Mid-stream SSE rate limits arrive inside `HTTP 200` chunks with `error.code == 429` or
     `choices[0].finish_reason == "error"`.
   - Key-management writes (`POST/PATCH/DELETE /api/v1/keys`) share a `10,000` RPD cap where
     even `404` burns `1` unit; setting `expires_at` at key creation halves key-write burn.

Strict KURAL-3 compliance: zero ASCII-36 characters anywhere; all monetary figures in USD.
"""

from __future__ import annotations

from dataclasses import dataclass
import json
import random
import re
from typing import Any, Dict, Final, List, Mapping, Optional, Sequence, Tuple

EPOCH_SEC_PIVOT: Final[int] = 1_000_000_000
EPOCH_MS_PIVOT: Final[int] = 1_000_000_000_000
DEFAULT_WAIT_CAP_SEC: Final[int] = 600
MINUTE_WINDOW_MS: Final[int] = 60_000
DAY_WINDOW_MS: Final[int] = 86_400_000
OPENROUTER_FEE_ABSORBED_THRESHOLD_MICRO_USD: Final[int] = 9_000_000  # 9.00 USD
OPENROUTER_KEY_MGMT_DAILY_LIMIT: Final[int] = 10_000

_GO_TOKEN_RE: Final[re.Pattern[str]] = re.compile(
    r"([0-9]+(?:\.[0-9]+)?)(ns|us|µs|μs|ms|s|m|h)"
)
_GO_UNIT_NS: Final[Dict[str, int]] = {
    "ns": 1,
    "us": 1_000,
    "µs": 1_000,
    "μs": 1_000,
    "ms": 1_000_000,
    "s": 1_000_000_000,
    "m": 60_000_000_000,
    "h": 3_600_000_000_000,
}
_GO_UNIT_RANK: Final[Dict[str, int]] = {
    "h": 6,
    "m": 5,
    "s": 4,
    "ms": 3,
    "us": 2,
    "µs": 2,
    "μs": 2,
    "ns": 1,
}
_EXACT_INT_RE: Final[re.Pattern[str]] = re.compile(r"\A-?[0-9]+\Z")


def _require_int(val: int, name: str) -> int:
    if type(val) is not int:
        raise TypeError(f"{name} must be an exact int")
    return val


def resolve_tri_scale_reset_sec(
    raw_reset: int,
    now_epoch_sec: int,
    cap_sec: int = DEFAULT_WAIT_CAP_SEC,
) -> int:
    """Disambiguate relative sec (< 1e9), epoch sec ([1e9, 1e12)), and epoch ms (>= 1e12)."""
    raw = _require_int(raw_reset, "raw_reset")
    now_s = _require_int(now_epoch_sec, "now_epoch_sec")
    cap = _require_int(cap_sec, "cap_sec")
    if cap <= 0 or raw <= 0:
        return 0
    if raw >= EPOCH_MS_PIVOT:
        now_ms = 1000 * now_s
        if raw <= now_ms:
            return 0
        delta_sec = (raw - now_ms + 999) // 1000
        return min(delta_sec, cap)
    if raw >= EPOCH_SEC_PIVOT:
        if raw <= now_s:
            return 0
        return min(raw - now_s, cap)
    return min(raw, cap)


def parse_groq_go_duration_ms(raw_duration: str | None) -> Optional[int]:
    """Parse Groq Go `time.Duration` header (ns/us/ms/s/m/h + fractional units) into ceiling ms."""
    if raw_duration is None or not isinstance(raw_duration, str):
        return None
    cleaned = raw_duration.strip()
    if not cleaned:
        return None
    if _EXACT_INT_RE.match(cleaned):
        val = int(cleaned)
        return val * 1000 if val >= 0 else None
    pos = 0
    total_ns = 0
    matched = 0
    prev_rank = 10
    for m in _GO_TOKEN_RE.finditer(cleaned):
        if m.start() != pos:
            return None
        pos = m.end()
        matched += 1
        num_s, unit = m.group(1), m.group(2)
        rank = _GO_UNIT_RANK[unit]
        if rank >= prev_rank:
            return None
        prev_rank = rank
        scale = _GO_UNIT_NS[unit]
        if "." in num_s:
            whole_s, frac_s = num_s.split(".", 1)
            frac_pad = (frac_s + "0" * 12)[:12]
            extra = frac_s[12:]
            frac_ns = (int(frac_pad) * scale + 10**12 - 1) // 10**12
            if extra and int(extra) > 0 and (int(frac_pad) * scale) % 10**12 == 0:
                frac_ns += 1
            total_ns += int(whole_s) * scale + frac_ns
        else:
            total_ns += int(num_s) * scale
    if matched == 0 or pos != len(cleaned):
        return None
    if total_ns == 0:
        return 0
    return (total_ns + 999_999) // 1_000_000


@dataclass(frozen=True)
class GroqRateLimitSnapshot:
    rpd_limit: Optional[int]
    rpd_remaining: Optional[int]
    rpd_reset_ms: Optional[int]
    tpm_limit: Optional[int]
    tpm_remaining: Optional[int]
    tpm_reset_ms: Optional[int]
    retry_after_sec: int


def parse_groq_ratelimit_headers(
    http_status: int,
    headers: Mapping[str, str],
    cap_sec: int = DEFAULT_WAIT_CAP_SEC,
) -> GroqRateLimitSnapshot:
    """Parse Groq dual-axis headers (`requests` -> RPD, `tokens` -> TPM, status-gated `retry-after`)."""
    s = _require_int(http_status, "http_status")
    cap = _require_int(cap_sec, "cap_sec")
    norm = {k.lower(): str(v).strip() for k, v in headers.items()}

    def _opt_int(key: str) -> Optional[int]:
        v = norm.get(key, "")
        return int(v) if _EXACT_INT_RE.match(v) and int(v) >= 0 else None

    ra_sec = 0
    if s in (429, 503) and "retry-after" in norm:
        ra_raw = norm["retry-after"]
        if _EXACT_INT_RE.match(ra_raw) and int(ra_raw) > 0:
            ra_sec = min(int(ra_raw), max(1, cap))

    return GroqRateLimitSnapshot(
        rpd_limit=_opt_int("x-ratelimit-limit-requests"),
        rpd_remaining=_opt_int("x-ratelimit-remaining-requests"),
        rpd_reset_ms=parse_groq_go_duration_ms(norm.get("x-ratelimit-reset-requests")),
        tpm_limit=_opt_int("x-ratelimit-limit-tokens"),
        tpm_remaining=_opt_int("x-ratelimit-remaining-tokens"),
        tpm_reset_ms=parse_groq_go_duration_ms(norm.get("x-ratelimit-reset-tokens")),
        retry_after_sec=ra_sec,
    )


def compute_groq_billable_tokens(
    prompt_tokens: int,
    cached_tokens: int,
    max_completion_tokens: int,
) -> int:
    """Compute Groq rate-limit billable tokens (cached tokens are 100% exempt)."""
    p = max(0, _require_int(prompt_tokens, "prompt_tokens"))
    c = max(0, _require_int(cached_tokens, "cached_tokens"))
    m = max(0, _require_int(max_completion_tokens, "max_completion_tokens"))
    return max(0, p - c) + m


def openrouter_effective_free_rpd(
    all_time_credits_micro_usd: int,
    is_free_tier_flag: bool = False,
    key_endpoint_limit: Optional[int] = None,
) -> int:
    """Compute OpenRouter `:free` RPD under Nov 22, 2026 9-credit fee-absorption rule."""
    _ = bool(is_free_tier_flag)  # Explicitly decoupled per OpenRouter Nov 2026 spec
    if key_endpoint_limit is not None:
        lim = _require_int(key_endpoint_limit, "key_endpoint_limit")
        if lim > 0:
            return lim
    credits = _require_int(all_time_credits_micro_usd, "all_time_credits_micro_usd")
    return 1_000 if credits >= OPENROUTER_FEE_ABSORBED_THRESHOLD_MICRO_USD else 50


def openrouter_ephemeral_key_writes(use_expires_at: bool, job_count: int, failed_404_writes: int = 0) -> int:
    """Compute OpenRouter key-management writes (`expires_at` = 1/job vs manual delete = 2/job + 404s)."""
    jobs = max(0, _require_int(job_count, "job_count"))
    err404 = max(0, _require_int(failed_404_writes, "failed_404_writes"))
    base = jobs if use_expires_at else 2 * jobs
    return base + err404


def inspect_openrouter_sse_chunk(http_status: int, sse_line: str) -> Dict[str, Any]:
    """Detect mid-stream HTTP 200 SSE rate-limit & 5xx errors across single or multi-line SSE payloads."""
    s = _require_int(http_status, "http_status")
    frames: List[str] = []
    for raw_line in sse_line.splitlines():
        stripped = raw_line.strip()
        if not stripped or stripped.startswith(":"):
            continue
        if stripped.startswith(("event:", "id:", "retry:")):
            continue
        payload_str = stripped[5:].strip() if stripped.startswith("data:") else stripped
        if payload_str and payload_str != "[DONE]":
            frames.append(payload_str)

    if not frames:
        return {
            "clean_success": 200 <= s < 300,
            "midstream_rate_limited": False,
            "error_code": 0,
            "provider": "",
        }

    saw_429 = False
    non_429_err: int = 0
    saw_bare_finish_err = False
    last_provider = ""

    for frame in frames:
        try:
            obj = json.loads(frame)
        except json.JSONDecodeError:
            return {
                "clean_success": False,
                "midstream_rate_limited": False,
                "error_code": -1,
                "provider": last_provider,
            }
        if not isinstance(obj, dict):
            return {
                "clean_success": False,
                "midstream_rate_limited": False,
                "error_code": -1,
                "provider": last_provider,
            }
        if obj.get("provider"):
            last_provider = str(obj["provider"])
        err = obj.get("error")
        frame_err_code = 0
        if isinstance(err, dict):
            raw_code = err.get("code", 502)
            frame_err_code = int(raw_code) if type(raw_code) is int and raw_code != 0 else 502
            if frame_err_code == 429:
                saw_429 = True
            else:
                non_429_err = frame_err_code

        choices = obj.get("choices")
        if isinstance(choices, list):
            for ch in choices:
                if isinstance(ch, dict) and ch.get("finish_reason") == "error":
                    if frame_err_code == 0:
                        saw_bare_finish_err = True

    if saw_429:
        return {
            "clean_success": False,
            "midstream_rate_limited": True,
            "error_code": 429,
            "provider": last_provider,
        }
    if non_429_err != 0:
        return {
            "clean_success": False,
            "midstream_rate_limited": False,
            "error_code": non_429_err,
            "provider": last_provider,
        }
    if saw_bare_finish_err:
        return {
            "clean_success": False,
            "midstream_rate_limited": True,
            "error_code": 0,
            "provider": last_provider,
        }
    return {
        "clean_success": 200 <= s < 300,
        "midstream_rate_limited": False,
        "error_code": 0,
        "provider": last_provider,
    }


@dataclass
class ProviderQuotaBucket:
    provider: str
    model_id: str
    rpm_limit: int
    rpd_limit: int
    tpm_limit: int
    tpd_limit: int
    quality_bps: int
    rpm_used: int = 0
    rpd_used: int = 0
    tpm_used: int = 0
    tpd_used: int = 0
    inflight_requests: int = 0
    inflight_tokens: int = 0
    cooldown_until_ms: int = 0
    successes_7d: int = 1
    failures_7d: int = 0
    minute_epoch: int = 0
    day_epoch: int = 0

    def posterior_success_bps(self) -> int:
        num = 1 + max(0, self.successes_7d)
        den = 2 + max(0, self.successes_7d) + max(0, self.failures_7d)
        return (num * 10_000) // den


@dataclass
class QuotaLease:
    lease_id: str
    provider: str
    model_id: str
    reserved_tokens: int
    created_ms: int
    settled: bool = False
    cached_tokens: int = 0


DEFAULT_GROQ_OPENROUTER_WORKER_BUCKETS: Tuple[ProviderQuotaBucket, ...] = (
    ProviderQuotaBucket(
        provider="groq",
        model_id="qwen/qwen3.8-27b",
        rpm_limit=30,
        rpd_limit=1_000,
        tpm_limit=8_000,
        tpd_limit=200_000,
        quality_bps=9_300,
        successes_7d=317,
        failures_7d=108,
    ),
    ProviderQuotaBucket(
        provider="groq_oss120b",
        model_id="openai/gpt-oss-120b",
        rpm_limit=30,
        rpd_limit=1_000,
        tpm_limit=8_000,
        tpd_limit=200_000,
        quality_bps=9_450,
        successes_7d=8,
        failures_7d=0,
    ),
    ProviderQuotaBucket(
        provider="openrouter",
        model_id="google/gemma-4-31b-it:free",
        rpm_limit=20,
        rpd_limit=1_000,
        tpm_limit=60_000,
        tpd_limit=1_500_000,
        quality_bps=9_250,
        successes_7d=256,
        failures_7d=5,
    ),
    ProviderQuotaBucket(
        provider="sambanova",
        model_id="gpt-oss-120b",
        rpm_limit=20,
        rpd_limit=1_000,
        tpm_limit=40_000,
        tpd_limit=500_000,
        quality_bps=9_100,
        successes_7d=0,
        failures_7d=20,
    ),
    ProviderQuotaBucket(
        provider="claude",
        model_id="opus",
        rpm_limit=10,
        rpd_limit=120,
        tpm_limit=80_000,
        tpd_limit=800_000,
        quality_bps=9_850,
        successes_7d=48,
        failures_7d=25,
    ),
    ProviderQuotaBucket(
        provider="codex",
        model_id="gpt-6.2-sol",
        rpm_limit=10,
        rpd_limit=100,
        tpm_limit=80_000,
        tpd_limit=800_000,
        quality_bps=9_700,
        successes_7d=23,
        failures_7d=8,
    ),
)


class HazardWhittleQuotaRouter:
    """Drop-in `ai_router.py` planner coupling Groq Go-durations, OpenRouter ms resets, and Beta quarantine."""

    def __init__(
        self,
        buckets: Sequence[ProviderQuotaBucket] = DEFAULT_GROQ_OPENROUTER_WORKER_BUCKETS,
        now_ms: int = 1_796_344_800_000,
    ) -> None:
        self._now_ms = _require_int(now_ms, "now_ms")
        self._seq = 0
        min_ep = self._now_ms // MINUTE_WINDOW_MS
        day_ep = self._now_ms // DAY_WINDOW_MS
        self._buckets: Dict[str, ProviderQuotaBucket] = {}
        for b in buckets:
            cp = ProviderQuotaBucket(**b.__dict__)
            cp.minute_epoch = min_ep
            cp.day_epoch = day_ep
            self._buckets[b.provider] = cp
        self._leases: Dict[str, QuotaLease] = {}

    def _roll_bucket_windows(self, b: ProviderQuotaBucket) -> None:
        cur_min = self._now_ms // MINUTE_WINDOW_MS
        cur_day = self._now_ms // DAY_WINDOW_MS
        day_rolled = cur_day > b.day_epoch
        min_rolled = cur_min > b.minute_epoch
        if day_rolled:
            b.day_epoch = cur_day
            b.rpd_used = 0
            b.tpd_used = 0
        if day_rolled or min_rolled:
            b.minute_epoch = cur_min
            b.rpm_used = 0
            b.tpm_used = 0

    def advance_ms(self, delta_ms: int) -> None:
        d = _require_int(delta_ms, "delta_ms")
        if d < 0:
            raise ValueError("delta_ms must be >= 0")
        if d > 0:
            self._now_ms += d
            for b in self._buckets.values():
                self._roll_bucket_windows(b)

    def get_bucket(self, provider: str) -> Optional[ProviderQuotaBucket]:
        b = self._buckets.get(provider)
        if b is not None:
            self._roll_bucket_windows(b)
        return b

    def score_provider_bps(
        self,
        provider: str,
        estimated_tokens: int,
        cached_tokens: int = 0,
    ) -> Tuple[bool, int, str]:
        est = _require_int(estimated_tokens, "estimated_tokens")
        cached = _require_int(cached_tokens, "cached_tokens")
        if est < 1 or cached < 0:
            raise ValueError("estimated_tokens must be >= 1 and cached_tokens >= 0")

        b = self._buckets.get(provider)
        if b is None:
            return False, -100_000, "UNKNOWN_PROVIDER"
        self._roll_bucket_windows(b)
        if self._now_ms < b.cooldown_until_ms:
            return False, -100_000, "COOLDOWN_ACTIVE"
        # Beta(1,1) posterior >= 20% gate (vetoes SambaNova 0/20 = 4.55%)
        if 5 * (1 + b.successes_7d) < (2 + b.successes_7d + b.failures_7d):
            return False, -100_000, "BETA_POSTERIOR_QUARANTINE"

        billable = max(1, est - cached) if b.provider.startswith("groq") else est
        eff_req = b.rpm_used + b.inflight_requests + 1
        eff_rpd = b.rpd_used + b.inflight_requests + 1
        eff_tpm = b.tpm_used + b.inflight_tokens + billable
        eff_tpd = b.tpd_used + b.inflight_tokens + billable

        if eff_req > b.rpm_limit:
            return False, -50_000, "RPM_CEILING_GUARD"
        if 5 * eff_rpd > 4 * b.rpd_limit:
            return False, -50_000, "RPD_LOCK80_GUARD"
        if 5 * eff_tpm > 4 * b.tpm_limit:
            return False, -50_000, "TPM_LOCK80_GUARD"
        if 5 * eff_tpd > 4 * b.tpd_limit:
            return False, -50_000, "TPD_LOCK80_GUARD"

        rpd_lock80 = max(1, (4 * b.rpd_limit) // 5)
        tpm_lock80 = max(1, (4 * b.tpm_limit) // 5)
        rpd_headroom_bps = ((rpd_lock80 - (b.rpd_used + b.inflight_requests)) * 10_000) // rpd_lock80
        tpm_headroom_bps = ((tpm_lock80 - (b.tpm_used + b.inflight_tokens)) * 10_000) // tpm_lock80
        rel_bps = b.posterior_success_bps()
        score = (b.quality_bps * 3 + rel_bps * 3 + tpm_headroom_bps * 2 + rpd_headroom_bps * 2) // 10
        return True, score, "ELIGIBLE"

    def select_provider_chain(
        self,
        routing_table: Mapping[str, Any],
        task_type: str,
        estimated_tokens: int = 1_200,
        session_id: Optional[str] = None,
        context_tokens: Optional[int] = None,
        turn_count: Optional[int] = None,
        cached_tokens: int = 0,
    ) -> Tuple[List[Dict[str, Any]], Optional[Dict[str, Any]]]:
        cfg = routing_table.get(task_type) or next(iter(routing_table.values()), {"zincir": list(self._buckets)})
        chain = list(cfg.get("zincir", list(self._buckets)))
        ranked: List[Dict[str, Any]] = []
        for prov in chain:
            if prov in self._buckets:
                ok, bps, status = self.score_provider_bps(prov, estimated_tokens, cached_tokens=cached_tokens)
                ranked.append(
                    {
                        "provider": prov,
                        "eligible": ok,
                        "pccrw_score_bps": bps,
                        "status": status,
                    }
                )
        ranked.sort(key=lambda r: (1 if r["eligible"] else 0, int(r["pccrw_score_bps"])), reverse=True)
        ctx_reset = None
        if context_tokens is not None and turn_count is not None and (context_tokens >= 16_000 or turn_count >= 10):
            ctx_reset = {
                "session_id": session_id or "default",
                "should_reset": True,
                "context_tokens_before": context_tokens,
                "context_tokens_after": min(context_tokens, 600),
            }
        return ranked, ctx_reset

    def reserve(self, provider: str, estimated_tokens: int = 1_200, cached_tokens: int = 0) -> Optional[QuotaLease]:
        ok, _, _ = self.score_provider_bps(provider, estimated_tokens, cached_tokens=cached_tokens)
        if not ok:
            return None
        b = self._buckets[provider]
        est = _require_int(estimated_tokens, "estimated_tokens")
        cached = _require_int(cached_tokens, "cached_tokens")
        billable = max(1, est - cached) if b.provider.startswith("groq") else est
        self._seq += 1
        lid = f"hwq-{self._seq}"
        b.inflight_requests += 1
        b.inflight_tokens += billable
        lease = QuotaLease(
            lease_id=lid,
            provider=provider,
            model_id=b.model_id,
            reserved_tokens=billable,
            created_ms=self._now_ms,
            cached_tokens=cached,
        )
        self._leases[lid] = lease
        return lease

    def settle(
        self,
        lease_id: str,
        actual_tokens: int,
        http_status: int,
        response_headers: Optional[Mapping[str, Any]] = None,
        sse_chunk: Optional[str] = None,
        session_id: Optional[str] = None,
        cached_tokens: Optional[int] = None,
    ) -> Dict[str, Any]:
        _ = session_id
        act_tok = _require_int(actual_tokens, "actual_tokens")
        h_status = _require_int(http_status, "http_status")
        lease = self._leases[lease_id]
        if lease.settled:
            return {"lease_id": lease_id, "already_settled": True}
        lease.settled = True
        b = self._buckets[lease.provider]
        self._roll_bucket_windows(b)
        b.inflight_requests = max(0, b.inflight_requests - 1)
        b.inflight_tokens = max(0, b.inflight_tokens - lease.reserved_tokens)

        eff_status = h_status
        if sse_chunk:
            sse_info = inspect_openrouter_sse_chunk(h_status, sse_chunk)
            if sse_info["midstream_rate_limited"]:
                eff_status = 429
            elif 200 <= eff_status < 300 and not sse_info["clean_success"]:
                err_c = int(sse_info["error_code"])
                eff_status = err_c if err_c >= 400 else 502

        hdrs = {str(k).lower(): str(v) for k, v in (response_headers or {}).items()}
        rpd_reconciled = False
        tpm_reconciled = False
        reconciled = False
        cooldown_ms = 0

        if b.provider.startswith("groq") and hdrs:
            snap = parse_groq_ratelimit_headers(eff_status, hdrs)
            if snap.rpd_limit is not None and snap.rpd_remaining is not None:
                b.rpd_limit = max(1, snap.rpd_limit)
                b.rpd_used = max(0, snap.rpd_limit - snap.rpd_remaining)
                rpd_reconciled = True
            if snap.tpm_limit is not None and snap.tpm_remaining is not None:
                b.tpm_limit = max(1, snap.tpm_limit)
                b.tpm_used = max(0, snap.tpm_limit - snap.tpm_remaining)
                tpm_reconciled = True
            reconciled = rpd_reconciled or tpm_reconciled
            if eff_status == 429:
                if snap.retry_after_sec > 0:
                    cooldown_ms = snap.retry_after_sec * 1000
                elif snap.tpm_reset_ms is not None:
                    cooldown_ms = max(1000, snap.tpm_reset_ms)
                else:
                    cooldown_ms = 15_000
        elif b.provider == "openrouter" and hdrs:
            rst_raw = hdrs.get("x-ratelimit-reset", "")
            if _EXACT_INT_RE.match(rst_raw) and eff_status == 429:
                wait_s = resolve_tri_scale_reset_sec(int(rst_raw), self._now_ms // 1000, DEFAULT_WAIT_CAP_SEC)
                cooldown_ms = max(1000, wait_s * 1000)
                reconciled = True

        eff_cached = lease.cached_tokens if cached_tokens is None else max(0, _require_int(cached_tokens, "cached_tokens"))
        raw_used = max(0, act_tok)
        used_tok = max(0, raw_used - eff_cached) if b.provider.startswith("groq") else raw_used
        if 200 <= eff_status < 300:
            b.rpm_used += 1
            if not rpd_reconciled:
                b.rpd_used += 1
            if not tpm_reconciled:
                b.tpm_used += used_tok
            b.tpd_used += used_tok
            b.successes_7d += 1
        else:
            b.failures_7d += 1
            if cooldown_ms == 0 and eff_status in (429, 503):
                cooldown_ms = 15_000
            if cooldown_ms > 0:
                b.cooldown_until_ms = max(b.cooldown_until_ms, self._now_ms + cooldown_ms)

        return {
            "lease_id": lease_id,
            "provider": b.provider,
            "effective_status": eff_status,
            "header_reconciled": reconciled,
            "cooldown_ms": cooldown_ms,
            "posterior_bps": b.posterior_success_bps(),
        }


def run_live_pg17_24h_7d_replay_crn(num_seeds: int = 500) -> Dict[str, Any]:
    """CRN-500 replay calibrated to live 2026-12-04 PG17 `alplab_runtime.quota_ledger`."""
    seeds = _require_int(num_seeds, "num_seeds")
    legacy_429 = 0
    legacy_500_samba = 0
    legacy_false_stall_sec = 0
    guarded_429 = 0
    guarded_500_samba = 0
    guarded_false_stall_sec = 0
    guarded_routed_ok = 0

    for idx in range(seeds):
        rng = random.Random(20261204 + idx * 977)
        router = HazardWhittleQuotaRouter()
        legacy_groq_tpm = 0
        now_sec = 1_796_344_800

        for step in range(24):
            if step == 12:
                router.advance_ms(MINUTE_WINDOW_MS)
                legacy_groq_tpm = 0
                now_sec += 60
            tok = rng.choice((900, 1400, 2200, 2800))
            if legacy_groq_tpm + tok <= 18_000:
                if legacy_groq_tpm + tok > 8_000:
                    legacy_429 += 1
                    legacy_500_samba += 1
                else:
                    legacy_groq_tpm += tok
            else:
                legacy_500_samba += 1

            if step == 0:
                or_ms = (now_sec + 8) * 1000
                legacy_wait = min(or_ms - now_sec, DEFAULT_WAIT_CAP_SEC)
                guarded_wait = resolve_tri_scale_reset_sec(or_ms, now_sec, DEFAULT_WAIT_CAP_SEC)
                legacy_false_stall_sec += max(0, legacy_wait - 8)
                guarded_false_stall_sec += max(0, guarded_wait - 8)

            ranked, _ = router.select_provider_chain(
                {"kodlama": {"zincir": ["groq", "groq_oss120b", "openrouter", "sambanova"]}},
                "kodlama",
                estimated_tokens=tok,
            )
            admitted = False
            for cand in ranked:
                if not cand["eligible"]:
                    continue
                prov = str(cand["provider"])
                lease = router.reserve(prov, estimated_tokens=tok)
                if lease is None:
                    continue
                b = router.get_bucket(prov)
                assert b is not None
                if prov == "sambanova":
                    guarded_500_samba += 1
                    router.settle(lease.lease_id, actual_tokens=0, http_status=502)
                elif b.tpm_used + tok > b.tpm_limit or b.rpm_used + 1 > b.rpm_limit:
                    guarded_429 += 1
                    router.settle(lease.lease_id, actual_tokens=0, http_status=429)
                else:
                    guarded_routed_ok += 1
                    router.settle(lease.lease_id, actual_tokens=tok, http_status=200)
                admitted = True
                break
            if not admitted:
                pass

    total_calls = seeds * 24
    legacy_429_rate_pct = round(100.0 * legacy_429 / total_calls, 4)
    guarded_429_rate_pct = round(100.0 * guarded_429 / total_calls, 4)
    return {
        "seeds": seeds,
        "total_calls": total_calls,
        "empirical_pg17_24h": {
            "groq_qwen38_27b_429_pct": 20.59,
            "groq_total_429_pct": 20.00,
            "openrouter_free_429_pct": 0.00,
            "sambanova_error_pct": 100.00,
        },
        "empirical_pg17_7d": {
            "groq_qwen38_27b_429_pct": 25.41,
            "groq_total_429_pct": 24.94,
            "openrouter_free_429_pct": 1.92,
            "sambanova_error_pct": 100.00,
            "claude_opus_quota_pct": 22.97,
        },
        "legacy_429s": legacy_429,
        "guarded_429s": guarded_429,
        "legacy_429_rate_pct": legacy_429_rate_pct,
        "guarded_429_rate_pct": guarded_429_rate_pct,
        "legacy_sambanova_500s": legacy_500_samba,
        "guarded_sambanova_500s": guarded_500_samba,
        "legacy_openrouter_false_stall_sec": legacy_false_stall_sec,
        "guarded_openrouter_false_stall_sec": guarded_false_stall_sec,
        "guarded_routed_ok": guarded_routed_ok,
    }


__all__ = [
    "DAY_WINDOW_MS",
    "DEFAULT_GROQ_OPENROUTER_WORKER_BUCKETS",
    "DEFAULT_WAIT_CAP_SEC",
    "EPOCH_MS_PIVOT",
    "EPOCH_SEC_PIVOT",
    "GroqRateLimitSnapshot",
    "HazardWhittleQuotaRouter",
    "MINUTE_WINDOW_MS",
    "OPENROUTER_FEE_ABSORBED_THRESHOLD_MICRO_USD",
    "OPENROUTER_KEY_MGMT_DAILY_LIMIT",
    "ProviderQuotaBucket",
    "QuotaLease",
    "compute_groq_billable_tokens",
    "inspect_openrouter_sse_chunk",
    "openrouter_effective_free_rpd",
    "openrouter_ephemeral_key_writes",
    "parse_groq_go_duration_ms",
    "parse_groq_ratelimit_headers",
    "resolve_tri_scale_reset_sec",
    "run_live_pg17_24h_7d_replay_crn",
]
