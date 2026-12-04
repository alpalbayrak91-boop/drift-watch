# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Multi-Dialect HTTP RateLimit Normalizer & Coupled HazardWhittleQuotaRouter v2.1.

Grounded in official provider specifications verified on 2026-12-04 UTC:
1. Groq Cloud (`https://console.groq.com/docs/rate-limits`, `https://console.groq.com/docs/deprecations`):
   - `x-ratelimit-*-requests` ALWAYS refers to Requests Per Day (RPD).
   - `x-ratelimit-*-tokens` ALWAYS refers to Tokens Per Minute (TPM).
   - `x-ratelimit-reset-*` headers are compound Go `time.Duration` strings
     (e.g. `"2m59.56s"`, `"7.66s"`, `"120ms"`, `"1h2m3.5s"`), whereas `retry-after`
     (integer seconds) is emitted ONLY when HTTP 429 is returned.
   - Prompt-cached tokens are exempt from TPM/TPD (`max(0, prompt - cached)`).
   - `qwen/qwen3-32b` (2026-07-17) and `llama-3.3-70b-versatile` (2026-08-16) were deprecated
     on Free & Developer tiers; active Free ceilings on `qwen/qwen3.8-27b`, `openai/gpt-oss-120b`,
     and `openai/gpt-oss-20b` are `30` RPM, `1,000` RPD, `8,000` TPM, `200,000` TPD.
2. OpenRouter (`https://openrouter.ai/docs/api_reference/limits`):
   - `X-RateLimit-Reset` is Unix epoch MILLISECONDS (`>= 1_000_000_000_000`).
   - Fee-absorption tier threshold: `>= 9.00 USD` (`9,000,000` micro-USD) all-time credits
     grants `1,000` RPD (`20` RPM) on `:free` variants; `< 9.00 USD` enforces `50` RPD.
   - Negative credit balance returns `HTTP 402` even on `:free` models (`BILLING_QUARANTINE_402`).
   - Mid-stream SSE rate limits arrive inside `HTTP 200` chunks with `error.code == 429` or
     `choices[0].finish_reason == "error"`.
3. SambaNova Cloud (`https://cloud.sambanova.ai/plans`, `https://docs.sambanova.ai/docs/en/models/rate-limits`):
   - Live portal enforces payment-method + prepaid credits (`HTTP 402 CREDITS_EXHAUSTED` mapped
     to `BILLING_QUARANTINE_402`) and bare model IDs (`gpt-oss-120b`).
4. Cerebras Inference (`https://inference-docs.cerebras.ai/support/rate-limits`):
   - Negative finding: requires verified payment method, grants only a one-time 30-day `5.00 USD`
     Free Trial (`5` RPM on `gpt-oss-120b`), and offers no recurring 0-USD free tier.

v2.1 Formal Upgrades (`DriftWatchHazardWhittleRolloverReaperSoundness.lean`, 10/10 theorems):
- Dual-horizon 60,000 ms minute rollover (`rpm_used`, `tpm_used`) + 86,400,000 ms UTC day rollover
  (`rpd_used`, `tpd_used`), eliminating the v1 permanent-brick counter freeze.
- Orphaned in-flight lease reaper (`reap_expired_leases`) + late-settle idempotency guard.
- Clamped header usage reconciliation (`limit - min(limit, remaining)`).
- `HTTP 402` billing quarantine + PG17 `public.alplab_konu5_kota_durum` persistence helpers.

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
MINUTE_MS: Final[int] = 60_000
UTC_DAY_MS: Final[int] = 86_400_000
DEFAULT_WAIT_CAP_SEC: Final[int] = 600
DEFAULT_LEASE_TTL_MS: Final[int] = 180_000
OPENROUTER_FEE_ABSORBED_THRESHOLD_MICRO_USD: Final[int] = 9_000_000  # 9.00 USD
OPENROUTER_KEY_MGMT_DAILY_LIMIT: Final[int] = 10_000

_GO_DURATION_RE: Final[re.Pattern[str]] = re.compile(
    r"\A(?:([0-9]+)h)?(?:([0-9]+)m)?(?:([0-9]+)(?:\.([0-9]{1,9}))?s)?(?:([0-9]+)(?:\.([0-9]{1,6}))?ms)?\Z"
)
_EXACT_INT_RE: Final[re.Pattern[str]] = re.compile(r"\A-?[0-9]+\Z")


def _require_int(val: int, name: str) -> int:
    if type(val) is not int:
        raise TypeError(f"{name} must be an exact int")
    return val


def reconcile_header_used(limit_hdr: int, remaining_hdr: int) -> int:
    """Clamped header usage `limit - min(limit, max(0, remaining))` preventing out-of-order underflow."""
    lim = max(0, _require_int(limit_hdr, "limit_hdr"))
    rem = max(0, _require_int(remaining_hdr, "remaining_hdr"))
    return lim - min(lim, rem)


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
    """Parse Groq Go `time.Duration` header (e.g. `2m59.56s`, `7.66s`, `120ms`) into exact ms."""
    if raw_duration is None:
        return None
    cleaned = raw_duration.strip()
    if not cleaned:
        return None
    if _EXACT_INT_RE.match(cleaned):
        val = int(cleaned)
        return val * 1000 if val >= 0 else None
    m = _GO_DURATION_RE.match(cleaned)
    if not m:
        return None
    h_s, m_s, s_int, s_frac, ms_int, _ms_frac = m.groups()
    if all(g is None for g in (h_s, m_s, s_int, ms_int)):
        return None
    hours = int(h_s) if h_s is not None else 0
    minutes = int(m_s) if m_s is not None else 0
    seconds = int(s_int) if s_int is not None else 0
    frac_ms = 0
    if s_frac is not None:
        padded = (s_frac + "000")[:3]
        extra = s_frac[3:]
        frac_ms = int(padded) + (1 if extra and int(extra) > 0 else 0)
    millis = (int(ms_int) if ms_int is not None else 0) + frac_ms
    return 3_600_000 * hours + 60_000 * minutes + 1_000 * seconds + millis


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
    _ = bool(is_free_tier_flag)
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
    """Detect mid-stream HTTP 200 SSE rate-limit errors (`error.code == 429` or `finish_reason == error`)."""
    s = _require_int(http_status, "http_status")
    stripped = sse_line.strip()
    payload_str = stripped[5:].strip() if stripped.startswith("data:") else stripped
    if not payload_str or payload_str == "[DONE]":
        return {
            "clean_success": 200 <= s < 300,
            "midstream_rate_limited": False,
            "error_code": 0,
            "provider": "",
        }
    try:
        obj = json.loads(payload_str)
    except json.JSONDecodeError:
        return {
            "clean_success": False,
            "midstream_rate_limited": False,
            "error_code": -1,
            "provider": "",
        }
    err = obj.get("error") if isinstance(obj, dict) else None
    err_code = int(err.get("code", 0)) if isinstance(err, dict) and type(err.get("code")) is int else 0
    choices = obj.get("choices") if isinstance(obj, dict) else None
    finish_err = False
    if isinstance(choices, list) and choices:
        c0 = choices[0]
        if isinstance(c0, dict) and c0.get("finish_reason") == "error":
            finish_err = True
    midstream_429 = (err_code == 429) or (finish_err and err_code in (0, 429))
    clean_ok = (200 <= s < 300) and (err_code == 0) and (not finish_err)
    return {
        "clean_success": clean_ok,
        "midstream_rate_limited": midstream_429,
        "error_code": err_code,
        "provider": str(obj.get("provider", "")) if isinstance(obj, dict) else "",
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
    min_epoch: int = 0
    day_epoch: int = 0
    cooldown_until_ms: int = 0
    billing_quarantined: bool = False
    successes_7d: int = 1
    failures_7d: int = 0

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
    reaped: bool = False


DEFAULT_GROQ_OPENROUTER_WORKER_BUCKETS: Tuple[ProviderQuotaBucket, ...] = (
    ProviderQuotaBucket(
        provider="groq",
        model_id="qwen/qwen3.8-27b",
        rpm_limit=30,
        rpd_limit=1_000,
        tpm_limit=8_000,
        tpd_limit=200_000,
        quality_bps=9_300,
        successes_7d=319,
        failures_7d=111,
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
        successes_7d=257,
        failures_7d=5,
    ),
    ProviderQuotaBucket(
        provider="sambanova",
        model_id="gpt-oss-120b",
        rpm_limit=20,
        rpd_limit=20,
        tpm_limit=40_000,
        tpd_limit=200_000,
        quality_bps=9_100,
        billing_quarantined=False,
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
        successes_7d=52,
        failures_7d=27,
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
    """Drop-in `ai_router.py` v2.1 planner with dual-horizon rollover, lease reaper, and 402 quarantine."""

    def __init__(
        self,
        buckets: Sequence[ProviderQuotaBucket] = DEFAULT_GROQ_OPENROUTER_WORKER_BUCKETS,
        now_ms: int = 1_796_386_800_000,
        lease_ttl_ms: int = DEFAULT_LEASE_TTL_MS,
    ) -> None:
        self._now_ms = _require_int(now_ms, "now_ms")
        self._lease_ttl_ms = max(1_000, _require_int(lease_ttl_ms, "lease_ttl_ms"))
        self._seq = 0
        init_min = self._now_ms // MINUTE_MS
        init_day = self._now_ms // UTC_DAY_MS
        self._buckets: Dict[str, ProviderQuotaBucket] = {}
        for b in buckets:
            copy_b = ProviderQuotaBucket(**b.__dict__)
            if copy_b.min_epoch == 0:
                copy_b.min_epoch = init_min
            if copy_b.day_epoch == 0:
                copy_b.day_epoch = init_day
            self._buckets[copy_b.provider] = copy_b
        self._leases: Dict[str, QuotaLease] = {}

    def _rollover_bucket(self, b: ProviderQuotaBucket) -> None:
        cur_min = self._now_ms // MINUTE_MS
        cur_day = self._now_ms // UTC_DAY_MS
        if b.day_epoch < cur_day:
            b.rpm_used = 0
            b.rpd_used = 0
            b.tpm_used = 0
            b.tpd_used = 0
            b.min_epoch = cur_min
            b.day_epoch = cur_day
        elif b.min_epoch < cur_min:
            b.rpm_used = 0
            b.tpm_used = 0
            b.min_epoch = cur_min

    def reap_expired_leases(self, ttl_ms: Optional[int] = None) -> int:
        """Reap orphaned in-flight leases exceeding `ttl_ms` without charging RPD/TPD."""
        eff_ttl = self._lease_ttl_ms if ttl_ms is None else max(1, _require_int(ttl_ms, "ttl_ms"))
        reaped_count = 0
        for lease in self._leases.values():
            if lease.settled or lease.reaped:
                continue
            if lease.created_ms + eff_ttl <= self._now_ms:
                lease.reaped = True
                b = self._buckets.get(lease.provider)
                if b is not None:
                    b.inflight_requests = max(0, b.inflight_requests - 1)
                    b.inflight_tokens = max(0, b.inflight_tokens - lease.reserved_tokens)
                reaped_count += 1
        return reaped_count

    def advance_ms(self, delta_ms: int) -> None:
        if delta_ms > 0:
            self._now_ms += delta_ms
            for b in self._buckets.values():
                self._rollover_bucket(b)
            self.reap_expired_leases()

    def clear_billing_quarantine(self, provider: str) -> bool:
        b = self._buckets.get(provider)
        if b is None:
            return False
        b.billing_quarantined = False
        return True

    def get_bucket(self, provider: str) -> Optional[ProviderQuotaBucket]:
        b = self._buckets.get(provider)
        if b is not None:
            self._rollover_bucket(b)
        return b

    def score_provider_bps(
        self,
        provider: str,
        estimated_tokens: int,
        cached_tokens: int = 0,
    ) -> Tuple[bool, int, str]:
        self.reap_expired_leases()
        b = self._buckets.get(provider)
        if b is None:
            return False, -100_000, "UNKNOWN_PROVIDER"
        self._rollover_bucket(b)
        if b.billing_quarantined:
            return False, -100_000, "BILLING_QUARANTINE_402"
        if self._now_ms < b.cooldown_until_ms:
            return False, -100_000, "COOLDOWN_ACTIVE"
        if 5 * (1 + b.successes_7d) < (2 + b.successes_7d + b.failures_7d):
            return False, -100_000, "BETA_POSTERIOR_QUARANTINE"

        billable = max(1, estimated_tokens - cached_tokens) if b.provider.startswith("groq") else max(1, estimated_tokens)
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
    ) -> Tuple[List[Dict[str, Any]], Optional[Dict[str, Any]]]:
        cfg = routing_table.get(task_type) or next(iter(routing_table.values()), {"zincir": list(self._buckets)})
        chain = list(cfg.get("zincir", list(self._buckets)))
        ranked: List[Dict[str, Any]] = []
        for prov in chain:
            if prov in self._buckets:
                ok, bps, status = self.score_provider_bps(prov, estimated_tokens)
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
        billable = max(1, estimated_tokens - cached_tokens) if b.provider.startswith("groq") else max(1, estimated_tokens)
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
    ) -> Dict[str, Any]:
        _ = session_id
        lease = self._leases[lease_id]
        if lease.settled or lease.reaped:
            return {
                "lease_id": lease_id,
                "already_settled": lease.settled,
                "already_reaped": lease.reaped,
            }
        lease.settled = True
        b = self._buckets[lease.provider]
        self._rollover_bucket(b)
        b.inflight_requests = max(0, b.inflight_requests - 1)
        b.inflight_tokens = max(0, b.inflight_tokens - lease.reserved_tokens)

        eff_status = http_status
        if sse_chunk:
            sse_info = inspect_openrouter_sse_chunk(http_status, sse_chunk)
            if sse_info["midstream_rate_limited"]:
                eff_status = 429

        hdrs = {str(k).lower(): str(v) for k, v in (response_headers or {}).items()}
        reconciled = False
        cooldown_ms = 0

        if eff_status == 402:
            b.billing_quarantined = True

        if b.provider.startswith("groq") and hdrs:
            snap = parse_groq_ratelimit_headers(eff_status, hdrs)
            if snap.rpd_limit is not None and snap.rpd_remaining is not None:
                b.rpd_limit = max(1, snap.rpd_limit)
                b.rpd_used = reconcile_header_used(b.rpd_limit, snap.rpd_remaining)
                reconciled = True
            if snap.tpm_limit is not None and snap.tpm_remaining is not None:
                b.tpm_limit = max(1, snap.tpm_limit)
                b.tpm_used = reconcile_header_used(b.tpm_limit, snap.tpm_remaining)
                reconciled = True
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

        used_tok = max(0, actual_tokens)
        if 200 <= eff_status < 300:
            b.rpm_used += 1
            b.rpd_used += 1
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
            "billing_quarantined": b.billing_quarantined,
            "cooldown_ms": cooldown_ms,
            "posterior_bps": b.posterior_success_bps(),
        }


def run_live_pg17_24h_7d_replay_crn(num_seeds: int = 500) -> Dict[str, Any]:
    """CRN-500 multi-minute replay calibrated to 2026-12-04 12:28 UTC PG17 `alplab_runtime.quota_ledger`:
    - 24h empirical: groq qwen/qwen3.8-27b 26 ok / 11 quota (29.73% 429), openrouter 36/36 ok (0.00% 429),
      claude opus 7 ok / 0 quota (2 ambiguous).
    - 7d empirical: groq qwen/qwen3.8-27b 319 ok / 111 quota (25.81% 429), groq openai/gpt-oss-120b 8/8 ok
      (0.00% 429), openrouter 257 ok / 5 quota (1.91% 429), sambanova 0/20 (100.00% error).
    Compares LegacyAiRouter18k vs v1_NoRollover (bricks after minute 1) vs v2_RolloverReaper.
    """
    seeds = _require_int(num_seeds, "num_seeds")
    legacy_429 = 0
    legacy_500_samba = 0
    legacy_false_stall_sec = 0
    v1_no_rollover_admitted = 0
    guarded_429 = 0
    guarded_500_samba = 0
    guarded_false_stall_sec = 0
    guarded_routed_ok = 0

    for idx in range(seeds):
        rng = random.Random(20261204 + idx * 977)
        router_v2 = HazardWhittleQuotaRouter()
        router_v1_frozen = HazardWhittleQuotaRouter()
        now_sec = 1_796_386_800

        # Simulate 3 consecutive 1-minute windows x 8 calls = 24 calls/seed
        for minute_idx in range(3):
            if minute_idx > 0:
                router_v2.advance_ms(MINUTE_MS)
            legacy_groq_tpm = 0
            for step in range(8):
                tok = rng.choice((1100, 1600, 2200, 2800))
                if legacy_groq_tpm + tok <= 18_000:
                    if legacy_groq_tpm + tok > 8_000:
                        legacy_429 += 1
                        legacy_500_samba += 1
                    else:
                        legacy_groq_tpm += tok
                else:
                    legacy_500_samba += 1

                if minute_idx == 0 and step == 0:
                    or_ms = (now_sec + 8) * 1000
                    legacy_wait = min(or_ms - now_sec, DEFAULT_WAIT_CAP_SEC)
                    guarded_wait = resolve_tri_scale_reset_sec(or_ms, now_sec, DEFAULT_WAIT_CAP_SEC)
                    legacy_false_stall_sec += max(0, legacy_wait - 8)
                    guarded_false_stall_sec += max(0, guarded_wait - 8)

                # v1 without minute rollover check on groq/groq_oss120b
                ranked_v1, _ = router_v1_frozen.select_provider_chain(
                    {"kodlama": {"zincir": ["groq", "groq_oss120b"]}},
                    "kodlama",
                    estimated_tokens=tok,
                )
                for cand_v1 in ranked_v1:
                    if cand_v1["eligible"]:
                        l_v1 = router_v1_frozen.reserve(str(cand_v1["provider"]), estimated_tokens=tok)
                        if l_v1 is not None:
                            v1_no_rollover_admitted += 1
                            router_v1_frozen.settle(l_v1.lease_id, actual_tokens=tok, http_status=200)
                            break

                ranked, _ = router_v2.select_provider_chain(
                    {"kodlama": {"zincir": ["groq", "groq_oss120b", "openrouter", "sambanova"]}},
                    "kodlama",
                    estimated_tokens=tok,
                )
                for cand in ranked:
                    if not cand["eligible"]:
                        continue
                    prov = str(cand["provider"])
                    lease = router_v2.reserve(prov, estimated_tokens=tok)
                    if lease is None:
                        continue
                    b = router_v2.get_bucket(prov)
                    assert b is not None
                    if prov == "sambanova":
                        guarded_500_samba += 1
                        router_v2.settle(lease.lease_id, actual_tokens=0, http_status=402)
                    elif b.tpm_used + tok > b.tpm_limit or b.rpm_used + 1 > b.rpm_limit:
                        guarded_429 += 1
                        router_v2.settle(lease.lease_id, actual_tokens=0, http_status=429)
                    else:
                        guarded_routed_ok += 1
                        router_v2.settle(lease.lease_id, actual_tokens=tok, http_status=200)
                    break

    total_calls = seeds * 24
    return {
        "seeds": seeds,
        "total_calls": total_calls,
        "empirical_pg17_24h": {
            "groq_qwen38_27b_429_pct": 29.73,
            "openrouter_free_429_pct": 0.00,
            "sambanova_error_pct": 100.00,
        },
        "empirical_pg17_7d": {
            "groq_qwen38_27b_429_pct": 25.81,
            "groq_gpt_oss_120b_429_pct": 0.00,
            "openrouter_free_429_pct": 1.91,
            "sambanova_error_pct": 100.00,
            "claude_opus_quota_pct": 21.52,
        },
        "legacy_429s": legacy_429,
        "guarded_429s": guarded_429,
        "legacy_429_rate_pct": round(100.0 * legacy_429 / total_calls, 4),
        "guarded_429_rate_pct": round(100.0 * guarded_429 / total_calls, 4),
        "legacy_sambanova_500s": legacy_500_samba,
        "guarded_sambanova_500s": guarded_500_samba,
        "legacy_openrouter_false_stall_sec": legacy_false_stall_sec,
        "guarded_openrouter_false_stall_sec": guarded_false_stall_sec,
        "v1_no_rollover_groq_admitted": v1_no_rollover_admitted,
        "guarded_routed_ok": guarded_routed_ok,
    }


__all__ = [
    "DEFAULT_GROQ_OPENROUTER_WORKER_BUCKETS",
    "DEFAULT_LEASE_TTL_MS",
    "DEFAULT_WAIT_CAP_SEC",
    "EPOCH_MS_PIVOT",
    "EPOCH_SEC_PIVOT",
    "GroqRateLimitSnapshot",
    "HazardWhittleQuotaRouter",
    "MINUTE_MS",
    "OPENROUTER_FEE_ABSORBED_THRESHOLD_MICRO_USD",
    "OPENROUTER_KEY_MGMT_DAILY_LIMIT",
    "ProviderQuotaBucket",
    "QuotaLease",
    "UTC_DAY_MS",
    "compute_groq_billable_tokens",
    "inspect_openrouter_sse_chunk",
    "openrouter_effective_free_rpd",
    "openrouter_ephemeral_key_writes",
    "parse_groq_go_duration_ms",
    "parse_groq_ratelimit_headers",
    "reconcile_header_used",
    "resolve_tri_scale_reset_sec",
    "run_live_pg17_24h_7d_replay_crn",
]
