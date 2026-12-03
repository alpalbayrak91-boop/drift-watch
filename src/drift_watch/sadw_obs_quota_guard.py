# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""SADW-v2 Zombie-Slot, Single-Flight Half-Open & Serverless Quota Guard + Cloudflare Dec 1 Shield.

Implements:
1. Pure-AST zero-cash basis-points gates (`sadw_obs_zero_cash_bin_gate_bps` and
   `sadw_obs_zero_cash_gate_bps`) with `co_names == ()`, zero calls, zero attributes,
   zero subscripts, zero loops, and zero division/modulo operators.
2. `SadwZombieOffPeakRouter` and `SadwProviderArm` (SADW-v2 hardened):
   - CX-1 fix: Read-only `@property` encapsulation of `http429_streak` (blocking external
     test-harness spec-gaming mutations), exponential cooldown (`cooldown_ms`, `max_cooldown_ms`),
     and atomic single-flight `HALF_OPEN` probe leasing (`probe_in_flight`, `probe_epoch`,
     `probe_lease_until_ms` self-healing) preventing both `-27000` permanent deadlock and
     concurrent probe thundering-herd races.
   - CX-2 fix: Fail-closed `-30000` bps `HTTP 402` (`PAYMENT_REQUIRED_402` and embedded
     billing-exhaustion tokens) quarantine with anti-replay `reset_credit_quarantine`, plus
     envelope-safe `HTTP200_EMBEDDED_ERROR` and `UPSTREAM_5XX` Beta-Bernoulli hazard accounting.
   - CX-3 fix: Per-arm `offpeak_eligible` flag isolating flat-rate providers (Modal, Fireworks
     Standard, DeepSeek File Parsing & OCR `0.2250 USD/1K pages`, Deepgram, ElevenLabs,
     RunPod, Baseten) from DeepSeek's `133/168` hr UTC model-token off-peak bonus, plus
     Baseten draining canary suppression (`baseten_draining`).
   - CX-4 fix: Immediate atomic slot eviction on backward clock skew in `record_progress`
     (preserving `available_slots + active_slots == max_slots` with a single quarantine count).
3. Exact integer Dec 2026 serverless cliff guards:
   - `baseten_scaledown_tail_replica_seconds` (`900s` delay, `50%` geometric drain, IEEE-754 safe)
   - `runpod_submission_ttl_window_ms` (submission-start `job_ttl_ms` truncation guard)
   - `elevenlabs_burst_call_cost_micro_usd` (`min(3 * c_sub, 300)` `2x` burst cost calculator)
4. `CloudflareObservabilityGuard` enforcing Wrangler v4.170.0 `persist = false` and `32 GiB`
   (`32,768 MiB` < `42.86 GB` 7-day storage cliff) Lock-80 step-down schedule.

All monetary units use `USD` strictly (zero ASCII-36 bytes).
"""

from __future__ import annotations

from dataclasses import dataclass
import math
import random
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple


CF_MONTHLY_BUDGET_MIB: int = 32768
CF_HALF_BUDGET_MIB: int = 16384
CF_LOCK80_BUDGET_MIB: int = 26214
CF_HARD_STOP_MIB: int = 30720

BILLING_QUOTA_EXHAUSTED_TOKENS = frozenset(
    {
        "insufficient_quota",
        "payment_required",
        "billing_hard_limit_reached",
        "credit_balance_too_low",
        "usage_limit_exceeded",
        "paygo_limit_exceeded",
        "authz_insufficient_balance",
        "insufficient_balance",
        "insufficientbalanceerror",
        "account balance not enough",
        "insufficient_funds",
        "insufficient_credit",
        "linkupinsufficientcrediterror",
        "run out of credit",
        "no_more_credits",
        "api_key_budget_exceeded",
        "team_budget_exceeded",
    }
)

EMBEDDED_TERMINAL_STATUSES = frozenset(
    {
        "FAILED",
        "ERROR",
        "CANCELLED",
        "TIMED_OUT",
    }
)


def sadw_obs_zero_cash_bin_gate_bps(
    b0: int,
    b1: int,
    b2: int,
    obs_persist_off_flag: int,
    http429_streak: int,
) -> int:
    """Pure-AST 11-bin (`0..10`) supermodular zero-cash admission gate in bps.

    Invariants (`co_names == ()`):
    - Rejects `bool` inputs (`x is True or x is False`) with `-35000`.
    - Rejects out-of-domain integers (`b0, b1, b2` outside `[0, 10]`,
      `obs_persist_off_flag` outside `[0, 1]`, `http429_streak` outside `[0, 100]`)
      with `-31000`.
    - Rejects `obs_persist_off_flag != 1` with `-29000`.
    - Rejects `b2 < 2` (Lock-80 20% headroom violated) with `-28000`.
    - Rejects `http429_streak >= 3` with `-27000`.
    - Admitted states (`b0, b1 in [0..10]`, `b2 in [2..10]`, `persist_off == 1`,
      `streak in {0, 1, 2}`) return `[340, 10000]` bps with mixed second differences
      `(+12, +10, +10)` bps across `(b0,b1)`, `(b1,b2)`, and `(b0,b2)`.
    """
    if (
        b0 is True
        or b0 is False
        or b1 is True
        or b1 is False
        or b2 is True
        or b2 is False
        or obs_persist_off_flag is True
        or obs_persist_off_flag is False
        or http429_streak is True
        or http429_streak is False
    ):
        return -35000
    if (
        b0 < 0
        or b0 > 10
        or b1 < 0
        or b1 > 10
        or b2 < 0
        or b2 > 10
        or obs_persist_off_flag < 0
        or obs_persist_off_flag > 1
        or http429_streak < 0
        or http429_streak > 100
    ):
        return -31000
    if obs_persist_off_flag != 1:
        return -29000
    if b2 < 2:
        return -28000
    if http429_streak >= 3:
        return -27000
    return (
        500
        + 210 * b0
        + 220 * b1
        + 200 * b2
        + 12 * b0 * b1
        + 10 * b1 * b2
        + 10 * b0 * b2
        - 280 * http429_streak
    )


def sadw_obs_zero_cash_gate_bps(
    offpeak_bps: int,
    zombie_free_bps: int,
    lock80_headroom_bps: int,
    obs_persist_off_flag: int,
    http429_streak: int,
) -> int:
    """Pure-AST `[0, 10000]` bps zero-cash gate using division-free decile binning."""
    if (
        offpeak_bps is True
        or offpeak_bps is False
        or zombie_free_bps is True
        or zombie_free_bps is False
        or lock80_headroom_bps is True
        or lock80_headroom_bps is False
        or obs_persist_off_flag is True
        or obs_persist_off_flag is False
        or http429_streak is True
        or http429_streak is False
    ):
        return -35000
    if (
        offpeak_bps < 0
        or offpeak_bps > 10000
        or zombie_free_bps < 0
        or zombie_free_bps > 10000
        or lock80_headroom_bps < 0
        or lock80_headroom_bps > 10000
        or obs_persist_off_flag < 0
        or obs_persist_off_flag > 1
        or http429_streak < 0
        or http429_streak > 100
    ):
        return -31000
    if obs_persist_off_flag != 1:
        return -29000
    if lock80_headroom_bps < 2000:
        return -28000
    if http429_streak >= 3:
        return -27000

    b0 = (
        10 if offpeak_bps >= 10000 else
        9 if offpeak_bps >= 9000 else
        8 if offpeak_bps >= 8000 else
        7 if offpeak_bps >= 7000 else
        6 if offpeak_bps >= 6000 else
        5 if offpeak_bps >= 5000 else
        4 if offpeak_bps >= 4000 else
        3 if offpeak_bps >= 3000 else
        2 if offpeak_bps >= 2000 else
        1 if offpeak_bps >= 1000 else 0
    )
    b1 = (
        10 if zombie_free_bps >= 10000 else
        9 if zombie_free_bps >= 9000 else
        8 if zombie_free_bps >= 8000 else
        7 if zombie_free_bps >= 7000 else
        6 if zombie_free_bps >= 6000 else
        5 if zombie_free_bps >= 5000 else
        4 if zombie_free_bps >= 4000 else
        3 if zombie_free_bps >= 3000 else
        2 if zombie_free_bps >= 2000 else
        1 if zombie_free_bps >= 1000 else 0
    )
    b2 = (
        10 if lock80_headroom_bps >= 10000 else
        9 if lock80_headroom_bps >= 9000 else
        8 if lock80_headroom_bps >= 8000 else
        7 if lock80_headroom_bps >= 7000 else
        6 if lock80_headroom_bps >= 6000 else
        5 if lock80_headroom_bps >= 5000 else
        4 if lock80_headroom_bps >= 4000 else
        3 if lock80_headroom_bps >= 3000 else 2
    )
    return (
        500
        + 210 * b0
        + 220 * b1
        + 200 * b2
        + 12 * b0 * b1
        + 10 * b1 * b2
        + 10 * b0 * b2
        - 280 * http429_streak
    )


def _require_strict_bool(val: Any, name: str) -> bool:
    if not isinstance(val, bool):
        raise TypeError(f"{name} must be a strict bool, got {val!r}")
    return val


def _require_strict_int(val: Any, name: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise TypeError(f"{name} must be a strict int (not bool), got {val!r}")
    return val


def _require_pos_int(val: Any, name: str) -> int:
    v = _require_strict_int(val, name)
    if v <= 0:
        raise ValueError(f"{name} must be > 0, got {v}")
    return v


def _require_nonneg_int(val: Any, name: str) -> int:
    v = _require_strict_int(val, name)
    if v < 0:
        raise ValueError(f"{name} must be >= 0, got {v}")
    return v


def is_deepseek_offpeak_utc(weekday_mon0: int, minute_of_day_utc: int) -> bool:
    """Return True when UTC timestamp falls in DeepSeek's 50% model-token off-peak schedule.

    Per live Dec 2026 DeepSeek API pricing (`api-docs.deepseek.com/quick_start/pricing/`),
    peak hours are `01:00-04:00 UTC` (`[60, 240)`) and `06:00-10:00 UTC` (`[360, 600)`)
    Monday-Friday (`weekday_mon0 in 0..4`). All other weekday hours and full weekends
    (`weekday_mon0 in {5, 6}`) are off-peak (`133 / 168` hours = `79.17%` of the week).
    Note: DeepSeek File Parsing & OCR (`0.2250 USD/1K pages`), ASR (`0.0580 USD/hr`), and
    TTS (`0.2250 USD/10K chars`) are flat-rate (`offpeak_eligible=False`).
    """
    wd = _require_strict_int(weekday_mon0, "weekday_mon0")
    mod = _require_strict_int(minute_of_day_utc, "minute_of_day_utc")
    if wd < 0 or wd > 6:
        raise ValueError(f"weekday_mon0 out of [0, 6]: {wd}")
    if mod < 0 or mod >= 1440:
        raise ValueError(f"minute_of_day_utc out of [0, 1439]: {mod}")
    if wd >= 5:
        return True
    in_peak_1 = 60 <= mod < 240
    in_peak_2 = 360 <= mod < 600
    return not (in_peak_1 or in_peak_2)


def is_window_offpeak_utc(
    minute_of_day_utc: int,
    start_minute_utc: int = 990,
    end_minute_utc: int = 30,
) -> bool:
    """Evaluate a generic (possibly midnight-wrapping) UTC off-peak window."""
    mod = _require_strict_int(minute_of_day_utc, "minute_of_day_utc")
    start = _require_strict_int(start_minute_utc, "start_minute_utc")
    end = _require_strict_int(end_minute_utc, "end_minute_utc")
    if mod < 0 or mod >= 1440 or start < 0 or start >= 1440 or end < 0 or end >= 1440:
        raise ValueError("UTC minute bounds must lie in [0, 1439]")
    if start == end:
        return True
    if start < end:
        return start <= mod < end
    return mod >= start or mod < end


def _has_billing_exhausted_token(err_obj: Any) -> bool:
    if isinstance(err_obj, str):
        low = err_obj.strip().lower()
        return any(tok in low for tok in BILLING_QUOTA_EXHAUSTED_TOKENS)
    if isinstance(err_obj, Mapping):
        for k in ("code", "name", "type", "message", "detail", "reason", "error_code"):
            sub = err_obj.get(k)
            if isinstance(sub, str):
                low = sub.strip().lower()
                if any(tok in low for tok in BILLING_QUOTA_EXHAUSTED_TOKENS):
                    return True
    return False


def classify_upstream_http_outcome(
    http_status: int,
    json_body: Optional[Mapping[str, Any]] = None,
) -> str:
    """Classify HTTP outcomes with envelope-safe embedded error & billing-cliff detection."""
    code = _require_strict_int(http_status, "http_status")
    if code in (402, 432, 433):
        return "PAYMENT_REQUIRED_402"
    if isinstance(json_body, Mapping):
        err_field = json_body.get("error")
        if _has_billing_exhausted_token(err_field) or _has_billing_exhausted_token(json_body):
            return "PAYMENT_REQUIRED_402"
    if code in (429, 434):
        return "RATE_LIMIT_429"
    if code >= 500:
        return "UPSTREAM_5XX"
    if code == 200 and isinstance(json_body, Mapping):
        err_val = json_body.get("error")
        if (
            err_val is not None
            and err_val is not False
            and err_val != ""
            and err_val != {}
            and err_val != []
        ):
            return "HTTP200_EMBEDDED_ERROR"
        errs_val = json_body.get("errors")
        if (
            isinstance(errs_val, Sequence)
            and not isinstance(errs_val, (str, bytes))
            and len(errs_val) > 0
        ):
            return "HTTP200_EMBEDDED_ERROR"
        st_val = json_body.get("status")
        if isinstance(st_val, str) and st_val.strip().upper() in EMBEDDED_TERMINAL_STATUSES:
            return "HTTP200_EMBEDDED_ERROR"
    if 200 <= code < 300:
        return "OK"
    return f"HTTP_{code}"


@dataclass(frozen=True)
class SlotLease:
    slot_id: int
    lease_epoch: int
    acquired_ms: int
    last_progress_ms: int


class SadwProviderArm:
    """Single provider concurrency + half-open cooldown + fail-closed 402 Whittle arm."""

    def __init__(
        self,
        provider_id: str,
        max_slots: int,
        zombie_ttl_ms: int,
        base_value_bps: int,
        offpeak_bonus_bps: int = 2500,
        hazard_penalty_weight_bps: int = 4500,
        alpha_prior: int = 1,
        beta_prior: int = 9,
        max_lifetime_ms: Optional[int] = None,
        offpeak_eligible: bool = True,
        cooldown_ms: int = 120000,
        max_cooldown_ms: int = 3600000,
        probe_lease_ttl_ms: int = 30000,
        baseten_draining: bool = False,
    ) -> None:
        if not isinstance(provider_id, str) or not provider_id.strip():
            raise ValueError("provider_id must be a non-empty str")
        self.provider_id = provider_id.strip()
        self.max_slots = _require_pos_int(max_slots, "max_slots")
        self.zombie_ttl_ms = _require_pos_int(zombie_ttl_ms, "zombie_ttl_ms")
        self.max_lifetime_ms = (
            _require_pos_int(max_lifetime_ms, "max_lifetime_ms")
            if max_lifetime_ms is not None
            else self.zombie_ttl_ms * 4
        )
        if self.max_lifetime_ms < self.zombie_ttl_ms:
            raise ValueError("max_lifetime_ms must be >= zombie_ttl_ms")
        self.base_value_bps = _require_nonneg_int(base_value_bps, "base_value_bps")
        self.offpeak_bonus_bps = _require_nonneg_int(offpeak_bonus_bps, "offpeak_bonus_bps")
        self.hazard_penalty_weight_bps = _require_nonneg_int(
            hazard_penalty_weight_bps, "hazard_penalty_weight_bps"
        )
        self.alpha_429 = _require_pos_int(alpha_prior, "alpha_prior")
        self.beta_ok = _require_pos_int(beta_prior, "beta_prior")
        self.offpeak_eligible = _require_strict_bool(offpeak_eligible, "offpeak_eligible")
        self.cooldown_ms = _require_pos_int(cooldown_ms, "cooldown_ms")
        self.max_cooldown_ms = _require_pos_int(max_cooldown_ms, "max_cooldown_ms")
        if self.max_cooldown_ms < self.cooldown_ms:
            raise ValueError("max_cooldown_ms must be >= cooldown_ms")
        self.probe_lease_ttl_ms = _require_pos_int(probe_lease_ttl_ms, "probe_lease_ttl_ms")
        self.baseten_draining = _require_strict_bool(baseten_draining, "baseten_draining")

        self._http429_streak: int = 0
        self._credit_exhausted: bool = False
        self._clock_ms: int = 0
        self._last_failure_ms: int = 0
        self._cooldown_until_ms: int = 0
        self._probe_in_flight: bool = False
        self._probe_epoch: Optional[int] = None
        self._probe_lease_until_ms: int = 0
        self._stale_probe_rejections: int = 0
        self._pre_probe_isolated_completions: int = 0
        self._used_topup_tx_ids: Set[str] = set()
        self.reaped_zombies_total: int = 0
        self.clock_skew_quarantines: int = 0
        self._epoch_counter: int = 0
        self._free_slot_ids: List[int] = list(range(self.max_slots - 1, -1, -1))
        self._leases: Dict[int, SlotLease] = {}

    @property
    def http429_streak(self) -> int:
        return self._http429_streak

    @property
    def credit_exhausted(self) -> bool:
        return self._credit_exhausted

    @property
    def cooldown_until_ms(self) -> int:
        return self._cooldown_until_ms

    @property
    def probe_in_flight(self) -> bool:
        return self._probe_in_flight

    @property
    def probe_epoch(self) -> Optional[int]:
        return self._probe_epoch

    @property
    def probe_lease_until_ms(self) -> int:
        return self._probe_lease_until_ms

    @property
    def stale_probe_rejections(self) -> int:
        return self._stale_probe_rejections

    @property
    def pre_probe_isolated_completions(self) -> int:
        return self._pre_probe_isolated_completions

    @property
    def active_slots(self) -> int:
        return len(self._leases)

    @property
    def available_slots(self) -> int:
        return self.max_slots - len(self._leases)

    @property
    def zombie_free_bps(self) -> int:
        return (self.available_slots * 10000) // self.max_slots

    @property
    def hazard_429_bps(self) -> int:
        return (self.alpha_429 * 10000) // (self.alpha_429 + self.beta_ok)

    def _advance_clock(self, now_ms: int) -> int:
        t = _require_nonneg_int(now_ms, "now_ms")
        if t > self._clock_ms:
            self._clock_ms = t
        return self._clock_ms

    def _compute_backoff_ms(self, streak: int, retry_after_ms: Optional[int] = None) -> int:
        exp_shift = max(0, min(streak - 3, 12))
        backoff = min(self.max_cooldown_ms, self.cooldown_ms * (1 << exp_shift))
        if retry_after_ms is not None:
            ra = _require_nonneg_int(retry_after_ms, "retry_after_ms")
            backoff = min(self.max_cooldown_ms, max(backoff, ra))
        return backoff

    def reconcile_probe_timeout(self, now_ms: int) -> bool:
        """Self-heal abandoned HALF_OPEN probe leases after `probe_lease_until_ms`."""
        now = self._advance_clock(now_ms)
        if self._probe_in_flight and now >= self._probe_lease_until_ms:
            self._probe_in_flight = False
            self._probe_epoch = None
            self._http429_streak += 1
            self._last_failure_ms = now
            self._cooldown_until_ms = now + self._compute_backoff_ms(self._http429_streak)
            return True
        return False

    def _begin_half_open_probe(self, now_ms: int) -> int:
        now = self._advance_clock(now_ms)
        self._epoch_counter += 1
        self._probe_in_flight = True
        self._probe_epoch = self._epoch_counter
        self._probe_lease_until_ms = now + self.probe_lease_ttl_ms
        return self._epoch_counter

    def reset_credit_quarantine(self, topup_tx_id: str, added_micro_usd: int) -> bool:
        """Clear HTTP 402 quarantine only upon verified non-replayed positive USD top-up."""
        if not isinstance(topup_tx_id, str) or not topup_tx_id.strip():
            raise ValueError("topup_tx_id must be a non-empty str")
        tx = topup_tx_id.strip()
        _require_pos_int(added_micro_usd, "added_micro_usd")
        if tx in self._used_topup_tx_ids:
            raise ValueError(f"Replay topup_tx_id rejected: {tx!r}")
        self._used_topup_tx_ids.add(tx)
        self._credit_exhausted = False
        self._probe_in_flight = False
        self._probe_epoch = None
        self._http429_streak = 0
        self._cooldown_until_ms = 0
        return True

    def acquire_slot(self, now_ms: int) -> Optional[Tuple[int, int]]:
        t = _require_nonneg_int(now_ms, "now_ms")
        if t > self._clock_ms:
            self._clock_ms = t
        if not self._free_slot_ids:
            return None
        slot_id = self._free_slot_ids.pop()
        self._epoch_counter += 1
        lease = SlotLease(
            slot_id=slot_id,
            lease_epoch=self._epoch_counter,
            acquired_ms=t,
            last_progress_ms=t,
        )
        self._leases[slot_id] = lease
        return (slot_id, lease.lease_epoch)

    def record_progress(
        self,
        token: Tuple[int, int],
        now_ms: int,
        semantic_units: int,
    ) -> bool:
        """Advance lease liveness iff `semantic_units > 0`; evict immediately on clock skew."""
        t = _require_nonneg_int(now_ms, "now_ms")
        units = _require_nonneg_int(semantic_units, "semantic_units")
        if units == 0:
            return False
        slot_id, epoch = token
        cur = self._leases.get(slot_id)
        if cur is None or cur.lease_epoch != epoch:
            return False
        if t < cur.last_progress_ms or t < cur.acquired_ms:
            del self._leases[slot_id]
            self._free_slot_ids.append(slot_id)
            self.clock_skew_quarantines += 1
            raise ValueError(f"Backward clock skew detected: {t} < {cur.last_progress_ms}")
        if t > self._clock_ms:
            self._clock_ms = t
        self._leases[slot_id] = SlotLease(
            slot_id=slot_id,
            lease_epoch=epoch,
            acquired_ms=cur.acquired_ms,
            last_progress_ms=t,
        )
        return True

    def reap_zombies(self, now_ms: int) -> List[Tuple[int, int]]:
        """Reclaim leases exceeding `zombie_ttl_ms`, `max_lifetime_ms`, or clock-skew."""
        t = _require_nonneg_int(now_ms, "now_ms")
        reaped: List[Tuple[int, int]] = []
        for slot_id, cur in list(self._leases.items()):
            if t < cur.last_progress_ms or t < cur.acquired_ms:
                self.clock_skew_quarantines += 1
                del self._leases[slot_id]
                self._free_slot_ids.append(slot_id)
                self.reaped_zombies_total += 1
                reaped.append((slot_id, cur.lease_epoch))
                continue
            idle_ms = t - cur.last_progress_ms
            life_ms = t - cur.acquired_ms
            if idle_ms >= self.zombie_ttl_ms or life_ms >= self.max_lifetime_ms:
                del self._leases[slot_id]
                self._free_slot_ids.append(slot_id)
                self.reaped_zombies_total += 1
                reaped.append((slot_id, cur.lease_epoch))
        return reaped

    def release_slot(self, token: Tuple[int, int]) -> bool:
        """Epoch-fenced compare-and-swap release preventing double-free inflation."""
        if not isinstance(token, tuple) or len(token) != 2:
            raise TypeError("token must be a (slot_id, lease_epoch) tuple")
        slot_id = _require_nonneg_int(token[0], "slot_id")
        epoch = _require_pos_int(token[1], "lease_epoch")
        cur = self._leases.get(slot_id)
        if cur is None or cur.lease_epoch != epoch:
            return False
        del self._leases[slot_id]
        self._free_slot_ids.append(slot_id)
        return True

    def observe_outcome(
        self,
        dispatched: bool,
        http_status: int = 200,
        json_body: Optional[Mapping[str, Any]] = None,
        now_ms: Optional[int] = None,
        probe_epoch: Optional[int] = None,
        retry_after_ms: Optional[int] = None,
    ) -> str:
        """Right-censored Beta-Bernoulli + fail-closed 402/200-err/5xx + fenced probe update."""
        _require_strict_bool(dispatched, "dispatched")
        eff_now = self._advance_clock(now_ms) if now_ms is not None else self._clock_ms
        if not dispatched:
            return "CENSORED_IDLE"

        if probe_epoch is not None:
            pe = _require_pos_int(probe_epoch, "probe_epoch")
            if not self._probe_in_flight or pe != self._probe_epoch:
                self._stale_probe_rejections += 1
                return "STALE_PROBE_EPOCH"

        verdict = classify_upstream_http_outcome(http_status, json_body)

        if self._probe_in_flight and probe_epoch is None:
            if verdict == "PAYMENT_REQUIRED_402":
                self._probe_in_flight = False
                self._probe_epoch = None
                self._credit_exhausted = True
                self.alpha_429 += 1
                self._http429_streak += 1
                self._last_failure_ms = eff_now
                return "PAYMENT_REQUIRED_402"
            if self._credit_exhausted:
                return "QUARANTINED_402"
            if verdict in ("RATE_LIMIT_429", "HTTP200_EMBEDDED_ERROR", "UPSTREAM_5XX"):
                self.alpha_429 += 1
            elif verdict == "OK":
                self.beta_ok += 1
            self._pre_probe_isolated_completions += 1
            return "PRE_PROBE_COMPLETION_ISOLATED"

        if self._probe_in_flight:
            self._probe_in_flight = False
            self._probe_epoch = None
        if self._credit_exhausted:
            if verdict == "PAYMENT_REQUIRED_402":
                return "PAYMENT_REQUIRED_402"
            return "QUARANTINED_402"

        if verdict == "PAYMENT_REQUIRED_402":
            self._credit_exhausted = True
            self.alpha_429 += 1
            self._http429_streak += 1
            self._last_failure_ms = eff_now
            return verdict

        if verdict in ("RATE_LIMIT_429", "HTTP200_EMBEDDED_ERROR", "UPSTREAM_5XX"):
            self.alpha_429 += 1
            self._http429_streak += 1
            self._last_failure_ms = eff_now
            if self._http429_streak >= 3:
                self._cooldown_until_ms = eff_now + self._compute_backoff_ms(
                    self._http429_streak, retry_after_ms
                )
            return verdict

        if verdict == "OK":
            self.beta_ok += 1
            self._http429_streak = 0
            self._cooldown_until_ms = 0
            return "OK"

        return verdict

    def whittle_index_bps(
        self,
        is_offpeak: bool,
        lock80_headroom_bps: int,
        obs_persist_off_flag: int,
        now_ms: Optional[int] = None,
        is_canary_probe: bool = False,
    ) -> int:
        _require_strict_bool(is_offpeak, "is_offpeak")
        _require_strict_bool(is_canary_probe, "is_canary_probe")
        if now_ms is not None:
            self.reconcile_probe_timeout(now_ms)

        if self._credit_exhausted:
            return -30000
        if self._probe_in_flight:
            return -27500
        if is_canary_probe and self.baseten_draining:
            return -25000

        eff_streak = self._http429_streak
        if eff_streak >= 3 and now_ms is not None and self._clock_ms >= self._cooldown_until_ms:
            eff_streak = 2

        eff_offpeak = bool(is_offpeak and self.offpeak_eligible)
        offpeak_bps = 10000 if eff_offpeak else 2000
        gate_score = sadw_obs_zero_cash_gate_bps(
            offpeak_bps=offpeak_bps,
            zombie_free_bps=self.zombie_free_bps,
            lock80_headroom_bps=lock80_headroom_bps,
            obs_persist_off_flag=obs_persist_off_flag,
            http429_streak=min(eff_streak, 100),
        )
        if gate_score < 0:
            return gate_score
        if self.available_slots <= 0:
            return -26000
        bonus = self.offpeak_bonus_bps if eff_offpeak else 0
        hazard_cost = (self.hazard_429_bps * self.hazard_penalty_weight_bps) // 10000
        return self.base_value_bps + bonus + gate_score - hazard_cost


class SadwZombieOffPeakRouter:
    """Multi-arm SADW-v2 router with zombie reaping and atomic single-flight half-open probes."""

    def __init__(self, arms: Sequence[SadwProviderArm]) -> None:
        if not arms:
            raise ValueError("arms must be non-empty")
        self.arms: Dict[str, SadwProviderArm] = {}
        for arm in arms:
            if not isinstance(arm, SadwProviderArm):
                raise TypeError("each arm must be SadwProviderArm")
            if arm.provider_id in self.arms:
                raise ValueError(f"duplicate provider_id: {arm.provider_id}")
            self.arms[arm.provider_id] = arm

    def select_arm(
        self,
        now_ms: int,
        weekday_mon0: int,
        minute_of_day_utc: int,
        lock80_headroom_bps: int,
        obs_persist_off_flag: int,
        is_canary_probe: bool = False,
    ) -> Tuple[Optional[str], Dict[str, int]]:
        t = _require_nonneg_int(now_ms, "now_ms")
        _require_strict_bool(is_canary_probe, "is_canary_probe")
        offpeak = is_deepseek_offpeak_utc(weekday_mon0, minute_of_day_utc)
        scores: Dict[str, int] = {}
        best_id: Optional[str] = None
        best_score: int = -10**9
        for pid, arm in self.arms.items():
            arm.reap_zombies(t)
            idx = arm.whittle_index_bps(
                is_offpeak=offpeak,
                lock80_headroom_bps=lock80_headroom_bps,
                obs_persist_off_flag=obs_persist_off_flag,
                now_ms=t,
                is_canary_probe=is_canary_probe,
            )
            scores[pid] = idx
            if idx > 0 and idx > best_score:
                best_score = idx
                best_id = pid
        if best_id is not None:
            chosen = self.arms[best_id]
            if chosen.http429_streak >= 3 and t >= chosen.cooldown_until_ms:
                chosen._begin_half_open_probe(t)
        return best_id, scores


def baseten_scaledown_tail_replica_seconds(
    initial_replicas: int,
    scale_down_delay_s: int = 900,
    max_scale_down_rate_pct: int = 50,
    min_replicas: int = 0,
) -> int:
    """Compute exact idle replica-seconds burned during Baseten autoscaler drain.

    Per `docs.baseten.co/deployment/autoscaling/overview`, scale-down waits
    `scale_down_delay_s` (`900s` default) per step and removes at most
    `max_scale_down_rate_pct` (`1..50%`, integer division `(R * pct) // 100` with
    floor progress `max(1, ...)` preventing Zeno lock and IEEE-754 float errors).
    """
    r0 = _require_nonneg_int(initial_replicas, "initial_replicas")
    delay = _require_nonneg_int(scale_down_delay_s, "scale_down_delay_s")
    pct = _require_strict_int(max_scale_down_rate_pct, "max_scale_down_rate_pct")
    floor_rep = _require_nonneg_int(min_replicas, "min_replicas")
    if pct < 1 or pct > 100:
        raise ValueError(f"max_scale_down_rate_pct must lie in [1, 100], got {pct}")
    if floor_rep > r0:
        raise ValueError(f"min_replicas ({floor_rep}) cannot exceed initial_replicas ({r0})")
    if r0 == floor_rep or delay == 0:
        return 0

    cur = r0
    total_replica_s = 0
    while cur > floor_rep:
        total_replica_s += cur * delay
        removed = min(cur - floor_rep, max(1, (cur * pct) // 100))
        cur -= removed
    return total_replica_s


def runpod_submission_ttl_window_ms(
    job_ttl_ms: int,
    queue_wait_ms: int,
    required_exec_ms: int,
) -> Dict[str, Any]:
    """Evaluate RunPod Serverless submission-anchored TTL truncation safety.

    Per `docs.runpod.io/serverless/endpoints/endpoint-configurations`, the job `ttl`
    timer starts at submission (not execution). When `queue_wait_ms + required_exec_ms > job_ttl_ms`,
    the worker is terminated mid-execution while still billing GPU execution seconds.
    """
    ttl = _require_pos_int(job_ttl_ms, "job_ttl_ms")
    qwait = _require_nonneg_int(queue_wait_ms, "queue_wait_ms")
    req_exec = _require_pos_int(required_exec_ms, "required_exec_ms")
    remaining_ms = max(0, ttl - qwait)
    slack_ms = ttl - qwait - req_exec
    can_dispatch = (qwait + req_exec) <= ttl
    return {
        "remaining_exec_window_ms": remaining_ms,
        "slack_ms": slack_ms,
        "can_dispatch": can_dispatch,
        "truncated": not can_dispatch,
    }


def elevenlabs_burst_call_cost_micro_usd(
    active_calls: int,
    sub_limit: int,
    duration_minutes: int,
    standard_rate_micro_usd: int = 80000,
    enterprise_uncapped: bool = False,
) -> Dict[str, Any]:
    """Compute exact ElevenLabs Conversational AI burst concurrency cap & micro-USD cost.

    Per `elevenlabs.io/docs/eleven-agents/guides/burst-pricing`, non-enterprise plans
    cap burst concurrency at `min(3 * sub_limit, 300)` and bill calls above `sub_limit`
    at `2x` the standard per-minute rate (`160,000` vs `80,000` micro-USD/min) with
    deprioritized speech processing.
    """
    active = _require_nonneg_int(active_calls, "active_calls")
    limit = _require_pos_int(sub_limit, "sub_limit")
    mins = _require_nonneg_int(duration_minutes, "duration_minutes")
    rate = _require_nonneg_int(standard_rate_micro_usd, "standard_rate_micro_usd")
    ent = _require_strict_bool(enterprise_uncapped, "enterprise_uncapped")

    burst_cap = (3 * limit) if ent else min(3 * limit, 300)
    admitted = min(active, burst_cap)
    rejected = max(0, active - burst_cap)
    standard_calls = min(admitted, limit)
    burst_calls = max(0, admitted - limit)
    normalized_units = standard_calls + 2 * burst_calls
    total_micro_usd = normalized_units * mins * rate
    return {
        "burst_cap": burst_cap,
        "admitted_calls": admitted,
        "rejected_calls": rejected,
        "standard_calls": standard_calls,
        "burst_calls": burst_calls,
        "normalized_call_units": normalized_units,
        "total_cost_micro_usd": total_micro_usd,
    }


def _parse_toml_scalar(raw_val: str) -> Any:
    val = raw_val.strip()
    if not val:
        raise ValueError("Empty TOML value")
    if val.startswith('"') and val.endswith('"') and len(val) >= 2:
        return val[1:-1]
    if val.startswith("'") and val.endswith("'") and len(val) >= 2:
        return val[1:-1]
    if val.startswith("[") and val.endswith("]"):
        inner = val[1:-1].strip()
        if not inner:
            return []
        parts = [p.strip() for p in inner.split(",") if p.strip()]
        return [_parse_toml_scalar(p) for p in parts]
    low = val.lower()
    if low == "true":
        return True
    if low == "false":
        return False
    if low in ("nan", "+nan", "-nan"):
        return float("nan")
    if low in ("inf", "+inf"):
        return float("inf")
    if low == "-inf":
        return float("-inf")
    if "." in val or "e" in low:
        return float(val)
    return int(val)


def parse_wrangler_toml_subset(toml_text: str) -> Dict[str, Any]:
    """Parse Wrangler TOML configuration using stdlib `tomllib` or strict Python 3.10 fallback."""
    if not isinstance(toml_text, str):
        raise TypeError("toml_text must be str")
    try:
        import tomllib  # type: ignore[import-not-found]
        return tomllib.loads(toml_text)
    except ImportError:
        pass

    root: Dict[str, Any] = {}
    current_target: Dict[str, Any] = root
    for raw_line in toml_text.splitlines():
        in_quotes = False
        quote_char = ""
        clean_chars: List[str] = []
        for ch in raw_line:
            if ch in ('"', "'"):
                if not in_quotes:
                    in_quotes = True
                    quote_char = ch
                elif quote_char == ch:
                    in_quotes = False
            if ch == "#" and not in_quotes:
                break
            clean_chars.append(ch)
        line = "".join(clean_chars).strip()
        if not line:
            continue
        if line.startswith("[[") and line.endswith("]]"):
            path_parts = [p.strip() for p in line[2:-2].strip().split(".") if p.strip()]
            cursor = root
            for part in path_parts[:-1]:
                nxt = cursor.setdefault(part, {})
                if not isinstance(nxt, dict):
                    raise ValueError(f"Expected dict at {part}")
                cursor = nxt
            arr = cursor.setdefault(path_parts[-1], [])
            if not isinstance(arr, list):
                raise ValueError(f"Expected array-of-tables at {path_parts[-1]}")
            item: Dict[str, Any] = {}
            arr.append(item)
            current_target = item
            continue
        if line.startswith("[") and line.endswith("]"):
            path_parts = [p.strip() for p in line[1:-1].strip().split(".") if p.strip()]
            cursor = root
            for part in path_parts:
                nxt = cursor.setdefault(part, {})
                if not isinstance(nxt, dict):
                    raise ValueError(f"Expected table dict at {part}")
                cursor = nxt
            current_target = cursor
            continue
        if "=" not in line:
            raise ValueError(f"Malformed TOML assignment: {line!r}")
        key, raw_v = line.split("=", 1)
        current_target[key.strip()] = _parse_toml_scalar(raw_v)
    return root


class CloudflareObservabilityGuard:
    """Cloudflare Dec 1, 2026 `persist = false` + `32 GiB` (`32,768 MiB`) Lock-80 controller."""

    @staticmethod
    def recommended_sampling_rate_bps(
        used_mib: int,
        obs_persist_off_flag: int = 1,
    ) -> int:
        used = _require_nonneg_int(used_mib, "used_mib")
        flag = _require_strict_int(obs_persist_off_flag, "obs_persist_off_flag")
        if flag != 1:
            return 0
        if used >= CF_HARD_STOP_MIB:
            return 0
        if used >= CF_LOCK80_BUDGET_MIB:
            return 100
        if used >= CF_HALF_BUDGET_MIB:
            return 250
        return 1000

    @staticmethod
    def lock80_headroom_bps(used_mib: int) -> int:
        used = _require_nonneg_int(used_mib, "used_mib")
        if used >= CF_MONTHLY_BUDGET_MIB:
            return 0
        return ((CF_MONTHLY_BUDGET_MIB - used) * 10000) // CF_MONTHLY_BUDGET_MIB

    @classmethod
    def audit_wrangler_toml(
        cls,
        toml_text: str,
        has_redirected_deploy_config: bool = False,
    ) -> Dict[str, Any]:
        violations: List[str] = []
        if has_redirected_deploy_config:
            violations.append("REDIRECTED_DEPLOY_CONFIG_BYPASS:.wrangler/deploy/config.json")
        cfg = parse_wrangler_toml_subset(toml_text)

        def check_rate(val: Any, path: str) -> None:
            if val is None:
                return
            if isinstance(val, bool) or not isinstance(val, (int, float)):
                violations.append(f"INVALID_SAMPLING_RATE_TYPE:{path}")
                return
            fval = float(val)
            if not math.isfinite(fval) or fval < 0.0 or fval > 1.0:
                violations.append(f"INVALID_SAMPLING_RATE_RANGE:{path}")

        def check_scope(obs: Any, scope: str, is_root: bool) -> None:
            if obs is None:
                if is_root:
                    violations.append(f"IMPLICIT_DEFAULT_PERSIST:{scope}.observability_omitted")
                return
            if not isinstance(obs, dict):
                violations.append(f"INVALID_OBSERVABILITY_BLOCK:{scope}.observability")
                return
            for bad_root_key in ("persist", "destinations", "invocation_logs"):
                if bad_root_key in obs:
                    violations.append(f"SCHEMA_INVALID_ROOT_KEY:{scope}.observability.{bad_root_key}")
            check_rate(obs.get("head_sampling_rate"), f"{scope}.observability.head_sampling_rate")
            top_en = obs.get("enabled")
            if top_en is not None and not isinstance(top_en, bool):
                violations.append(f"INVALID_BOOL:{scope}.observability.enabled")

            issues = obs.get("issues")
            if isinstance(issues, dict) and issues.get("enabled") is True:
                violations.append(f"ISSUES_METERED_POOL_LEAK:{scope}.observability.issues.enabled")

            logs = obs.get("logs")
            logs_en = (
                logs.get("enabled")
                if isinstance(logs, dict) and "enabled" in logs
                else (top_en if isinstance(top_en, bool) else True)
            )
            if not isinstance(logs_en, bool):
                violations.append(f"INVALID_BOOL:{scope}.observability.logs.enabled")
            else:
                if isinstance(logs, dict):
                    check_rate(
                        logs.get("head_sampling_rate"),
                        f"{scope}.observability.logs.head_sampling_rate",
                    )
                if logs_en:
                    if not isinstance(logs, dict):
                        violations.append(f"LOGS_PERSIST_DEFAULT_TRUE:{scope}.observability.logs_missing")
                    else:
                        if logs.get("persist") is not False:
                            violations.append(
                                f"LOGS_PERSIST_NOT_FALSE:{scope}.observability.logs.persist"
                            )
                        dests = logs.get("destinations")
                        if logs.get("persist") is False and (
                            not isinstance(dests, list) or len(dests) == 0
                        ):
                            violations.append(
                                f"LOGS_EMPTY_DESTINATIONS:{scope}.observability.logs.destinations"
                            )

            traces = obs.get("traces")
            if traces is None:
                if top_en is True:
                    violations.append(f"TRACES_OMITTED_UNDER_ENABLED_TRUE:{scope}.observability.traces")
            elif not isinstance(traces, dict):
                violations.append(f"INVALID_TRACES_BLOCK:{scope}.observability.traces")
            else:
                check_rate(
                    traces.get("head_sampling_rate"),
                    f"{scope}.observability.traces.head_sampling_rate",
                )
                t_en = traces.get("enabled", False)
                if not isinstance(t_en, bool):
                    violations.append(f"INVALID_BOOL:{scope}.observability.traces.enabled")
                elif t_en:
                    if traces.get("persist") is not False:
                        violations.append(
                            f"TRACES_PERSIST_NOT_FALSE:{scope}.observability.traces.persist"
                        )
                    t_dests = traces.get("destinations")
                    if traces.get("persist") is False and (
                        not isinstance(t_dests, list) or len(t_dests) == 0
                    ):
                        violations.append(
                            f"TRACES_EMPTY_DESTINATIONS:{scope}.observability.traces.destinations"
                        )

        check_scope(cfg.get("observability"), "root", is_root=True)
        if cfg.get("logpush") is True:
            violations.append("LOGPUSH_METERED_SIDEDOOR:root.logpush")
        previews = cfg.get("previews")
        if isinstance(previews, dict) and "observability" in previews:
            check_scope(previews.get("observability"), "previews", is_root=False)
        for idx, container in enumerate(cfg.get("containers", [])):
            if isinstance(container, dict):
                c_obs = container.get("observability")
                if isinstance(c_obs, dict) and (
                    c_obs.get("enabled") is True
                    or (isinstance(c_obs.get("logs"), dict) and c_obs["logs"].get("enabled") is True)
                ):
                    violations.append(f"CONTAINER_LOGS_NO_PERSIST_FALSE:containers[{idx}]")
        envs = cfg.get("env")
        if isinstance(envs, dict):
            for env_name, env_cfg in envs.items():
                if isinstance(env_cfg, dict):
                    if env_cfg.get("logpush") is True:
                        violations.append(f"LOGPUSH_METERED_SIDEDOOR:env.{env_name}.logpush")
                    if "observability" in env_cfg:
                        check_scope(env_cfg.get("observability"), f"env.{env_name}", is_root=False)

        compliant = len(violations) == 0
        return {
            "compliant": compliant,
            "obs_persist_off_flag": 1 if compliant else 0,
            "violations": violations,
        }

    @classmethod
    def render_safe_observability_toml(
        cls,
        head_sampling_rate_bps: int = 1000,
        log_destination: str = "otel-logs-sink",
    ) -> str:
        bps = _require_nonneg_int(head_sampling_rate_bps, "head_sampling_rate_bps")
        if bps > 10000:
            raise ValueError("head_sampling_rate_bps must be <= 10000")
        if not isinstance(log_destination, str) or not log_destination.strip():
            raise ValueError("log_destination must be non-empty str")
        rate_str = f"{bps / 10000:.4f}".rstrip("0").rstrip(".")
        if "." not in rate_str:
            rate_str += ".0"
        return (
            "[observability]\n"
            "enabled = true\n"
            f"head_sampling_rate = {rate_str}\n\n"
            "[observability.logs]\n"
            "enabled = true\n"
            f"head_sampling_rate = {rate_str}\n"
            "invocation_logs = false\n"
            "persist = false\n"
            f'destinations = ["{log_destination.strip()}"]\n\n'
            "[observability.traces]\n"
            "enabled = false\n"
            "head_sampling_rate = 0.0\n"
            "persist = false\n"
        )


def run_sadw_crn_ablation(
    seeds: int = 60,
    steps: int = 120,
    target_jobs: int = 95,
) -> Dict[str, Dict[str, float]]:
    """Deterministic CRN fixed-workload simulation across 3 slot/Whittle policies.

    CX-1 clean: zero external mutation of `arm.http429_streak`; cooldown recovery
    operates strictly via `SadwProviderArm` internal `cooldown_ms` and `now_ms`.
    """
    n_seeds = _require_pos_int(seeds, "seeds")
    n_steps = _require_pos_int(steps, "steps")
    q_target = _require_pos_int(target_jobs, "target_jobs")
    policies = ("static_no_reaper", "premature_ttl_60s", "sadw_v1_fenced_180s")
    totals: Dict[str, Dict[str, float]] = {
        p: {
            "mean_cost_usd": 0.0,
            "completed_offpeak": 0.0,
            "peak_spillover": 0.0,
            "http429": 0.0,
            "reaped": 0.0,
            "overflow_steps": 0.0,
        }
        for p in policies
    }
    for s in range(n_seeds):
        for pol in policies:
            rng = random.Random(20261201 + s * 104729)
            ttl = (
                999999999
                if pol == "static_no_reaper"
                else (60000 if pol == "premature_ttl_60s" else 180000)
            )
            arm = SadwProviderArm(
                provider_id="deepseek-v4.1-flash-vision",
                max_slots=15,
                zombie_ttl_ms=ttl,
                base_value_bps=5000,
                offpeak_eligible=True,
                cooldown_ms=60000,
            )
            in_flight: List[Tuple[Tuple[int, int], int, bool]] = []
            phantom_server_slots = 0
            completed = 0
            cost = 0.0
            c429 = 0
            overflow = 0
            for step in range(n_steps):
                now_ms = step * 60000
                reaped = arm.reap_zombies(now_ms)
                reaped_set = set(reaped)
                still_running: List[Tuple[Tuple[int, int], int, bool]] = []
                for tok, end_ms, is_zombie in in_flight:
                    if tok in reaped_set:
                        if not is_zombie and end_ms > now_ms:
                            phantom_server_slots += 1
                            cost += 0.40
                        continue
                    if now_ms >= end_ms:
                        if not is_zombie:
                            arm.release_slot(tok)
                            completed += 1
                            cost += 0.40
                        else:
                            still_running.append((tok, end_ms, True))
                    else:
                        still_running.append((tok, end_ms, is_zombie))
                in_flight = still_running
                if phantom_server_slots > 0:
                    phantom_server_slots = max(0, phantom_server_slots - 2)

                is_boundary = (step < 18) or (step >= n_steps - 18)
                p429 = 0.38 if is_boundary else 0.04

                for _attempt in range(3):
                    if completed + len(in_flight) >= q_target:
                        break
                    idx = arm.whittle_index_bps(
                        is_offpeak=True,
                        lock80_headroom_bps=8000,
                        obs_persist_off_flag=1,
                        now_ms=now_ms,
                    )
                    should_dispatch = (pol != "sadw_v1_fenced_180s") or (
                        idx > 0 and not (is_boundary and arm.http429_streak >= 2)
                    )
                    if should_dispatch and arm.available_slots > 0:
                        is_zombie_leak = rng.random() < 0.075
                        is_heavy_120s = rng.random() < 0.40
                        if arm.active_slots + phantom_server_slots >= 15 or rng.random() < p429:
                            c429 += 1
                            cost += 0.09
                            arm.observe_outcome(True, 429, now_ms=now_ms)
                        else:
                            tok_opt = arm.acquire_slot(now_ms)
                            if tok_opt is not None:
                                dur_ms = 120000 if is_heavy_120s else 60000
                                in_flight.append((tok_opt, now_ms + dur_ms, is_zombie_leak))
                                arm.observe_outcome(True, 200, now_ms=now_ms)
                    else:
                        arm.observe_outcome(False, now_ms=now_ms)
                        break

                if arm.available_slots + arm.active_slots > 15:
                    overflow += 1

            for tok, _end_ms, is_zombie in in_flight:
                if not is_zombie and completed < q_target:
                    arm.release_slot(tok)
                    completed += 1
                    cost += 0.40
            spillover = max(0, q_target - completed)
            cost += spillover * 0.80

            totals[pol]["mean_cost_usd"] += round(cost / n_seeds, 6)
            totals[pol]["completed_offpeak"] += completed / n_seeds
            totals[pol]["peak_spillover"] += spillover / n_seeds
            totals[pol]["http429"] += c429 / n_seeds
            totals[pol]["reaped"] += arm.reaped_zombies_total / n_seeds
            totals[pol]["overflow_steps"] += overflow / n_seeds
    return {
        k: {m_k: round(m_v, 4) for m_k, m_v in v.items()}
        for k, v in totals.items()
    }


def run_sadw_v2_multimode_crn_ablation(
    seeds: int = 80,
    steps: int = 160,
) -> Dict[str, Dict[str, float]]:
    """Compare unpatched SADW-v1 flaws against hardened SADW-v2 across a 4-provider Dec 2026 pool.

    Pool arms (exact Dec 2, 2026 primary pricing):
    - `deepseek_v41_flash` (`offpeak_eligible=True`): `0.0018 USD` off-peak / `0.0036 USD` peak per job,
      transient 429 burst during steps `[10, 15]`.
    - `mistral_free_402` (`offpeak_eligible=False`): `0.0000 USD` API tier returning `HTTP 402` (`0.0150 USD`
      wasted retry/fallback penalty if repeatedly polled).
    - `ocr_gateway_200err` (`offpeak_eligible=False`): returns `HTTP 200 {"error": "gateway_timeout"}` (`70%`)
      wasting `0.0120 USD` orchestration overhead.
    - `deepseek_ocr_flat` (`offpeak_eligible=False`): flat `0.00225 USD` (`10` pages at `0.2250 USD/1K`),
      no off-peak discount (`98%` reliable backup).
    """
    n_seeds = _require_pos_int(seeds, "seeds")
    n_steps = _require_pos_int(steps, "steps")
    modes = ("sadw_v1_unpatched", "sadw_v2_guarded")
    agg: Dict[str, Dict[str, float]] = {
        m_name: {
            "mean_successes": 0.0,
            "mean_cost_usd": 0.0,
            "mean_wasted_402_calls": 0.0,
            "mean_wasted_200err_calls": 0.0,
            "mean_flash_recoveries": 0.0,
        }
        for m_name in modes
    }

    for s in range(n_seeds):
        draws: List[Tuple[float, float]] = []
        rng = random.Random(20261202 + s * 99991)
        for _ in range(n_steps):
            draws.append((rng.random(), rng.random()))

        for mode in modes:
            if mode == "sadw_v1_unpatched":
                # Simulate SADW-v1 failure modes: no 402 quarantine, no 200-err penalty, no cooldown recovery
                v1_streaks = {"flash": 0, "m402": 0, "g200": 0, "ocr_flat": 0}
                v1_base = {"flash": 9200, "m402": 8900, "g200": 8600, "ocr_flat": 7800}
                succ = 0
                cost = 0.0
                w402 = 0
                w200 = 0
                f_rec = 0
                for step in range(n_steps):
                    u1, _u2 = draws[step]
                    best_k = None
                    best_sc = -10**9
                    for k_arm, base_sc in v1_base.items():
                        sc = -27000 if v1_streaks[k_arm] >= 3 else base_sc - 280 * v1_streaks[k_arm]
                        if sc > best_sc:
                            best_sc = sc
                            best_k = k_arm
                    if best_k == "flash":
                        if 10 <= step <= 15 or (step > 30 and u1 < 0.04):
                            v1_streaks["flash"] += 1
                            cost += 0.0025
                        else:
                            v1_streaks["flash"] = 0
                            succ += 1
                            if step > 15:
                                f_rec += 1
                            cost += 0.0018
                    elif best_k == "m402":
                        # v1 ignores HTTP 402 completely -> blackholes into m402 forever
                        w402 += 1
                        cost += 0.0150
                    elif best_k == "g200":
                        if u1 < 0.70:
                            w200 += 1
                            cost += 0.0120
                        else:
                            succ += 1
                            cost += 0.0040
                    elif best_k == "ocr_flat":
                        succ += 1
                        cost += 0.00225
            else:
                a_flash = SadwProviderArm(
                    "flash", max_slots=15, zombie_ttl_ms=180000, base_value_bps=5400,
                    offpeak_bonus_bps=2200, offpeak_eligible=True, cooldown_ms=60000,
                )
                a_m402 = SadwProviderArm(
                    "m402", max_slots=15, zombie_ttl_ms=180000, base_value_bps=6800,
                    offpeak_eligible=False, cooldown_ms=60000,
                )
                a_g200 = SadwProviderArm(
                    "g200", max_slots=15, zombie_ttl_ms=180000, base_value_bps=6500,
                    offpeak_eligible=False, cooldown_ms=60000,
                )
                a_ocr = SadwProviderArm(
                    "ocr_flat", max_slots=15, zombie_ttl_ms=180000, base_value_bps=6100,
                    offpeak_eligible=False, cooldown_ms=60000,
                )
                router = SadwZombieOffPeakRouter([a_flash, a_m402, a_g200, a_ocr])
                succ = 0
                cost = 0.0
                w402 = 0
                w200 = 0
                f_rec = 0
                for step in range(n_steps):
                    now_ms = step * 15000
                    u1, _u2 = draws[step]
                    wd = (step // 48) % 7
                    mod_utc = (step * 15) % 1440
                    is_op = is_deepseek_offpeak_utc(wd, mod_utc)
                    chosen_id, _ = router.select_arm(now_ms, wd, mod_utc, 8000, 1)
                    if chosen_id is None:
                        continue
                    arm_obj = router.arms[chosen_id]
                    p_ep = arm_obj.probe_epoch
                    if chosen_id == "flash":
                        if 10 <= step <= 15 or (step > 30 and u1 < 0.04):
                            arm_obj.observe_outcome(True, 429, now_ms=now_ms, probe_epoch=p_ep)
                            cost += 0.0025
                        else:
                            arm_obj.observe_outcome(True, 200, now_ms=now_ms, probe_epoch=p_ep)
                            succ += 1
                            if step > 15:
                                f_rec += 1
                            cost += 0.0018 if is_op else 0.0036
                    elif chosen_id == "m402":
                        arm_obj.observe_outcome(True, 402, now_ms=now_ms, probe_epoch=p_ep)
                        w402 += 1
                        cost += 0.0150
                    elif chosen_id == "g200":
                        if u1 < 0.70:
                            arm_obj.observe_outcome(
                                True, 200, {"error": {"code": "gateway_timeout"}},
                                now_ms=now_ms, probe_epoch=p_ep,
                            )
                            w200 += 1
                            cost += 0.0120
                        else:
                            arm_obj.observe_outcome(True, 200, now_ms=now_ms, probe_epoch=p_ep)
                            succ += 1
                            cost += 0.0040
                    elif chosen_id == "ocr_flat":
                        if u1 < 0.02:
                            arm_obj.observe_outcome(True, 503, now_ms=now_ms, probe_epoch=p_ep)
                            cost += 0.0025
                        else:
                            arm_obj.observe_outcome(True, 200, now_ms=now_ms, probe_epoch=p_ep)
                            succ += 1
                            cost += 0.00225

            agg[mode]["mean_successes"] += succ / n_seeds
            agg[mode]["mean_cost_usd"] += cost / n_seeds
            agg[mode]["mean_wasted_402_calls"] += w402 / n_seeds
            agg[mode]["mean_wasted_200err_calls"] += w200 / n_seeds
            agg[mode]["mean_flash_recoveries"] += f_rec / n_seeds

    return {
        m_k: {k: round(v, 4) for k, v in m_v.items()}
        for m_k, m_v in agg.items()
    }
