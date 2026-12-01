# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""SADW-v1 Zombie-Slot & Off-Peak Whittle Quota Guard + Cloudflare Dec 1 Observability Shield.

Implements:
1. Pure-AST zero-cash basis-points gates (`sadw_obs_zero_cash_bin_gate_bps` and
   `sadw_obs_zero_cash_gate_bps`) with `co_names == ()`, zero calls, zero attributes,
   zero subscripts, zero loops, and zero division/modulo operators.
2. `SadwZombieOffPeakRouter` extending discrete Whittle index scheduling with
   epoch-fenced `(slot_id, lease_epoch)` compare-and-swap zombie-slot reclamation,
   semantic-token progress filtering (`semantic_units > 0`), `max_lifetime_ms`
   slow-drip eviction, weekday peak-exclusion off-peak bonus (`133h/week` = `79.17%` UTC),
   HTTP 200 embedded JSON error classification, and right-censored Beta-Bernoulli
   HTTP 429 hazard penalties.
3. `CloudflareObservabilityGuard` enforcing Wrangler v4.170.0 `persist = false`
   schema rules, shallow `[env.<name>.observability*]` override detection, and a
   monotone `32 GiB` (`32,768 MiB`, safely below the `42.86 GB` 7-day storage cliff)
   Lock-80 `head_sampling_rate_bps` step-down schedule (`1000 -> 250 -> 100 -> 0` bps).

All monetary units use `USD` strictly (zero ASCII-36 bytes).
"""

from __future__ import annotations

from dataclasses import dataclass
import math
import random
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple


CF_MONTHLY_BUDGET_MIB: int = 32768
CF_HALF_BUDGET_MIB: int = 16384
CF_LOCK80_BUDGET_MIB: int = 26214
CF_HARD_STOP_MIB: int = 30720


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
    """Return True when UTC timestamp falls in DeepSeek's 50% off-peak schedule.

    Per live Dec 2026 DeepSeek API pricing (`api-docs.deepseek.com/quick_start/pricing/`),
    peak hours are `01:00-04:00 UTC` (`[60, 240)`) and `06:00-10:00 UTC` (`[360, 600)`)
    Monday-Friday (`weekday_mon0 in 0..4`). All other weekday hours and full weekends
    (`weekday_mon0 in {5, 6}`) are off-peak (`133 / 168` hours = `79.17%` of the week).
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


def classify_upstream_http_outcome(
    http_status: int,
    json_body: Optional[Mapping[str, Any]] = None,
) -> str:
    """Classify HTTP outcomes including DeepSeek `/v1/tools/ocr` HTTP 200 timeout bodies."""
    code = _require_strict_int(http_status, "http_status")
    if code == 429:
        return "RATE_LIMIT_429"
    if code == 402:
        return "PAYMENT_REQUIRED_402"
    if code >= 500:
        return "UPSTREAM_5XX"
    if code == 200 and isinstance(json_body, Mapping) and bool(json_body.get("error")):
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
    """Single provider concurrency + right-censored HTTP 429 Beta-Bernoulli arm."""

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
        self.http429_streak: int = 0
        self.reaped_zombies_total: int = 0
        self.clock_skew_quarantines: int = 0
        self._epoch_counter: int = 0
        self._free_slot_ids: List[int] = list(range(self.max_slots - 1, -1, -1))
        self._leases: Dict[int, SlotLease] = {}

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

    def acquire_slot(self, now_ms: int) -> Optional[Tuple[int, int]]:
        t = _require_nonneg_int(now_ms, "now_ms")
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
        """Advance lease liveness iff `semantic_units > 0` (ignores SSE `: keep-alive`)."""
        t = _require_nonneg_int(now_ms, "now_ms")
        units = _require_nonneg_int(semantic_units, "semantic_units")
        if units == 0:
            return False
        slot_id, epoch = token
        cur = self._leases.get(slot_id)
        if cur is None or cur.lease_epoch != epoch:
            return False
        if t < cur.last_progress_ms or t < cur.acquired_ms:
            self.clock_skew_quarantines += 1
            raise ValueError(f"Backward clock skew detected: {t} < {cur.last_progress_ms}")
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
    ) -> str:
        """Right-censored Beta-Bernoulli update: idle (`dispatched=False`) steps do NOT decay 429 hazard."""
        if not isinstance(dispatched, bool):
            raise TypeError("dispatched must be bool")
        if not dispatched:
            return "CENSORED_IDLE"
        verdict = classify_upstream_http_outcome(http_status, json_body)
        if verdict == "RATE_LIMIT_429":
            self.alpha_429 += 1
            self.http429_streak += 1
        elif verdict == "OK":
            self.beta_ok += 1
            self.http429_streak = 0
        return verdict

    def whittle_index_bps(
        self,
        is_offpeak: bool,
        lock80_headroom_bps: int,
        obs_persist_off_flag: int,
    ) -> int:
        if not isinstance(is_offpeak, bool):
            raise TypeError("is_offpeak must be bool")
        offpeak_bps = 10000 if is_offpeak else 2000
        gate_score = sadw_obs_zero_cash_gate_bps(
            offpeak_bps=offpeak_bps,
            zombie_free_bps=self.zombie_free_bps,
            lock80_headroom_bps=lock80_headroom_bps,
            obs_persist_off_flag=obs_persist_off_flag,
            http429_streak=self.http429_streak,
        )
        if gate_score < 0:
            return gate_score
        if self.available_slots <= 0:
            return -26000
        bonus = self.offpeak_bonus_bps if is_offpeak else 0
        hazard_cost = (self.hazard_429_bps * self.hazard_penalty_weight_bps) // 10000
        return self.base_value_bps + bonus + gate_score - hazard_cost


class SadwZombieOffPeakRouter:
    """Multi-arm SADW-v1 router reaping zombie slots before computing Whittle indices."""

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
    ) -> Tuple[Optional[str], Dict[str, int]]:
        t = _require_nonneg_int(now_ms, "now_ms")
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
            )
            scores[pid] = idx
            if idx > 0 and idx > best_score:
                best_score = idx
                best_id = pid
        return best_id, scores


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
        """Monotone step-down over `32,768 MiB` (`< 42.86 GB` 7-day storage cliff).

        Schedule when `obs_persist_off_flag == 1`:
        - `[0, 16384)` MiB (`< 50%`): `1000` bps (`0.10`)
        - `[16384, 26214)` MiB (`50%..80%`): `250` bps (`0.025`)
        - `[26214, 30720)` MiB (`80%..93.75%` Lock-80 zone): `100` bps (`0.01`)
        - `>= 30720` MiB (`>= 93.75%`): `0` bps (`0.0` hard stop)
        If `obs_persist_off_flag != 1`, fail-closed at `0` bps.
        """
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

    Models `K = 15` concurrent OCR/SSE slots over `steps` one-minute ticks for a
    fixed `target_jobs` workload (`0.40 USD` off-peak completion, `0.80 USD` 2x
    peak spillover for unfinished jobs after window end, `0.09 USD` HTTP 429 retry
    overhead, and server-side non-cancellation billing when a healthy `120s` OCR job
    is prematurely reaped at `60s` before its `120s` completion).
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
                provider_id="deepseek-ocr",
                max_slots=15,
                zombie_ttl_ms=ttl,
                base_value_bps=5000,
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
                    )
                    should_dispatch = (pol != "sadw_v1_fenced_180s") or (
                        idx > 0 and not (is_boundary and arm.http429_streak >= 1)
                    )
                    if should_dispatch and arm.available_slots > 0:
                        is_zombie_leak = rng.random() < 0.075
                        is_heavy_120s = rng.random() < 0.40
                        if arm.active_slots + phantom_server_slots >= 15 or rng.random() < p429:
                            c429 += 1
                            cost += 0.09
                            arm.observe_outcome(True, 429)
                        else:
                            tok_opt = arm.acquire_slot(now_ms)
                            if tok_opt is not None:
                                dur_ms = 120000 if is_heavy_120s else 60000
                                in_flight.append((tok_opt, now_ms + dur_ms, is_zombie_leak))
                                arm.observe_outcome(True, 200)
                    else:
                        arm.observe_outcome(False)
                        if arm.http429_streak >= 1:
                            arm.http429_streak = 0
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
