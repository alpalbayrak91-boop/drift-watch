#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""KONU-5-FIRSAT-KOTA-RADARI | Coi0FamilyWhittleFailoverGuard (2026-12-05).

Cok hesapli ucretsiz/abonelik kota havuzlarinda birincil yuva HTTP 429 veya BUSY
dondugunde COI=0 + Model-Ailesi Ayrik + Bagli-Ucurum Whittle Failover Kota
Yonlendiricisi.

Dayanak Bulgular ve Acik Tartismalar:
  - BLG-E01FE8CE: Kota planlayicida ozdes fiziksel HTTP 429 esikleri, soguma penceresi,
    bool/NaN/Inf fail-closed giris hijyeni ve 500 tohumlu CRN dogrulama standardi.
  - BLG-3A96A107: Sansurlu Weibull-Gamma Bayesyen tehlike guncelleyicisi ve ucurum
    oncesi dinamik kota koruma mimarisi.
  - BLG-AA095F8D: Kesikli Whittle RMAB indeksi monotonlugu ve tehlike/ucurum koru
    failover'in HTTP 429 cezasini patlatmasi bulgusu.
  - BLG-628843FA: Busy-failover sirasinda COI=0 ihlali tespiti ve bagimsiz Neon hakem
    dogrulamasinin ayriligi gereksinimi.
  - TRT-BB996EFF: Busy-failover sirasinda canli telemetride CARBON'a dusmus port 9318
    (mulayimabi98) yuvasina NEON COI=0 hakem gorevi atanmasi itirazi ve parska97 devri.
  - TRT-BDA23369: Failover yonlendiricisinde kaynak_hesap + onceki hakemler + canli
    model ailesi uzerinden fail-closed filtre zorunlulugu.

KURAL-3 Uyum:
  Sifir ASCII-36 karakteri (chr(36) == 0); tum parasal birimler yalniz USD ile yazilir.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass, replace
from enum import Enum
from functools import lru_cache
import hashlib
import inspect
import json
import math
import random
from typing import Any, Deque, Dict, FrozenSet, List, Optional, Sequence, Tuple, Union

TOPIC_ID = "KONU-5-FIRSAT-KOTA-RADARI"
AUDIT_DATE_ISO = "2026-12-05"
BPS_SCALE = 10_000
COST_USD = "0.0000 USD"

FOUNDATION_REFS: Tuple[str, ...] = (
    "BLG-E01FE8CE",
    "BLG-3A96A107",
    "BLG-AA095F8D",
    "BLG-628843FA",
    "TRT-BDA23369",
    "TRT-BB996EFF",
)

AccountRef = Union[int, str]


class ModelFamily(str, Enum):
    CARBON = "CARBON"
    NEON = "NEON"
    ARGON = "ARGON"
    HYDROGEN = "HYDROGEN"


_MODEL_FAMILY_MAP: Dict[str, ModelFamily] = {m.value: m for m in ModelFamily}


class DecisionKind(str, Enum):
    ROUTED = "ROUTED"
    DEFER_UNTIL_RESET = "DEFER_UNTIL_RESET"


def is_strict_int(val: Any) -> bool:
    """Returns True iff val is an int and NOT a bool."""
    return type(val) is int or (isinstance(val, int) and not isinstance(val, bool))


def is_strict_nonneg_int(val: Any) -> bool:
    """Returns True iff val is a non-negative int and NOT a bool."""
    return (type(val) is int or (isinstance(val, int) and not isinstance(val, bool))) and val >= 0


def parse_model_family(val: Any) -> Optional[ModelFamily]:
    """Fail-closed O(1) parser for ModelFamily; never silently maps unknown strings."""
    if type(val) is ModelFamily or isinstance(val, ModelFamily):
        return val
    if type(val) is str or isinstance(val, str):
        return _MODEL_FAMILY_MAP.get(val.strip().upper())
    return None


@lru_cache(maxsize=1024)
def _canon_str_account(raw_str: str) -> Optional[str]:
    cleaned = raw_str.strip().lower()
    if not cleaned or any(ch.isspace() for ch in cleaned):
        return None
    if "@" in cleaned:
        parts = cleaned.split("@")
        if len(parts) != 2 or not parts[0] or not parts[1]:
            return None
        local_part, domain_part = parts
        if domain_part in ("gmail.com", "googlemail.com"):
            return f"acct:{local_part}"
        return f"acct:{local_part}@{domain_part}"
    return f"acct:{cleaned}"


def canonicalize_account_id(raw: Any) -> Optional[str]:
    """Canonicalizes account identifiers so handle/email aliases cannot bypass COI=0."""
    if raw is None or type(raw) is bool or isinstance(raw, bool):
        return None
    if type(raw) is int or isinstance(raw, int):
        return f"id:{raw}" if raw >= 0 else None
    if type(raw) is str or isinstance(raw, str):
        return _canon_str_account(raw)
    return None


def cliff_reserve_bps(t_rem_sec: int) -> int:
    """Dynamic cliff reserve in [800, 2000] bps, monotone in remaining reset time.

    Bit-for-bit identical to Lean `cliffReserveBps`:
      800 + (1200 if t_rem_sec >= 3600 else t_rem_sec // 3)
    """
    if not is_strict_nonneg_int(t_rem_sec):
        raise ValueError("t_rem_sec must be a non-negative integer (bool excluded)")
    return 800 + (1200 if t_rem_sec >= 3600 else (t_rem_sec // 3))


def whittle_index_bps(
    base_reward_bps: int,
    remaining_bps: int,
    t_rem_sec: int,
    in_flight: int,
    hazard_bps: int,
) -> int:
    """Integer-scaled Whittle index score in bps (exact parity with Lean `whittleIndexBps`)."""
    if not (
        is_strict_nonneg_int(base_reward_bps)
        and is_strict_nonneg_int(remaining_bps)
        and is_strict_nonneg_int(t_rem_sec)
        and is_strict_nonneg_int(in_flight)
        and is_strict_nonneg_int(hazard_bps)
    ):
        raise ValueError("Whittle arguments must be non-negative integers (bool excluded)")
    reserve = 800 + (1200 if t_rem_sec >= 3600 else (t_rem_sec // 3))
    return base_reward_bps + 2 * remaining_bps - reserve - 250 * in_flight - 3 * hazard_bps


def net_utility_defer(defer_delay_cost: int) -> int:
    """Exact parity with Lean `netUtilityDefer`."""
    if not is_strict_int(defer_delay_cost):
        raise ValueError("defer_delay_cost must be a strict int")
    return -defer_delay_cost


def net_utility_panic(reward: int, penalty_429: int, p_429: int) -> int:
    """Exact parity with Lean `netUtilityPanic`."""
    if not (is_strict_int(reward) and is_strict_int(penalty_429) and is_strict_int(p_429)):
        raise ValueError("Panic utility arguments must be strict ints")
    return reward - penalty_429 * p_429


def net_utility_defer_bps(reward: int, defer_delay_cost: int) -> int:
    """Exact parity with Lean `netUtilityDeferBps` (10,000-bps Bernoulli expectation)."""
    if not (is_strict_int(reward) and is_strict_int(defer_delay_cost)):
        raise ValueError("Defer bps arguments must be strict ints")
    return BPS_SCALE * (reward - defer_delay_cost)


def net_utility_panic_bps(reward: int, penalty_429: int, p_429_bps: int) -> int:
    """Exact parity with Lean `netUtilityPanicBps` (10,000-bps Bernoulli expectation)."""
    if not (is_strict_int(reward) and is_strict_int(penalty_429) and is_strict_int(p_429_bps)):
        raise ValueError("Panic bps arguments must be strict ints")
    return (BPS_SCALE - p_429_bps) * reward - p_429_bps * penalty_429


@dataclass
class SlotState:
    """Live telemetry state for a single account/port quota slot."""

    slot_id: int
    port: int
    account_id: AccountRef
    active_family: ModelFamily
    remaining_bps: int
    t_rem_sec: int
    in_flight: int = 0
    max_concurrency: int = 1
    cooldown_sec: int = 0
    healthy: bool = True
    base_reward_bps: int = 4000
    hazard_bps: int = 80
    alpha_post: float = 2.0
    beta_post: float = 6.0
    weibull_k: float = 2.25

    def whittle_score_bps(self) -> int:
        return whittle_index_bps(
            self.base_reward_bps,
            self.remaining_bps,
            self.t_rem_sec,
            self.in_flight,
            self.hazard_bps,
        )

    def observe_outcome(
        self,
        consumed_bps: int,
        throttled_429: bool,
        cooldown_on_429_sec: int = 135,
        decay: float = 0.985,
    ) -> None:
        """Censored Weibull-Gamma Bayesian hazard updater (BLG-3A96A107)."""
        if not is_strict_nonneg_int(consumed_bps) or type(throttled_429) is not bool:
            raise ValueError("Invalid outcome telemetry arguments")
        eff_burn = consumed_bps if not throttled_429 else max(1, consumed_bps // 2)
        self.remaining_bps = max(0, self.remaining_bps - eff_burn)
        used_ratio = min(2.0, max(0.0, (BPS_SCALE - self.remaining_bps) / float(BPS_SCALE)))
        exposure = max(0.03, (used_ratio ** self.weibull_k) * (max(50, eff_burn) / float(BPS_SCALE)))
        self.alpha_post = max(1.0, self.alpha_post * decay + (1.25 if throttled_429 else 0.0))
        self.beta_post = max(0.5, self.beta_post * decay + exposure)
        posterior_rate = self.alpha_post / self.beta_post
        reserve = 800 + (1200 if self.t_rem_sec >= 3600 else (self.t_rem_sec // 3))
        cliff_pressure = max(0, reserve + 600 - self.remaining_bps) // 4
        updated_hazard = int(round(posterior_rate * 220.0)) + cliff_pressure
        if throttled_429:
            self.cooldown_sec = max(self.cooldown_sec, cooldown_on_429_sec)
            self.hazard_bps = min(BPS_SCALE, max(self.hazard_bps + 180, updated_hazard))
        else:
            self.hazard_bps = min(BPS_SCALE, max(20, updated_hazard))


@dataclass(frozen=True)
class FailoverRequest:
    """Routing request carrying COI=0 provenance, family, and quota cost constraints."""

    producer_account: AccountRef
    producer_family: ModelFamily
    prior_referees: Tuple[AccountRef, ...] = ()
    required_family: Optional[ModelFamily] = None
    require_disjoint_family: bool = True
    cost_bps: int = 250


@dataclass(frozen=True)
class RouteDecision:
    """Structured routing outcome with full auditability."""

    decision: DecisionKind
    selected_slot: Optional[SlotState]
    whittle_score_bps: Optional[int]
    cliff_reserve_bps: Optional[int]
    reason: str
    rejected_reasons: Dict[int, str]


def better_candidate(cand: SlotState, incumbent: SlotState) -> bool:
    """Deterministic comparator: higher Whittle score wins; ties break by smaller slot_id."""
    sc = cand.whittle_score_bps()
    si = incumbent.whittle_score_bps()
    if sc > si:
        return True
    if sc == si:
        return cand.slot_id < incumbent.slot_id
    return False


class Coi0FamilyWhittleFailoverGuard:
    """COI=0 + Model-Family Disjoint + Coupled-Cliff Whittle Failover Guard."""

    @staticmethod
    def _validate_request(
        req: Any,
    ) -> Tuple[bool, str, Optional[str], Optional[ModelFamily], Optional[ModelFamily], FrozenSet[str]]:
        if not isinstance(req, FailoverRequest):
            return (False, "INVALID_REQUEST_OBJECT", None, None, None, frozenset())
        if type(req.require_disjoint_family) is not bool:
            return (False, "INVALID_DISJOINT_FLAG", None, None, None, frozenset())
        if not is_strict_nonneg_int(req.cost_bps) or req.cost_bps > BPS_SCALE:
            return (False, "INVALID_REQUEST_COST_BPS", None, None, None, frozenset())
        canon_prod = canonicalize_account_id(req.producer_account)
        if canon_prod is None:
            return (False, "INVALID_PRODUCER_ACCOUNT", None, None, None, frozenset())
        prod_fam = parse_model_family(req.producer_family)
        if prod_fam is None:
            return (False, "INVALID_PRODUCER_FAMILY", None, None, None, frozenset())
        req_fam: Optional[ModelFamily] = None
        if req.required_family is not None:
            req_fam = parse_model_family(req.required_family)
            if req_fam is None:
                return (False, "INVALID_REQUIRED_FAMILY", None, None, None, frozenset())
        if not isinstance(req.prior_referees, (tuple, list)):
            return (False, "INVALID_PRIOR_REFEREES_CONTAINER", None, None, None, frozenset())
        priors_list: List[str] = []
        for raw_ref in req.prior_referees:
            c_ref = canonicalize_account_id(raw_ref)
            if c_ref is None:
                return (False, "INVALID_PRIOR_REFEREE_ENTRY", None, None, None, frozenset())
            priors_list.append(c_ref)
        return (True, "OK", canon_prod, prod_fam, req_fam, frozenset(priors_list))

    @staticmethod
    def _eval_slot_with_parsed_req(
        slot: Any,
        cost_bps: int,
        require_disjoint_family: bool,
        canon_prod: str,
        prod_fam: ModelFamily,
        req_fam: Optional[ModelFamily],
        canon_priors: FrozenSet[str],
    ) -> Tuple[bool, str]:
        if not isinstance(slot, SlotState):
            return (False, "INVALID_SLOT_OBJECT")
        if type(slot.healthy) is not bool:
            return (False, "INVALID_HEALTHY_BOOL")
        if not (
            is_strict_nonneg_int(slot.slot_id)
            and is_strict_nonneg_int(slot.port)
            and is_strict_nonneg_int(slot.remaining_bps)
            and is_strict_nonneg_int(slot.t_rem_sec)
            and is_strict_nonneg_int(slot.in_flight)
            and is_strict_nonneg_int(slot.max_concurrency)
            and is_strict_nonneg_int(slot.cooldown_sec)
            and is_strict_nonneg_int(slot.base_reward_bps)
            and is_strict_nonneg_int(slot.hazard_bps)
        ):
            return (False, "INVALID_SLOT_NUMERIC_FIELD")
        if slot.remaining_bps > BPS_SCALE:
            return (False, "SLOT_REMAINING_BPS_OUT_OF_RANGE")
        canon_acc = canonicalize_account_id(slot.account_id)
        if canon_acc is None:
            return (False, "INVALID_SLOT_ACCOUNT_ID")
        act_fam = parse_model_family(slot.active_family)
        if act_fam is None:
            return (False, "INVALID_SLOT_ACTIVE_FAMILY")

        if not slot.healthy:
            return (False, "UNHEALTHY_SLOT")
        if slot.cooldown_sec != 0:
            return (False, "COOLDOWN_ACTIVE")
        if canon_acc == canon_prod:
            return (False, "COI_PRODUCER_COLLISION")
        if canon_acc in canon_priors:
            return (False, "COI_PRIOR_REFEREE_COLLISION")
        if act_fam == ModelFamily.HYDROGEN:
            return (False, "SUBTIER_HYDROGEN_REJECTED")
        if req_fam is not None and act_fam != req_fam:
            return (False, "REQUIRED_FAMILY_MISMATCH")
        if require_disjoint_family and act_fam == prod_fam:
            return (False, "PRODUCER_FAMILY_COLLISION")
        if slot.in_flight >= slot.max_concurrency:
            return (False, "MAX_CONCURRENCY_REACHED")

        reserve_bps = 800 + (1200 if slot.t_rem_sec >= 3600 else (slot.t_rem_sec // 3))
        if slot.remaining_bps <= reserve_bps:
            return (False, "AT_OR_BELOW_CLIFF_RESERVE")
        if slot.remaining_bps < reserve_bps + cost_bps:
            return (False, "INSUFFICIENT_POST_COST_CLIFF_HEADROOM")

        return (True, "ELIGIBLE")

    @classmethod
    def is_eligible_slot(cls, slot: SlotState, req: FailoverRequest) -> Tuple[bool, str]:
        """Evaluates Lean-equivalent 10-conjunct eligibility predicate fail-closed."""
        ok_req, req_reason, canon_prod, prod_fam, req_fam, canon_priors = cls._validate_request(req)
        if not ok_req or canon_prod is None or prod_fam is None:
            return (False, req_reason)
        return cls._eval_slot_with_parsed_req(
            slot,
            req.cost_bps,
            req.require_disjoint_family,
            canon_prod,
            prod_fam,
            req_fam,
            canon_priors,
        )

    @classmethod
    def route_slot(cls, slots: Sequence[SlotState], req: FailoverRequest) -> RouteDecision:
        """Selects the Whittle-optimal COI=0 & family-verified slot, or fails closed to DEFER_UNTIL_RESET."""
        ok_req, req_reason, canon_prod, prod_fam, req_fam, canon_priors = cls._validate_request(req)
        if not ok_req or canon_prod is None or prod_fam is None:
            return RouteDecision(
                decision=DecisionKind.DEFER_UNTIL_RESET,
                selected_slot=None,
                whittle_score_bps=None,
                cliff_reserve_bps=None,
                reason=f"DEFER_FAIL_CLOSED_{req_reason}",
                rejected_reasons={},
            )

        best_slot: Optional[SlotState] = None
        best_score: int = 0
        rejected: Dict[int, str] = {}
        cost_bps = req.cost_bps
        disjoint_flag = req.require_disjoint_family

        for idx, slot in enumerate(slots):
            elig, reason = cls._eval_slot_with_parsed_req(
                slot, cost_bps, disjoint_flag, canon_prod, prod_fam, req_fam, canon_priors
            )
            if not elig:
                key_id = slot.slot_id if isinstance(slot, SlotState) and is_strict_int(slot.slot_id) else -(idx + 1)
                rejected[key_id] = reason
                continue
            sc = slot.whittle_score_bps()
            if best_slot is None or sc > best_score or (sc == best_score and slot.slot_id < best_slot.slot_id):
                best_slot = slot
                best_score = sc

        if best_slot is None:
            return RouteDecision(
                decision=DecisionKind.DEFER_UNTIL_RESET,
                selected_slot=None,
                whittle_score_bps=None,
                cliff_reserve_bps=None,
                reason="DEFER_NO_ELIGIBLE_COI0_CLIFF_SAFE_SLOT",
                rejected_reasons=rejected,
            )

        return RouteDecision(
            decision=DecisionKind.ROUTED,
            selected_slot=best_slot,
            whittle_score_bps=best_score,
            cliff_reserve_bps=cliff_reserve_bps(best_slot.t_rem_sec),
            reason="ROUTED_COI0_FAMILY_CLIFF_SAFE_WHITTLE_MAX",
            rejected_reasons=rejected,
        )

    @classmethod
    def route_twin_carbon_neon(
        cls,
        slots: Sequence[SlotState],
        producer_account: AccountRef,
        producer_family: ModelFamily,
        prior_referees: Sequence[AccountRef] = (),
        cost_bps: int = 250,
    ) -> Tuple[Optional[Tuple[SlotState, SlotState]], str]:
        """Sequential orthogonal Carbon + Neon twin-referee router (Lean `routeTwinCarbonNeon` parity)."""
        req_carbon = FailoverRequest(
            producer_account=producer_account,
            producer_family=producer_family,
            prior_referees=tuple(prior_referees),
            required_family=ModelFamily.CARBON,
            require_disjoint_family=False,
            cost_bps=cost_bps,
        )
        dec_c = cls.route_slot(slots, req_carbon)
        if dec_c.decision != DecisionKind.ROUTED or dec_c.selected_slot is None:
            return (None, f"CARBON_STAGE_{dec_c.reason}")

        s1 = dec_c.selected_slot
        req_neon = FailoverRequest(
            producer_account=producer_account,
            producer_family=s1.active_family,
            prior_referees=(s1.account_id,) + tuple(prior_referees),
            required_family=ModelFamily.NEON,
            require_disjoint_family=True,
            cost_bps=cost_bps,
        )
        dec_n = cls.route_slot(slots, req_neon)
        if dec_n.decision != DecisionKind.ROUTED or dec_n.selected_slot is None:
            return (None, f"NEON_STAGE_{dec_n.reason}")

        return ((s1, dec_n.selected_slot), "TWIN_CARBON_NEON_ORTHOGONAL_OK")


class NaiveWhittleRouter:
    """Baseline 1: Pure Whittle failover (blind to COI, live family drift, and cliff reserve)."""

    @staticmethod
    def route_slot(slots: Sequence[SlotState], req: FailoverRequest) -> RouteDecision:
        _ = req
        best: Optional[SlotState] = None
        best_sc: int = 0
        rejected: Dict[int, str] = {}
        for slot in slots:
            if not slot.healthy or slot.cooldown_sec != 0:
                rejected[slot.slot_id] = "UNAVAILABLE"
                continue
            sc = slot.whittle_score_bps()
            if best is None or sc > best_sc or (sc == best_sc and slot.slot_id < best.slot_id):
                best = slot
                best_sc = sc
        if best is None:
            return RouteDecision(
                decision=DecisionKind.DEFER_UNTIL_RESET,
                selected_slot=None,
                whittle_score_bps=None,
                cliff_reserve_bps=None,
                reason="NAIVE_ALL_UNAVAILABLE",
                rejected_reasons=rejected,
            )
        return RouteDecision(
            decision=DecisionKind.ROUTED,
            selected_slot=best,
            whittle_score_bps=best_sc,
            cliff_reserve_bps=cliff_reserve_bps(best.t_rem_sec),
            reason="NAIVE_WHITTLE_ROUTED",
            rejected_reasons=rejected,
        )


class AccountOnlyCoiRouter:
    """Baseline 2: Checks account COI=0 & concurrency, but blind to live family drift & cliff reserve."""

    @staticmethod
    def route_slot(slots: Sequence[SlotState], req: FailoverRequest) -> RouteDecision:
        canon_prod = canonicalize_account_id(req.producer_account)
        canon_priors = {canonicalize_account_id(x) for x in req.prior_referees}
        best: Optional[SlotState] = None
        best_sc: int = 0
        rejected: Dict[int, str] = {}
        for slot in slots:
            canon_acc = canonicalize_account_id(slot.account_id)
            if not slot.healthy or slot.cooldown_sec != 0:
                rejected[slot.slot_id] = "UNAVAILABLE"
                continue
            if canon_acc == canon_prod or canon_acc in canon_priors:
                rejected[slot.slot_id] = "ACCOUNT_COI"
                continue
            if slot.in_flight >= slot.max_concurrency:
                rejected[slot.slot_id] = "BUSY"
                continue
            sc = slot.whittle_score_bps()
            if best is None or sc > best_sc or (sc == best_sc and slot.slot_id < best.slot_id):
                best = slot
                best_sc = sc
        if best is None:
            return RouteDecision(
                decision=DecisionKind.DEFER_UNTIL_RESET,
                selected_slot=None,
                whittle_score_bps=None,
                cliff_reserve_bps=None,
                reason="ACCOUNT_ONLY_DEFER",
                rejected_reasons=rejected,
            )
        return RouteDecision(
            decision=DecisionKind.ROUTED,
            selected_slot=best,
            whittle_score_bps=best_sc,
            cliff_reserve_bps=cliff_reserve_bps(best.t_rem_sec),
            reason="ACCOUNT_ONLY_COI_ROUTED",
            rejected_reasons=rejected,
        )


def build_trt_bb996eff_witness() -> Tuple[List[SlotState], FailoverRequest]:
    """Exact Python counterpart of Lean `trtBb996effPool` and `trtBb996effNeonReq` (W1)."""
    pool = [
        SlotState(1, 9304, 101, ModelFamily.NEON, 9500, 1800, 0, 1, 0, True, 4000, 50),
        SlotState(2, 9311, 202, ModelFamily.NEON, 8800, 1800, 1, 1, 0, True, 4000, 80),
        SlotState(3, 9318, 203, ModelFamily.CARBON, 9100, 1800, 0, 1, 0, True, 4000, 60),
        SlotState(4, 9319, 204, ModelFamily.NEON, 7600, 1800, 0, 1, 0, True, 4000, 100),
    ]
    req = FailoverRequest(
        producer_account=101,
        producer_family=ModelFamily.CARBON,
        prior_referees=(205,),
        required_family=ModelFamily.NEON,
        require_disjoint_family=True,
        cost_bps=300,
    )
    return pool, req


def build_cliff_defer_witness() -> Tuple[List[SlotState], FailoverRequest]:
    """Exact Python counterpart of Lean `cliffDeferPool` (W2)."""
    _, req = build_trt_bb996eff_witness()
    pool = [
        SlotState(10, 9319, 204, ModelFamily.NEON, 1600, 2400, 0, 1, 0, True, 4000, 900),
        SlotState(11, 9320, 207, ModelFamily.NEON, 7500, 2400, 1, 1, 0, True, 4000, 120),
    ]
    return pool, req


def build_twin_referee_witness() -> List[SlotState]:
    """Exact Python counterpart of Lean `twinRefereeWitnessPool` (W3)."""
    return [
        SlotState(20, 9315, 208, ModelFamily.HYDROGEN, 9900, 1200, 0, 1, 0, True, 5000, 10),
        SlotState(21, 9308, 206, ModelFamily.CARBON, 8200, 1200, 0, 1, 0, True, 4000, 70),
        SlotState(22, 9309, 206, ModelFamily.NEON, 9400, 1200, 0, 1, 0, True, 4200, 40),
        SlotState(23, 9319, 204, ModelFamily.NEON, 7800, 1200, 0, 1, 0, True, 4000, 90),
    ]


def _build_simulation_fleet() -> List[SlotState]:
    """8-slot multi-account subscription pool under mid-window cliff pressure."""
    return [
        SlotState(1, 9301, "alpeinstein2018@gmail.com", ModelFamily.CARBON, 3650, 3000, 0, 1, 0, True, 4250, 75),
        SlotState(2, 9304, "fsporkulubu9@gmail.com", ModelFamily.CARBON, 3300, 3000, 0, 1, 0, True, 4050, 95),
        SlotState(3, 9306, "mahmutmaho3169@gmail.com", ModelFamily.CARBON, 3150, 3000, 0, 1, 0, True, 4000, 100),
        SlotState(4, 9308, "faruki985310@gmail.com", ModelFamily.CARBON, 3400, 3000, 0, 1, 0, True, 4080, 90),
        SlotState(5, 9311, "veira8897@gmail.com", ModelFamily.NEON, 3250, 3000, 0, 1, 0, True, 4200, 100),
        SlotState(6, 9318, "mulayimabi98@gmail.com", ModelFamily.NEON, 3450, 3000, 0, 1, 0, True, 4180, 95),
        SlotState(7, 9319, "parska97@gmail.com", ModelFamily.NEON, 3100, 3000, 0, 1, 0, True, 4120, 105),
        SlotState(8, 9320, "alchengtang7@gmail.com", ModelFamily.NEON, 3350, 3000, 0, 1, 0, True, 4150, 95),
    ]


def _generate_crn_scenario(seed: int, steps_per_seed: int) -> List[Dict[str, Any]]:
    """Pre-draws all random events per step so all 3 policies share identical CRN physics."""
    rng = random.Random(seed)
    accounts = (
        "alpeinstein2018",
        "fsporkulubu9",
        "mahmutmaho3169",
        "faruki985310",
        "veira8897",
        "mulayimabi98",
        "parska97",
        "alchengtang7",
    )
    events: List[Dict[str, Any]] = []
    for step in range(steps_per_seed):
        prod_acc = rng.choice(accounts[:5])
        other_pool = [a for a in accounts if a != prod_acc]
        prior_1 = rng.choice(other_pool)
        req_neon = rng.random() < 0.58
        req_fam = ModelFamily.NEON if req_neon else ModelFamily.CARBON
        prod_fam = ModelFamily.CARBON if req_neon else ModelFamily.NEON
        cost_bps = rng.choice((460, 520, 580, 640))

        port9318_drifted_to_carbon = rng.random() < 0.42
        port9320_drifted_to_hydrogen = rng.random() < 0.30
        busy_mask = tuple(sid for sid in range(1, 9) if rng.random() < 0.28)
        events.append(
            {
                "step": step,
                "req": FailoverRequest(
                    producer_account=prod_acc,
                    producer_family=prod_fam,
                    prior_referees=(f"{prior_1}@gmail.com",),
                    required_family=req_fam,
                    require_disjoint_family=True,
                    cost_bps=cost_bps,
                ),
                "port9318_drifted_to_carbon": port9318_drifted_to_carbon,
                "port9320_drifted_to_hydrogen": port9320_drifted_to_hydrogen,
                "busy_mask": busy_mask,
                "u_429_draw": rng.random(),
                "u_deferred_429_draw": rng.random(),
            }
        )
    return events


def _physical_429_prob(slot: SlotState, cost_bps: int) -> float:
    """Identical physical HTTP 429 hazard curve across all policies (BLG-E01FE8CE fairness)."""
    if slot.in_flight >= slot.max_concurrency:
        return 0.90
    post_rem = slot.remaining_bps - cost_bps
    dyn_cliff = 800 + (1200 if slot.t_rem_sec >= 3600 else (slot.t_rem_sec // 3))
    if post_rem <= 0:
        return 0.98
    if post_rem < 800:
        return 0.85
    if post_rem < dyn_cliff:
        return 0.55
    return 0.004


def _audit_ground_truth_validity(slot: SlotState, req: FailoverRequest) -> Tuple[bool, bool]:
    """Returns (coi_violated, family_violated) under ground-truth dual-approval rules."""
    c_slot = canonicalize_account_id(slot.account_id)
    c_prod = canonicalize_account_id(req.producer_account)
    c_priors = {canonicalize_account_id(p) for p in req.prior_referees}
    coi_violated = (c_slot == c_prod) or (c_slot in c_priors)
    family_violated = (
        (slot.active_family == ModelFamily.HYDROGEN)
        or (req.required_family is not None and slot.active_family != req.required_family)
        or (req.require_disjoint_family and slot.active_family == req.producer_family)
    )
    return coi_violated, family_violated


def _simulate_single_seed(
    policy_name: str,
    events: Sequence[Dict[str, Any]],
    dt_sec: int = 60,
    reset_period_steps: int = 50,
) -> Dict[str, Any]:
    """Executes one policy on a pre-drawn CRN event trace."""
    fleet = [replace(s) for s in _build_simulation_fleet()]
    base_families = [s.active_family for s in fleet]

    coi_violations = 0
    family_violations = 0
    gate_invalidations = 0
    http_429_count = 0
    valid_completions = 0
    defer_count = 0
    deferred_queue: Deque[Tuple[FailoverRequest, float]] = deque()

    reward_valid_usd = 2.50
    penalty_429_usd = 1.80
    penalty_invalid_gate_usd = 4.00
    defer_delay_cost_usd = 0.20
    net_utility_usd = 0.0

    if policy_name == "NaiveWhittle":
        router_fn = NaiveWhittleRouter.route_slot
    elif policy_name == "AccountOnlyCOI":
        router_fn = AccountOnlyCoiRouter.route_slot
    elif policy_name == "Coi0FamilyWhittleFailoverGuard":
        router_fn = Coi0FamilyWhittleFailoverGuard.route_slot
    else:
        raise ValueError(f"Unknown policy_name: {policy_name}")

    for step_idx, ev in enumerate(events):
        if step_idx > 0 and (step_idx % reset_period_steps) == 0:
            for idx_s, s in enumerate(fleet):
                s.remaining_bps = 9200
                s.t_rem_sec = 3600
                s.cooldown_sec = 0
                s.in_flight = 0
                s.hazard_bps = 70
                s.active_family = base_families[idx_s]

            pending_n = len(deferred_queue)
            for _ in range(pending_n):
                d_req, d_u429 = deferred_queue.popleft()
                d_dec = router_fn(fleet, d_req)
                if d_dec.decision == DecisionKind.DEFER_UNTIL_RESET or d_dec.selected_slot is None:
                    deferred_queue.append((d_req, d_u429))
                    continue
                d_slot = d_dec.selected_slot
                hit_429 = d_u429 < _physical_429_prob(d_slot, d_req.cost_bps)
                d_slot.observe_outcome(d_req.cost_bps, hit_429, cooldown_on_429_sec=120)
                if hit_429:
                    http_429_count += 1
                    net_utility_usd -= penalty_429_usd
                else:
                    coi_v, fam_v = _audit_ground_truth_validity(d_slot, d_req)
                    if coi_v:
                        coi_violations += 1
                    if fam_v:
                        family_violations += 1
                    if coi_v or fam_v:
                        gate_invalidations += 1
                        net_utility_usd -= penalty_invalid_gate_usd
                    else:
                        valid_completions += 1
                        net_utility_usd += reward_valid_usd

        busy_mask = ev["busy_mask"]
        for idx_s, s in enumerate(fleet):
            s.t_rem_sec = max(0, s.t_rem_sec - dt_sec)
            s.cooldown_sec = max(0, s.cooldown_sec - dt_sec)
            s.in_flight = 1 if s.slot_id in busy_mask else 0
            s.active_family = base_families[idx_s]
            if s.port == 9318 and ev["port9318_drifted_to_carbon"]:
                s.active_family = ModelFamily.CARBON
            elif s.port == 9320 and ev["port9320_drifted_to_hydrogen"]:
                s.active_family = ModelFamily.HYDROGEN

        req: FailoverRequest = ev["req"]
        dec = router_fn(fleet, req)
        if dec.decision == DecisionKind.DEFER_UNTIL_RESET or dec.selected_slot is None:
            defer_count += 1
            net_utility_usd -= defer_delay_cost_usd
            deferred_queue.append((req, ev["u_deferred_429_draw"]))
            continue

        chosen = dec.selected_slot
        hit_429 = ev["u_429_draw"] < _physical_429_prob(chosen, req.cost_bps)
        chosen.observe_outcome(req.cost_bps, hit_429, cooldown_on_429_sec=120)
        if hit_429:
            http_429_count += 1
            net_utility_usd -= penalty_429_usd
        else:
            coi_v, fam_v = _audit_ground_truth_validity(chosen, req)
            if coi_v:
                coi_violations += 1
            if fam_v:
                family_violations += 1
            if coi_v or fam_v:
                gate_invalidations += 1
                net_utility_usd -= penalty_invalid_gate_usd
            else:
                valid_completions += 1
                net_utility_usd += reward_valid_usd

    return {
        "coi_violations": coi_violations,
        "family_violations": family_violations,
        "gate_invalidations": gate_invalidations,
        "http_429_count": http_429_count,
        "valid_completions": valid_completions,
        "defer_count": defer_count,
        "net_utility_usd": round(net_utility_usd, 4),
    }


def run_crn_500_simulation(
    num_seeds: int = 500,
    steps_per_seed: int = 80,
    base_seed: int = 20261205,
) -> Dict[str, Any]:
    """Runs 500-seed Common Random Numbers (CRN-500) benchmark across the 3 policies."""
    if not is_strict_nonneg_int(num_seeds) or num_seeds < 1:
        raise ValueError("num_seeds must be >= 1")

    policy_names = (
        "NaiveWhittle",
        "AccountOnlyCOI",
        "Coi0FamilyWhittleFailoverGuard",
    )
    per_policy_runs: Dict[str, List[Dict[str, Any]]] = {p: [] for p in policy_names}
    guard_wins_vs_naive = 0
    guard_wins_vs_account_only = 0

    for idx in range(num_seeds):
        seed = base_seed + idx * 104729
        events = _generate_crn_scenario(seed=seed, steps_per_seed=steps_per_seed)
        r_naive = _simulate_single_seed("NaiveWhittle", events)
        r_acct = _simulate_single_seed("AccountOnlyCOI", events)
        r_guard = _simulate_single_seed("Coi0FamilyWhittleFailoverGuard", events)

        per_policy_runs["NaiveWhittle"].append(r_naive)
        per_policy_runs["AccountOnlyCOI"].append(r_acct)
        per_policy_runs["Coi0FamilyWhittleFailoverGuard"].append(r_guard)

        if r_guard["net_utility_usd"] > r_naive["net_utility_usd"]:
            guard_wins_vs_naive += 1
        if r_guard["net_utility_usd"] > r_acct["net_utility_usd"]:
            guard_wins_vs_account_only += 1

    summaries: Dict[str, Dict[str, Any]] = {}
    for pol in policy_names:
        runs = per_policy_runs[pol]
        n = float(num_seeds)
        tot_coi = sum(r["coi_violations"] for r in runs)
        tot_fam = sum(r["family_violations"] for r in runs)
        tot_inv = sum(r["gate_invalidations"] for r in runs)
        tot_429 = sum(r["http_429_count"] for r in runs)
        tot_val = sum(r["valid_completions"] for r in runs)
        tot_def = sum(r["defer_count"] for r in runs)
        mean_net = sum(r["net_utility_usd"] for r in runs) / n
        var_net = sum((r["net_utility_usd"] - mean_net) ** 2 for r in runs) / max(1.0, n - 1.0)
        ci95_net = 1.96 * math.sqrt(var_net / n)
        summaries[pol] = {
            "total_coi_violations": tot_coi,
            "mean_coi_violations": round(tot_coi / n, 4),
            "total_family_violations": tot_fam,
            "mean_family_violations": round(tot_fam / n, 4),
            "total_gate_invalidations": tot_inv,
            "mean_gate_invalidations": round(tot_inv / n, 4),
            "total_http_429": tot_429,
            "mean_http_429": round(tot_429 / n, 4),
            "total_valid_completions": tot_val,
            "mean_valid_completions": round(tot_val / n, 4),
            "total_defers": tot_def,
            "mean_defers": round(tot_def / n, 4),
            "mean_net_utility_usd": round(mean_net, 4),
            "ci95_halfwidth_usd": round(ci95_net, 4),
        }

    naive_429 = max(1, summaries["NaiveWhittle"]["total_http_429"])
    acct_429 = max(1, summaries["AccountOnlyCOI"]["total_http_429"])
    guard_429 = summaries["Coi0FamilyWhittleFailoverGuard"]["total_http_429"]

    return {
        "benchmark": "CRN-500",
        "num_seeds": num_seeds,
        "steps_per_seed": steps_per_seed,
        "base_seed": base_seed,
        "policies": summaries,
        "guard_zero_coi_violations": summaries["Coi0FamilyWhittleFailoverGuard"]["total_coi_violations"] == 0,
        "guard_zero_family_violations": summaries["Coi0FamilyWhittleFailoverGuard"]["total_family_violations"] == 0,
        "guard_http_429_reduction_vs_naive_pct": round(100.0 * (naive_429 - guard_429) / naive_429, 2),
        "guard_http_429_reduction_vs_account_only_pct": round(100.0 * (acct_429 - guard_429) / acct_429, 2),
        "guard_net_utility_gain_vs_naive_usd": round(
            summaries["Coi0FamilyWhittleFailoverGuard"]["mean_net_utility_usd"]
            - summaries["NaiveWhittle"]["mean_net_utility_usd"],
            4,
        ),
        "guard_net_utility_gain_vs_account_only_usd": round(
            summaries["Coi0FamilyWhittleFailoverGuard"]["mean_net_utility_usd"]
            - summaries["AccountOnlyCOI"]["mean_net_utility_usd"],
            4,
        ),
        "guard_seed_wins_vs_naive": guard_wins_vs_naive,
        "guard_seed_wins_vs_account_only": guard_wins_vs_account_only,
    }


def build_verification_report(num_seeds: int = 500) -> Dict[str, Any]:
    """Builds deterministic KURAL-3-compliant summary report with SHA-256 seal."""
    src = inspect.getsource(inspect.getmodule(Coi0FamilyWhittleFailoverGuard))
    chr36_count = src.count(chr(36))
    if chr36_count != 0:
        raise AssertionError("KURAL-3 violation: ASCII-36 detected in module source")

    w1_pool, w1_req = build_trt_bb996eff_witness()
    w1_dec = Coi0FamilyWhittleFailoverGuard.route_slot(w1_pool, w1_req)
    w2_pool, w2_req = build_cliff_defer_witness()
    w2_dec = Coi0FamilyWhittleFailoverGuard.route_slot(w2_pool, w2_req)
    w3_pair, w3_status = Coi0FamilyWhittleFailoverGuard.route_twin_carbon_neon(
        build_twin_referee_witness(), 101, ModelFamily.ARGON, (), 250
    )

    crn_500 = run_crn_500_simulation(num_seeds=num_seeds)
    payload: Dict[str, Any] = {
        "topic_id": TOPIC_ID,
        "audit_date": AUDIT_DATE_ISO,
        "foundation_refs": list(FOUNDATION_REFS),
        "kural3_chr36_count": chr36_count,
        "cost_usd": COST_USD,
        "witness_w1_routed_port": w1_dec.selected_slot.port if w1_dec.selected_slot else None,
        "witness_w2_decision": w2_dec.decision.value,
        "witness_w3_twin_accounts": (
            [w3_pair[0].account_id, w3_pair[1].account_id] if w3_pair is not None else None
        ),
        "witness_w3_status": w3_status,
        "crn_500": crn_500,
    }
    canon = json.dumps(payload, sort_keys=True, allow_nan=False)
    if chr(36) in canon:
        raise AssertionError("KURAL-3 violation: ASCII-36 detected in JSON output")
    payload["report_sha256"] = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    return payload


if __name__ == "__main__":
    rep = build_verification_report(num_seeds=500)
    print(json.dumps(rep, indent=2, sort_keys=True, allow_nan=False))
