# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""IS-AMAHMUT-C22B7E (Bolum B): CoupledResetWhittle Hiyerarsik Kota Motoru.

Dayanak: BLG-AA095F8D, BLG-E01FE8CE, BLG-3A96A107 ve drift-watch PR #15 denetimi.
Sifir dis bagimlilik (yalniz Python 3.10+ standart kutuphane).
KURAL-3 ZORUNLU: Sifir ASCII-36 karakteri; tum parasal birimler yalniz USD / micro_usd.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import inspect
import json
import math
import pathlib
import random
import sys
import time
from typing import Any, Dict, Final, List, Optional, Sequence, Tuple

MINUTE_WINDOW_MS: Final[int] = 60_000
DAY_WINDOW_MS: Final[int] = 86_400_000
HOUR_MS: Final[int] = 3_600_000
BPS_SCALE: Final[int] = 10_000

# 60,000 ve 86,400,000 ile aralarinda asal altin-oran Weyl faz adimlari:
# gcd(37087, 60000) == 1 ve gcd(53398139, 86400000) == 1
WEYL_MINUTE_STEP_MS: Final[int] = 37_087
WEYL_DAY_STEP_MS: Final[int] = 53_398_139
DEFAULT_SYNC_GUARD_MS: Final[int] = 6_000

HARD_CAP_CIRCUIT_OPEN_BPS: Final[int] = -1_000_000
GATE_BLOCK_BPS: Final[int] = -500_000
_TANH = math.tanh
_POW_CACHE: Dict[Tuple[float, float], Tuple[float, float]] = {}


def _require_exact_int(val: int, name: str) -> int:
    if type(val) is not int:
        raise TypeError(f'{name} tam sayi (exact int) olmalidir')
    return val


def compute_weyl_phase_offset_ms(slot_index: int, window_ms: int = MINUTE_WINDOW_MS) -> int:
    """Kardes yuvalar icin sifir-carpismali Weyl faz kaydirma ofseti uretir."""
    idx = _require_exact_int(slot_index, 'slot_index')
    win = _require_exact_int(window_ms, 'window_ms')
    if idx < 0 or win <= 0:
        raise ValueError('slot_index >= 0 ve window_ms > 0 olmalidir')
    step = WEYL_MINUTE_STEP_MS if win == MINUTE_WINDOW_MS else WEYL_DAY_STEP_MS
    if math.gcd(step, win) != 1:
        step = 1
    return ((idx + 1) * step) % win


@dataclass(slots=True)
class ParentPool:
    """Ust Havuz: ortak IP / organizasyon / aile kotasi ve USD hard-spend-cap sigortasi."""

    pool_id: str
    shared_rpm_limit: int
    shared_tpm_limit: int
    shared_rpd_limit: int
    shared_tpd_limit: int
    hard_cap_micro_usd: int
    net_spend_micro_usd: int = 0
    reserved_micro_usd: int = 0
    card_overage_micro_usd: int = 0
    shared_rpm_used: int = 0
    shared_tpm_used: int = 0
    shared_rpd_used: int = 0
    shared_tpd_used: int = 0
    inflight_siblings: int = 0
    inflight_tokens: int = 0
    cooldown_until_ms: int = 0
    minute_epoch_idx: int = 0
    day_epoch_idx: int = 0
    circuit_open_trips: int = 0
    sibling_contagion_events: int = 0


@dataclass(slots=True)
class ChildSlot:
    """Kardes Alt Yuva: bireysel 4-eksen kota + Weibull/Beta tehlike + Weyl faz ofseti."""

    slot_id: str
    parent_pool_id: str
    model_id: str
    slot_index: int
    rpm_limit: int
    tpm_limit: int
    rpd_limit: int
    tpd_limit: int
    base_reward_bps: int
    urgency_bps: int = 10_000
    unit_cost_micro_usd: int = 12_000
    weibull_shape_k: float = 1.65
    weibull_scale_hours: float = 4.0
    alpha_weibull: float = 2.0
    beta_weibull: float = 20.0
    successes_beta: int = 18
    failures_beta: int = 2
    weyl_minute_offset_ms: int = 0
    weyl_day_offset_ms: int = 0
    rpm_used: int = 0
    tpm_used: int = 0
    rpd_used: int = 0
    tpd_used: int = 0
    inflight_requests: int = 0
    inflight_tokens: int = 0
    cooldown_until_ms: int = 0
    age_hours: float = 2.0
    minute_epoch_idx: int = 0
    day_epoch_idx: int = 0

    def posterior_reliability_bps(self) -> int:
        num = 1 + max(0, self.successes_beta)
        den = 2 + max(0, self.successes_beta) + max(0, self.failures_beta)
        return (num * BPS_SCALE) // den


@dataclass(slots=True)
class HierQuotaLease:
    """2-katmanli atomik kota ve USD harcama rezervasyon bileti."""

    lease_id: str
    slot_id: str
    parent_pool_id: str
    reserved_tokens: int
    reserved_micro_usd: int
    created_ms: int
    settled: bool = False


@dataclass(frozen=True, slots=True)
class CoupledEvalResult:
    slot_id: str
    parent_pool_id: str
    admissible: bool
    status: str
    w_coupled_bps: int
    w_indiv_bps: int
    marginal_spillover_bps: int
    sync_storm_penalty_bps: int
    reset_delta_ms: int


def bayesian_weibull_capture_and_hazard(
    age_hours: float,
    shape_k: float,
    alpha_post: float,
    beta_post: float,
) -> Tuple[float, float]:
    """Gamma-Weibull eslenik kumulatif yakalama olasiligi ve anlik tehlike orani."""
    if age_hours <= 0.0 or shape_k <= 0.0 or alpha_post <= 0.0 or beta_post <= 0.0:
        return 0.0, 0.0
    age_pow = age_hours ** shape_k
    ratio = beta_post / (beta_post + age_pow)
    survival = ratio ** alpha_post
    capture_prob = max(0.0, min(1.0, 1.0 - survival))
    hazard_rate = (shape_k * alpha_post * (age_hours ** (shape_k - 1.0))) / (beta_post + age_pow)
    return capture_prob, hazard_rate


class CoupledResetWhittleEngine:
    """BLG-AA095F8D kardes-kilit bulasmasini ve PR #15 pencere acligini cozen hiyerarsik motor."""

    def __init__(
        self,
        parents: Sequence[ParentPool],
        slots: Sequence[ChildSlot],
        now_ms: int = 1_796_342_400_000,
        lambda_parent_bps: int = 800,
        mu_sync_bps: int = 500,
        sync_guard_ms: int = DEFAULT_SYNC_GUARD_MS,
        enable_weyl_desync: bool = True,
    ) -> None:
        self._now_ms = _require_exact_int(now_ms, 'now_ms')
        self._lambda_parent_bps = _require_exact_int(lambda_parent_bps, 'lambda_parent_bps')
        self._mu_sync_bps = _require_exact_int(mu_sync_bps, 'mu_sync_bps')
        self._sync_guard_ms = _require_exact_int(sync_guard_ms, 'sync_guard_ms')
        self._seq = 0
        self._leases: Dict[str, HierQuotaLease] = {}

        p_list: List[ParentPool] = []
        self._parents: Dict[str, ParentPool] = {}
        for p in parents:
            cp = ParentPool(
                pool_id=p.pool_id,
                shared_rpm_limit=p.shared_rpm_limit,
                shared_tpm_limit=p.shared_tpm_limit,
                shared_rpd_limit=p.shared_rpd_limit,
                shared_tpd_limit=p.shared_tpd_limit,
                hard_cap_micro_usd=p.hard_cap_micro_usd,
                net_spend_micro_usd=p.net_spend_micro_usd,
                reserved_micro_usd=p.reserved_micro_usd,
                card_overage_micro_usd=p.card_overage_micro_usd,
                shared_rpm_used=p.shared_rpm_used,
                shared_tpm_used=p.shared_tpm_used,
                shared_rpd_used=p.shared_rpd_used,
                shared_tpd_used=p.shared_tpd_used,
                inflight_siblings=p.inflight_siblings,
                inflight_tokens=p.inflight_tokens,
                cooldown_until_ms=p.cooldown_until_ms,
                minute_epoch_idx=self._now_ms // MINUTE_WINDOW_MS,
                day_epoch_idx=self._now_ms // DAY_WINDOW_MS,
            )
            self._parents[cp.pool_id] = cp
            p_list.append(cp)
        self._parents_tuple: Tuple[ParentPool, ...] = tuple(p_list)

        s_list: List[ChildSlot] = []
        sp_list: List[ParentPool] = []
        self._slots: Dict[str, ChildSlot] = {}
        for s in slots:
            parent_ref = self._parents.get(s.parent_pool_id)
            if parent_ref is None:
                raise ValueError(f'Bilinmeyen parent_pool_id: {s.parent_pool_id}')
            min_off = (
                compute_weyl_phase_offset_ms(s.slot_index, MINUTE_WINDOW_MS)
                if enable_weyl_desync
                else 0
            )
            day_off = (
                compute_weyl_phase_offset_ms(s.slot_index, DAY_WINDOW_MS)
                if enable_weyl_desync
                else 0
            )
            cs = ChildSlot(
                slot_id=s.slot_id,
                parent_pool_id=s.parent_pool_id,
                model_id=s.model_id,
                slot_index=s.slot_index,
                rpm_limit=s.rpm_limit,
                tpm_limit=s.tpm_limit,
                rpd_limit=s.rpd_limit,
                tpd_limit=s.tpd_limit,
                base_reward_bps=s.base_reward_bps,
                urgency_bps=s.urgency_bps,
                unit_cost_micro_usd=s.unit_cost_micro_usd,
                weibull_shape_k=s.weibull_shape_k,
                weibull_scale_hours=s.weibull_scale_hours,
                alpha_weibull=s.alpha_weibull,
                beta_weibull=s.beta_weibull,
                successes_beta=s.successes_beta,
                failures_beta=s.failures_beta,
                weyl_minute_offset_ms=min_off,
                weyl_day_offset_ms=day_off,
                rpm_used=s.rpm_used,
                tpm_used=s.tpm_used,
                rpd_used=s.rpd_used,
                tpd_used=s.tpd_used,
                inflight_requests=s.inflight_requests,
                inflight_tokens=s.inflight_tokens,
                cooldown_until_ms=s.cooldown_until_ms,
                age_hours=s.age_hours,
                minute_epoch_idx=(self._now_ms + min_off) // MINUTE_WINDOW_MS,
                day_epoch_idx=(self._now_ms + day_off) // DAY_WINDOW_MS,
            )
            self._slots[cs.slot_id] = cs
            s_list.append(cs)
            sp_list.append(parent_ref)
        self._slots_tuple: Tuple[ChildSlot, ...] = tuple(s_list)
        self._slot_parents_tuple: Tuple[ParentPool, ...] = tuple(sp_list)

    @property
    def now_ms(self) -> int:
        return self._now_ms

    def get_parent(self, pool_id: str) -> ParentPool:
        return self._parents[pool_id]

    def get_slot(self, slot_id: str) -> ChildSlot:
        return self._slots[slot_id]

    def advance_ms(self, delta_ms: int) -> Dict[str, int]:
        """PR #15 onarimi: 60,000 ms dakika ve 86,400,000 ms gun pencerelerini idempotent devreder."""
        d = _require_exact_int(delta_ms, 'delta_ms')
        if d < 0:
            raise ValueError('delta_ms >= 0 olmalidir')
        if d == 0:
            return {'now_ms': self._now_ms, 'parent_resets': 0, 'slot_minute_resets': 0, 'slot_day_resets': 0}

        now = self._now_ms + d
        self._now_ms = now
        age_step_h = d / 3_600_000.0
        parent_resets = 0
        slot_min_resets = 0
        slot_day_resets = 0

        new_p_min = now // 60_000
        new_p_day = now // 86_400_000
        for p in self._parents_tuple:
            day_rolled = new_p_day > p.day_epoch_idx
            min_rolled = new_p_min > p.minute_epoch_idx
            if day_rolled:
                p.day_epoch_idx = new_p_day
                p.shared_rpd_used = 0
                p.shared_tpd_used = 0
            if day_rolled or min_rolled:
                p.minute_epoch_idx = new_p_min
                p.shared_rpm_used = 0
                p.shared_tpm_used = 0
                parent_resets += 1

        for s in self._slots_tuple:
            s.age_hours += age_step_h
            s_min_epoch = (now + s.weyl_minute_offset_ms) // 60_000
            s_day_epoch = (now + s.weyl_day_offset_ms) // 86_400_000
            day_rolled = s_day_epoch > s.day_epoch_idx
            min_rolled = s_min_epoch > s.minute_epoch_idx
            if day_rolled:
                s.day_epoch_idx = s_day_epoch
                s.rpd_used = 0
                s.tpd_used = 0
                slot_day_resets += 1
            if day_rolled or min_rolled:
                s.minute_epoch_idx = s_min_epoch
                s.rpm_used = 0
                s.tpm_used = 0
                slot_min_resets += 1

        return {
            'now_ms': now,
            'parent_resets': parent_resets,
            'slot_minute_resets': slot_min_resets,
            'slot_day_resets': slot_day_resets,
        }

    def compute_marginal_spillover_bps(
        self,
        parent: ParentPool,
        billable_tokens: int,
        req_weight: int = 1,
    ) -> int:
        """Ust havuz karesel tikaniklik potansiyelinin marjinal kardes bulasma terimi (bps)."""
        rw = 1 if req_weight < 1 else req_weight
        rpm_term = (rw * (parent.shared_rpm_used + 2 * parent.inflight_siblings + 1) * 10_000) // parent.shared_rpm_limit
        tpm_term = ((parent.shared_tpm_used + 2 * parent.inflight_tokens + billable_tokens) * 10_000) // parent.shared_tpm_limit
        return rpm_term + (tpm_term // 2)

    def compute_sync_storm_penalty_bps(self, slot: ChildSlot) -> Tuple[int, int]:
        """Faz-kaydirmali pencere sinirina yakinliktan dogan senkron sifirlanma firtinasi cezasi."""
        phase_pos_ms = (self._now_ms + slot.weyl_minute_offset_ms) % 60_000
        reset_delta_ms = phase_pos_ms if phase_pos_ms <= 30_000 else (60_000 - phase_pos_ms)
        guard = self._sync_guard_ms
        if guard <= 0 or reset_delta_ms >= guard:
            return 0, reset_delta_ms
        return ((guard - reset_delta_ms) * 10_000) // guard, reset_delta_ms

    def compute_individual_whittle_bps(self, slot: ChildSlot, billable_tokens: int) -> int:
        """Bireysel Weibull/Beta RMAB Whittle indeksi W_indiv(i) (bps)."""
        age = slot.age_hours
        shape_k = slot.weibull_shape_k
        alpha_p = slot.alpha_weibull
        beta_p = slot.beta_weibull
        if age <= 0.0 or shape_k <= 0.0 or alpha_p <= 0.0 or beta_p <= 0.0:
            cap_prob = 0.0
            h_rate = 0.0
        else:
            pair = (age, shape_k)
            cached = _POW_CACHE.get(pair)
            if cached is None:
                age_pow = age ** shape_k
                age_pow_m1 = age ** (shape_k - 1.0)
                if len(_POW_CACHE) < 16384:
                    _POW_CACHE[pair] = (age_pow, age_pow_m1)
            else:
                age_pow, age_pow_m1 = cached
            denom = beta_p + age_pow
            ratio = beta_p / denom
            survival = ratio ** alpha_p
            cap_prob = 1.0 - survival
            if cap_prob < 0.0:
                cap_prob = 0.0
            elif cap_prob > 1.0:
                cap_prob = 1.0
            h_rate = (shape_k * alpha_p * age_pow_m1) / denom

        succ = slot.successes_beta
        rel_bps = ((1 + succ) * 10_000) // (2 + succ + slot.failures_beta)
        fail_risk = 1.0 - (rel_bps * 0.0001)
        rpd_hr = 1.0 - (slot.rpd_used + slot.inflight_requests) / float(slot.rpd_limit)
        tpm_hr = 1.0 - (slot.tpm_used + slot.inflight_tokens + billable_tokens) / float(slot.tpm_limit)
        min_hr = rpd_hr if rpd_hr < tpm_hr else tpm_hr
        if min_hr < 0.0:
            min_hr = 0.0

        expected_gain = (
            (slot.base_reward_bps * slot.urgency_bps * 0.0001)
            * cap_prob
            * (rel_bps * 0.0001)
            * (1.0 + 0.20 * _TANH(h_rate))
            * (0.75 + 0.25 * min_hr)
        )
        expected_429_cost = fail_risk * 2_400.0 + (slot.unit_cost_micro_usd * 0.01)
        return int(round(expected_gain - expected_429_cost))

    def _check_gate_status(
        self,
        slot: ChildSlot,
        parent: ParentPool,
        billable: int,
        req_usd: int,
    ) -> Optional[Tuple[str, int]]:
        if parent.net_spend_micro_usd + parent.reserved_micro_usd + req_usd > parent.hard_cap_micro_usd:
            parent.circuit_open_trips += 1
            return 'HARD_CAP_CIRCUIT_OPEN', HARD_CAP_CIRCUIT_OPEN_BPS
        now = self._now_ms
        if now < parent.cooldown_until_ms or now < slot.cooldown_until_ms:
            return 'COOLDOWN_ACTIVE', GATE_BLOCK_BPS
        if 5 * (1 + slot.successes_beta) < (2 + slot.successes_beta + slot.failures_beta):
            return 'BETA_POSTERIOR_QUARANTINE', GATE_BLOCK_BPS
        if parent.shared_rpm_used + parent.inflight_siblings + 1 > parent.shared_rpm_limit:
            return 'PARENT_RPM_CEILING_GUARD', GATE_BLOCK_BPS
        if parent.shared_tpm_used + parent.inflight_tokens + billable > parent.shared_tpm_limit:
            return 'PARENT_TPM_CEILING_GUARD', GATE_BLOCK_BPS
        if parent.shared_rpd_used + parent.inflight_siblings + 1 > parent.shared_rpd_limit:
            return 'PARENT_RPD_CEILING_GUARD', GATE_BLOCK_BPS
        if parent.shared_tpd_used + parent.inflight_tokens + billable > parent.shared_tpd_limit:
            return 'PARENT_TPD_CEILING_GUARD', GATE_BLOCK_BPS
        if slot.rpm_used + slot.inflight_requests + 1 > slot.rpm_limit:
            return 'CHILD_RPM_CEILING_GUARD', GATE_BLOCK_BPS
        if slot.tpm_used + slot.inflight_tokens + billable > slot.tpm_limit:
            return 'CHILD_TPM_CEILING_GUARD', GATE_BLOCK_BPS
        if slot.rpd_used + slot.inflight_requests + 1 > slot.rpd_limit:
            return 'CHILD_RPD_CEILING_GUARD', GATE_BLOCK_BPS
        if slot.tpd_used + slot.inflight_tokens + billable > slot.tpd_limit:
            return 'CHILD_TPD_CEILING_GUARD', GATE_BLOCK_BPS
        return None

    def evaluate_slot(
        self,
        slot_id: str,
        estimated_tokens: int = 1_200,
        reserve_micro_usd: Optional[int] = None,
    ) -> CoupledEvalResult:
        """Eslesmis Whittle indeksi W_coupled(i) ve fail-closed guvenlik kapilarini hesaplar."""
        slot = self._slots[slot_id]
        parent = self._parents[slot.parent_pool_id]
        billable = max(1, _require_exact_int(estimated_tokens, 'estimated_tokens'))
        req_usd = (
            _require_exact_int(reserve_micro_usd, 'reserve_micro_usd')
            if reserve_micro_usd is not None
            else slot.unit_cost_micro_usd
        )
        if req_usd < 0:
            req_usd = 0

        w_indiv = self.compute_individual_whittle_bps(slot, billable)
        spillover = self.compute_marginal_spillover_bps(parent, billable, req_weight=1)
        sync_pen, reset_delta = self.compute_sync_storm_penalty_bps(slot)
        w_coupled = (
            w_indiv
            - (self._lambda_parent_bps * spillover) // 10_000
            - (self._mu_sync_bps * sync_pen) // 10_000
        )

        gate_block = self._check_gate_status(slot, parent, billable, req_usd)
        if gate_block is not None:
            st_code, floor_bps = gate_block
            return CoupledEvalResult(
                slot_id=slot.slot_id,
                parent_pool_id=parent.pool_id,
                admissible=False,
                status=st_code,
                w_coupled_bps=floor_bps,
                w_indiv_bps=w_indiv,
                marginal_spillover_bps=spillover,
                sync_storm_penalty_bps=sync_pen,
                reset_delta_ms=reset_delta,
            )

        if w_coupled <= 0:
            return CoupledEvalResult(
                slot_id=slot.slot_id,
                parent_pool_id=parent.pool_id,
                admissible=False,
                status='PASSIVE_SUBSIDY_DOMINATES',
                w_coupled_bps=w_coupled,
                w_indiv_bps=w_indiv,
                marginal_spillover_bps=spillover,
                sync_storm_penalty_bps=sync_pen,
                reset_delta_ms=reset_delta,
            )

        return CoupledEvalResult(
            slot_id=slot.slot_id,
            parent_pool_id=parent.pool_id,
            admissible=True,
            status='ADMISSIBLE',
            w_coupled_bps=w_coupled,
            w_indiv_bps=w_indiv,
            marginal_spillover_bps=spillover,
            sync_storm_penalty_bps=sync_pen,
            reset_delta_ms=reset_delta,
        )

    def select_best_slot(self, estimated_tokens: int = 1_200) -> Optional[CoupledEvalResult]:
        best: Optional[CoupledEvalResult] = None
        for s in self._slots_tuple:
            ev = self.evaluate_slot(s.slot_id, estimated_tokens=estimated_tokens)
            if ev.admissible and (best is None or ev.w_coupled_bps > best.w_coupled_bps):
                best = ev
        return best

    def _select_wave_indices_in_place(self, wave_concurrency: int, billable: int) -> List[int]:
        """Sifir gecici kira nesnesi ayirarak dalga icindeki M kardes yuvayi atomik rezerve eder."""
        chosen: List[int] = []
        slots_tup = self._slots_tuple
        sp_tup = self._slot_parents_tuple
        n_slots = len(slots_tup)
        w_indiv_arr: List[Optional[int]] = [None] * n_slots
        sync_arr: List[int] = [0] * n_slots
        lam = self._lambda_parent_bps
        mu = self._mu_sync_bps
        guard = self._sync_guard_ms
        now = self._now_ms

        for _ in range(wave_concurrency):
            best_slot: Optional[ChildSlot] = None
            best_parent: Optional[ParentPool] = None
            best_idx = -1
            best_score = 0
            for idx in range(n_slots):
                s = slots_tup[idx]
                p = sp_tup[idx]
                req_usd = s.unit_cost_micro_usd
                if p.net_spend_micro_usd + p.reserved_micro_usd + req_usd > p.hard_cap_micro_usd:
                    p.circuit_open_trips += 1
                    continue
                if now < p.cooldown_until_ms or now < s.cooldown_until_ms:
                    continue
                succ = s.successes_beta
                if 5 * (1 + succ) < (2 + succ + s.failures_beta):
                    continue
                p_inf = p.inflight_siblings
                if p.shared_rpm_used + p_inf + 1 > p.shared_rpm_limit:
                    continue
                p_inf_tok = p.inflight_tokens
                if p.shared_tpm_used + p_inf_tok + billable > p.shared_tpm_limit:
                    continue
                if p.shared_rpd_used + p_inf + 1 > p.shared_rpd_limit:
                    continue
                if p.shared_tpd_used + p_inf_tok + billable > p.shared_tpd_limit:
                    continue
                s_inf = s.inflight_requests
                if s.rpm_used + s_inf + 1 > s.rpm_limit:
                    continue
                s_inf_tok = s.inflight_tokens
                if s.tpm_used + s_inf_tok + billable > s.tpm_limit:
                    continue
                if s.rpd_used + s_inf + 1 > s.rpd_limit:
                    continue
                if s.tpd_used + s_inf_tok + billable > s.tpd_limit:
                    continue

                w_ind = w_indiv_arr[idx]
                if w_ind is None:
                    w_ind = self.compute_individual_whittle_bps(s, billable)
                    w_indiv_arr[idx] = w_ind
                    if guard > 0:
                        ph = (now + s.weyl_minute_offset_ms) % 60_000
                        rd = ph if ph <= 30_000 else (60_000 - ph)
                        sync_arr[idx] = ((guard - rd) * 10_000) // guard if rd < guard else 0
                    else:
                        sync_arr[idx] = 0

                if w_ind <= best_score and lam >= 0 and mu >= 0:
                    continue

                rpm_term = ((p.shared_rpm_used + 2 * p_inf + 1) * 10_000) // p.shared_rpm_limit
                tpm_term = ((p.shared_tpm_used + 2 * p_inf_tok + billable) * 10_000) // p.shared_tpm_limit
                spill = rpm_term + (tpm_term // 2)
                w_coup = w_ind - (lam * spill) // 10_000 - (mu * sync_arr[idx]) // 10_000
                if w_coup > best_score:
                    best_score = w_coup
                    best_slot = s
                    best_parent = p
                    best_idx = idx

            if best_slot is None or best_parent is None:
                break

            best_parent.inflight_siblings += 1
            best_parent.inflight_tokens += billable
            best_parent.reserved_micro_usd += best_slot.unit_cost_micro_usd
            best_slot.inflight_requests += 1
            best_slot.inflight_tokens += billable
            w_indiv_arr[best_idx] = None
            chosen.append(best_idx)

        return chosen

    def select_and_reserve_wave(
        self,
        wave_concurrency: int,
        estimated_tokens: int = 1_200,
    ) -> List[HierQuotaLease]:
        """Dalga icindeki M kardes istegi kisa-devre kapilariyla atomik rezerve eder."""
        billable = max(1, estimated_tokens)
        chosen_indices = self._select_wave_indices_in_place(wave_concurrency, billable)
        leases: List[HierQuotaLease] = []
        now = self._now_ms
        for idx in chosen_indices:
            s = self._slots_tuple[idx]
            self._seq += 1
            lid = f'crw-lease-{self._seq}'
            lease = HierQuotaLease(
                lease_id=lid,
                slot_id=s.slot_id,
                parent_pool_id=s.parent_pool_id,
                reserved_tokens=billable,
                reserved_micro_usd=s.unit_cost_micro_usd,
                created_ms=now,
            )
            self._leases[lid] = lease
            leases.append(lease)
        return leases

    def reserve(
        self,
        slot_id: str,
        estimated_tokens: int = 1_200,
        reserve_micro_usd: Optional[int] = None,
    ) -> Optional[HierQuotaLease]:
        ev = self.evaluate_slot(slot_id, estimated_tokens=estimated_tokens, reserve_micro_usd=reserve_micro_usd)
        if not ev.admissible:
            return None
        slot = self._slots[slot_id]
        parent = self._parents[slot.parent_pool_id]
        billable = max(1, estimated_tokens)
        req_usd = max(0, reserve_micro_usd if reserve_micro_usd is not None else slot.unit_cost_micro_usd)

        self._seq += 1
        lid = f'crw-lease-{self._seq}'
        parent.inflight_siblings += 1
        parent.inflight_tokens += billable
        parent.reserved_micro_usd += req_usd
        slot.inflight_requests += 1
        slot.inflight_tokens += billable

        lease = HierQuotaLease(
            lease_id=lid,
            slot_id=slot.slot_id,
            parent_pool_id=parent.pool_id,
            reserved_tokens=billable,
            reserved_micro_usd=req_usd,
            created_ms=self._now_ms,
        )
        self._leases[lid] = lease
        return lease

    def settle(
        self,
        lease_id: str,
        actual_tokens: int,
        http_status: int,
        actual_spend_micro_usd: Optional[int] = None,
        cooldown_ms: int = 0,
        propagate_sibling_lock: bool = False,
        event_captured: bool = False,
    ) -> Dict[str, Any]:
        lease = self._leases.get(lease_id)
        if lease is None or lease.settled:
            return {'lease_id': lease_id, 'already_settled': True}
        lease.settled = True
        del self._leases[lease_id]
        slot = self._slots[lease.slot_id]
        parent = self._parents[lease.parent_pool_id]

        parent.inflight_siblings = max(0, parent.inflight_siblings - 1)
        parent.inflight_tokens = max(0, parent.inflight_tokens - lease.reserved_tokens)
        parent.reserved_micro_usd = max(0, parent.reserved_micro_usd - lease.reserved_micro_usd)
        slot.inflight_requests = max(0, slot.inflight_requests - 1)
        slot.inflight_tokens = max(0, slot.inflight_tokens - lease.reserved_tokens)

        tok_used = max(0, actual_tokens)
        settled_usd = (
            max(0, min(lease.reserved_micro_usd, actual_spend_micro_usd))
            if actual_spend_micro_usd is not None
            else (lease.reserved_micro_usd if 200 <= http_status < 300 else 0)
        )

        if 200 <= http_status < 300:
            parent.shared_rpm_used += 1
            parent.shared_rpd_used += 1
            parent.shared_tpm_used += tok_used
            parent.shared_tpd_used += tok_used
            parent.net_spend_micro_usd += settled_usd
            if parent.net_spend_micro_usd > parent.hard_cap_micro_usd:
                parent.card_overage_micro_usd = parent.net_spend_micro_usd - parent.hard_cap_micro_usd

            slot.rpm_used += 1
            slot.rpd_used += 1
            slot.tpm_used += tok_used
            slot.tpd_used += tok_used
            slot.successes_beta += 1
            slot.beta_weibull += max(0.01, slot.age_hours) ** slot.weibull_shape_k
            if event_captured:
                slot.alpha_weibull += 1.0
            slot.age_hours = 0.0
        else:
            slot.failures_beta += 1
            if cooldown_ms > 0:
                target_cd = self._now_ms + cooldown_ms
                if target_cd > slot.cooldown_until_ms:
                    slot.cooldown_until_ms = target_cd
                if propagate_sibling_lock:
                    parent.sibling_contagion_events += 1
                    if target_cd > parent.cooldown_until_ms:
                        parent.cooldown_until_ms = target_cd
                    for sib in self._slots_tuple:
                        if sib.parent_pool_id == parent.pool_id and target_cd > sib.cooldown_until_ms:
                            sib.cooldown_until_ms = target_cd

        return {
            'lease_id': lease_id,
            'slot_id': slot.slot_id,
            'parent_pool_id': parent.pool_id,
            'http_status': http_status,
            'net_spend_micro_usd': parent.net_spend_micro_usd,
            'card_overage_micro_usd': parent.card_overage_micro_usd,
        }


def build_default_hierarchy() -> Tuple[Tuple[ParentPool, ...], Tuple[ChildSlot, ...]]:
    """AlpLab 2-ust-havuz x 4-kardes-yuva (K=8) referans topolojisi."""
    parents = (
        ParentPool(
            pool_id='parent_nat_ip_alpha',
            shared_rpm_limit=2,
            shared_tpm_limit=16_000,
            shared_rpd_limit=180,
            shared_tpd_limit=300_000,
            hard_cap_micro_usd=11_000_000,  # 11.00 USD hibe tavan sigortasi
        ),
        ParentPool(
            pool_id='parent_org_family_beta',
            shared_rpm_limit=2,
            shared_tpm_limit=20_000,
            shared_rpd_limit=200,
            shared_tpd_limit=360_000,
            hard_cap_micro_usd=11_000_000,  # 11.00 USD hibe tavan sigortasi
        ),
    )
    slots = (
        ChildSlot('slot_a0', 'parent_nat_ip_alpha', 'qwen/qwen3.8-27b', 0, 2, 8_000, 60, 100_000, 14_500, 12_500, 12_000, 1.75, 3.8, 2.0, 16.0),
        ChildSlot('slot_a1', 'parent_nat_ip_alpha', 'openai/gpt-oss-120b', 1, 2, 8_000, 60, 100_000, 14_200, 12_200, 12_000, 1.70, 4.0, 2.0, 18.0),
        ChildSlot('slot_a2', 'parent_nat_ip_alpha', 'openai/gpt-oss-20b', 2, 2, 8_000, 60, 100_000, 13_800, 12_000, 12_000, 1.65, 4.2, 2.0, 20.0),
        ChildSlot('slot_a3', 'parent_nat_ip_alpha', 'llama-prompt-guard-86m', 3, 2, 12_000, 80, 140_000, 13_400, 11_800, 12_000, 1.60, 4.5, 2.0, 22.0),
        ChildSlot('slot_b0', 'parent_org_family_beta', 'gemma-4-31b-it:free', 4, 2, 12_000, 70, 120_000, 12_800, 11_600, 10_000, 1.55, 4.6, 2.0, 24.0),
        ChildSlot('slot_b1', 'parent_org_family_beta', 'mistral-small-3.2:free', 5, 2, 12_000, 70, 120_000, 12_500, 11_400, 10_000, 1.50, 4.8, 2.0, 26.0),
        ChildSlot('slot_b2', 'parent_org_family_beta', 'deepseek-r1-distill:free', 6, 2, 12_000, 70, 120_000, 12_200, 11_200, 10_000, 1.50, 5.0, 2.0, 28.0),
        ChildSlot('slot_b3', 'parent_org_family_beta', 'phi-4-reasoning:free', 7, 2, 12_000, 70, 120_000, 11_900, 11_000, 10_000, 1.45, 5.2, 2.0, 30.0),
    )
    return parents, slots


def verify_pr15_window_rollover_fix() -> Dict[str, Any]:
    """drift-watch PR #15 advance_ms(delta_ms) 60,000 ms ve 86,400,000 ms sifirlama kaniti."""
    parents, slots = build_default_hierarchy()
    eng = CoupledResetWhittleEngine(parents, slots, now_ms=1_796_342_400_000)
    lease = eng.reserve('slot_a0', estimated_tokens=1_000)
    assert lease is not None
    eng.settle(lease.lease_id, actual_tokens=1_000, http_status=200, event_captured=True)

    s0 = eng.get_slot('slot_a0')
    p0 = eng.get_parent('parent_nat_ip_alpha')
    assert s0.rpm_used == 1 and s0.rpd_used == 1
    assert p0.shared_rpm_used == 1 and p0.shared_rpd_used == 1

    eng.advance_ms(0)
    assert s0.rpm_used == 1 and s0.tpm_used == 1_000 and s0.rpd_used == 1 and s0.tpd_used == 1_000

    eng.advance_ms(MINUTE_WINDOW_MS)
    min_reset_ok = (s0.rpm_used == 0 and s0.tpm_used == 0 and s0.rpd_used == 1 and s0.tpd_used == 1_000)
    parent_min_ok = (p0.shared_rpm_used == 0 and p0.shared_tpm_used == 0 and p0.shared_rpd_used == 1)

    eng.advance_ms(DAY_WINDOW_MS)
    day_reset_ok = (s0.rpm_used == 0 and s0.tpm_used == 0 and s0.rpd_used == 0 and s0.tpd_used == 0)
    parent_day_ok = (p0.shared_rpm_used == 0 and p0.shared_rpd_used == 0 and p0.shared_tpd_used == 0)

    offsets = [eng.get_slot(f'slot_{g}{i}').weyl_minute_offset_ms for g in ('a', 'b') for i in range(4)]
    assert len(set(offsets)) == len(offsets), 'Weyl faz ofsetleri benzersiz olmalidir'

    return {
        'idempotent_zero_ms': True,
        'minute_60000ms_rollover_ok': min_reset_ok and parent_min_ok,
        'day_86400000ms_rollover_ok': day_reset_ok and parent_day_ok,
        'unique_weyl_minute_offsets_ms': offsets,
    }


def run_480h_coupled_reset_monte_carlo(
    n_seeds: int = 200,
    horizon_hours: int = 480,
    wave_concurrency: int = 4,
) -> Dict[str, Any]:
    """480 saatlik (N=200 CRN tohum) Monte Carlo kiyaslamasi: P0 vs P1 vs P2."""
    seeds = _require_exact_int(n_seeds, 'n_seeds')
    horizon = _require_exact_int(horizon_hours, 'horizon_hours')
    wave_m = _require_exact_int(wave_concurrency, 'wave_concurrency')

    policies = ('P0_NAIVE_GREEDY', 'P1_UNCOUPLED_WHITTLE', 'P2_COUPLED_RESET_WHITTLE')
    agg: Dict[str, Dict[str, float]] = {
        pol: {
            'net_utility_usd': 0.0,
            'http_429_count': 0.0,
            'sibling_contagion_events': 0.0,
            'completed_captures': 0.0,
            'dispatched_calls': 0.0,
            'hard_cap_circuit_trips': 0.0,
            'card_overage_usd': 0.0,
        }
        for pol in policies
    }

    base_parents, base_slots = build_default_hierarchy()
    n_slots = len(base_slots)
    n_parents = len(base_parents)
    pid_to_idx = {p.pool_id: i for i, p in enumerate(base_parents)}
    slot_p_idx = [pid_to_idx[s.parent_pool_id] for s in base_slots]
    p_sib_indices = [[i for i in range(n_slots) if slot_p_idx[i] == p_i] for p_i in range(n_parents)]
    true_scales = [s.weibull_scale_hours for s in base_slots]
    true_shapes = [s.weibull_shape_k for s in base_slots]
    reward_urg_arr = [(s.base_reward_bps * s.urgency_bps) * 0.0001 for s in base_slots]
    cost_bps_arr = [s.unit_cost_micro_usd * 0.01 for s in base_slots]
    greedy_order = tuple(
        sorted(
            range(n_slots),
            key=lambda idx: base_slots[idx].base_reward_bps * base_slots[idx].urgency_bps,
            reverse=True,
        )
    )
    exp_fn = math.exp
    inv_seeds = 1.0 / float(seeds)
    p_cap_cache: Dict[Tuple[int, float], Tuple[float, float]] = {}

    for seed_idx in range(seeds):
        rng = random.Random(20261204 + seed_idx * 1_009)
        total_draws = horizon * n_slots * 2
        rand_fn = rng.random
        crn_flat = [rand_fn() for _ in range(total_draws)]

        for pol in policies:
            is_p2 = (pol == 'P2_COUPLED_RESET_WHITTLE')
            eng = CoupledResetWhittleEngine(
                base_parents,
                base_slots,
                now_ms=1_796_342_400_000,
                lambda_parent_bps=800 if is_p2 else 0,
                mu_sync_bps=500 if is_p2 else 0,
                sync_guard_ms=DEFAULT_SYNC_GUARD_MS,
                enable_weyl_desync=is_p2,
            )
            slots_tup = eng._slots_tuple
            parents_tup = eng._parents_tuple
            select_wave_fn = eng._select_wave_indices_in_place
            indiv_fn = eng.compute_individual_whittle_bps

            net_utility_bps_sum = 0.0
            c_429 = 0
            captures = 0
            dispatched = 0

            for step_h in range(horizon):
                if step_h > 0:
                    now_ms = eng._now_ms + 3_600_000
                    eng._now_ms = now_ms
                    new_p_min = now_ms // 60_000
                    new_p_day = now_ms // 86_400_000
                    for pr_step in parents_tup:
                        if new_p_day > pr_step.day_epoch_idx:
                            pr_step.day_epoch_idx = new_p_day
                            pr_step.shared_rpd_used = 0
                            pr_step.shared_tpd_used = 0
                            pr_step.minute_epoch_idx = new_p_min
                            pr_step.shared_rpm_used = 0
                            pr_step.shared_tpm_used = 0
                        elif new_p_min > pr_step.minute_epoch_idx:
                            pr_step.minute_epoch_idx = new_p_min
                            pr_step.shared_rpm_used = 0
                            pr_step.shared_tpm_used = 0
                    for sl_step in slots_tup:
                        sl_step.age_hours += 1.0
                        s_min_ep = (now_ms + sl_step.weyl_minute_offset_ms) // 60_000
                        s_day_ep = (now_ms + sl_step.weyl_day_offset_ms) // 86_400_000
                        if s_day_ep > sl_step.day_epoch_idx:
                            sl_step.day_epoch_idx = s_day_ep
                            sl_step.rpd_used = 0
                            sl_step.tpd_used = 0
                            sl_step.minute_epoch_idx = s_min_ep
                            sl_step.rpm_used = 0
                            sl_step.tpm_used = 0
                        elif s_min_ep > sl_step.minute_epoch_idx:
                            sl_step.minute_epoch_idx = s_min_ep
                            sl_step.rpm_used = 0
                            sl_step.tpm_used = 0
                else:
                    now_ms = eng._now_ms

                base_draw_idx = step_h * n_slots * 2

                if is_p2:
                    selected_indices = select_wave_fn(wave_m, 1_200)
                elif pol == 'P0_NAIVE_GREEDY':
                    selected_indices = []
                    for s_idx in greedy_order:
                        if len(selected_indices) >= wave_m:
                            break
                        sl = slots_tup[s_idx]
                        pr = parents_tup[slot_p_idx[s_idx]]
                        if now_ms < sl.cooldown_until_ms or now_ms < pr.cooldown_until_ms:
                            continue
                        if pr.net_spend_micro_usd + pr.reserved_micro_usd + sl.unit_cost_micro_usd > pr.hard_cap_micro_usd:
                            pr.circuit_open_trips += 1
                            continue
                        pr.reserved_micro_usd += sl.unit_cost_micro_usd
                        selected_indices.append(s_idx)
                else:
                    scored: List[Tuple[int, int]] = []
                    for s_idx in range(n_slots):
                        sl = slots_tup[s_idx]
                        pr = parents_tup[slot_p_idx[s_idx]]
                        if now_ms < sl.cooldown_until_ms or now_ms < pr.cooldown_until_ms:
                            continue
                        if pr.net_spend_micro_usd + pr.reserved_micro_usd + sl.unit_cost_micro_usd > pr.hard_cap_micro_usd:
                            pr.circuit_open_trips += 1
                            continue
                        if sl.rpm_used + 1 > sl.rpm_limit or sl.rpd_used + 1 > sl.rpd_limit:
                            continue
                        w_ind = indiv_fn(sl, 1_200)
                        if w_ind > 0:
                            scored.append((w_ind, s_idx))
                    scored.sort(reverse=True)
                    selected_indices = []
                    for _, s_idx in scored[:wave_m]:
                        sl = slots_tup[s_idx]
                        pr = parents_tup[slot_p_idx[s_idx]]
                        if pr.net_spend_micro_usd + pr.reserved_micro_usd + sl.unit_cost_micro_usd <= pr.hard_cap_micro_usd:
                            pr.reserved_micro_usd += sl.unit_cost_micro_usd
                            selected_indices.append(s_idx)

                if not selected_indices:
                    continue

                p_counts = [0] * n_parents
                for s_idx in selected_indices:
                    p_counts[slot_p_idx[s_idx]] += 1

                for s_idx in selected_indices:
                    dispatched += 1
                    sl = slots_tup[s_idx]
                    p_idx = slot_p_idx[s_idx]
                    pr = parents_tup[p_idx]
                    u_429 = crn_flat[base_draw_idx + 2 * s_idx]
                    u_cap = crn_flat[base_draw_idx + 2 * s_idx + 1]

                    same_parent_conc = p_counts[p_idx]
                    phase_pos = (now_ms + sl.weyl_minute_offset_ms) % 60_000
                    r_delta_ms = phase_pos if phase_pos <= 30_000 else (60_000 - phase_pos)
                    in_sync_storm = (r_delta_ms == 0 and same_parent_conc >= 2)

                    if same_parent_conc > pr.shared_rpm_limit:
                        overload = same_parent_conc - pr.shared_rpm_limit
                        p_429 = 0.42 + 0.22 * overload + (0.18 if in_sync_storm else 0.0)
                        if p_429 > 0.92:
                            p_429 = 0.92
                    elif in_sync_storm:
                        p_429 = 0.26
                    else:
                        p_429 = 0.020

                    unit_usd = sl.unit_cost_micro_usd
                    if is_p2:
                        pr.inflight_siblings -= 1
                        pr.inflight_tokens -= 1_200
                        sl.inflight_requests -= 1
                        sl.inflight_tokens -= 1_200
                    pr.reserved_micro_usd -= unit_usd
                    if pr.reserved_micro_usd < 0:
                        pr.reserved_micro_usd = 0

                    if u_429 < p_429:
                        c_429 += 1
                        net_utility_bps_sum -= 7_500.0
                        contagion = same_parent_conc > pr.shared_rpm_limit or in_sync_storm
                        cd_ms = 7_200_000 if contagion else 3_600_000
                        sl.failures_beta += 1
                        target_cd = now_ms + cd_ms
                        if target_cd > sl.cooldown_until_ms:
                            sl.cooldown_until_ms = target_cd
                        if contagion:
                            pr.sibling_contagion_events += 1
                            if target_cd > pr.cooldown_until_ms:
                                pr.cooldown_until_ms = target_cd
                            for sib_i in p_sib_indices[p_idx]:
                                sib = slots_tup[sib_i]
                                if target_cd > sib.cooldown_until_ms:
                                    sib.cooldown_until_ms = target_cd
                    else:
                        age_eff = 0.01 if sl.age_hours < 0.01 else sl.age_hours
                        cap_key = (s_idx, age_eff)
                        cap_entry = p_cap_cache.get(cap_key)
                        if cap_entry is None:
                            true_ch = (age_eff / true_scales[s_idx]) ** true_shapes[s_idx]
                            p_capture = 1.0 - exp_fn(-25.0 if true_ch > 25.0 else -true_ch)
                            age_eff_pow = age_eff ** sl.weibull_shape_k
                            p_cap_cache[cap_key] = (p_capture, age_eff_pow)
                        else:
                            p_capture, age_eff_pow = cap_entry
                        captured = u_cap < p_capture
                        if captured:
                            captures += 1
                            net_utility_bps_sum += reward_urg_arr[s_idx]
                        net_utility_bps_sum -= cost_bps_arr[s_idx]

                        pr.shared_rpm_used += 1
                        pr.shared_rpd_used += 1
                        pr.shared_tpm_used += 1_200
                        pr.shared_tpd_used += 1_200
                        pr.net_spend_micro_usd += unit_usd
                        if pr.net_spend_micro_usd > pr.hard_cap_micro_usd:
                            pr.card_overage_micro_usd = pr.net_spend_micro_usd - pr.hard_cap_micro_usd
                        sl.rpm_used += 1
                        sl.rpd_used += 1
                        sl.tpm_used += 1_200
                        sl.tpd_used += 1_200
                        sl.successes_beta += 1
                        sl.beta_weibull += age_eff_pow
                        if captured:
                            sl.alpha_weibull += 1.0
                        sl.age_hours = 0.0

            contagion_sum = sum(p.sibling_contagion_events for p in parents_tup)
            trips_sum = sum(p.circuit_open_trips for p in parents_tup)
            overage_micro_sum = sum(p.card_overage_micro_usd for p in parents_tup)

            agg[pol]['net_utility_usd'] += (net_utility_bps_sum / 10_000.0) * inv_seeds
            agg[pol]['http_429_count'] += c_429 * inv_seeds
            agg[pol]['sibling_contagion_events'] += contagion_sum * inv_seeds
            agg[pol]['completed_captures'] += captures * inv_seeds
            agg[pol]['dispatched_calls'] += dispatched * inv_seeds
            agg[pol]['hard_cap_circuit_trips'] += trips_sum * inv_seeds
            agg[pol]['card_overage_usd'] += (overage_micro_sum / 1_000_000.0) * inv_seeds

    p0 = agg['P0_NAIVE_GREEDY']
    p1 = agg['P1_UNCOUPLED_WHITTLE']
    p2 = agg['P2_COUPLED_RESET_WHITTLE']

    return {
        'n_seeds': seeds,
        'horizon_hours': horizon,
        'wave_concurrency': wave_m,
        'policies': {
            pol: {k: round(v, 4) for k, v in metrics.items()}
            for pol, metrics in agg.items()
        },
        'comparisons': {
            'p2_vs_p1_net_utility_gain_usd': round(p2['net_utility_usd'] - p1['net_utility_usd'], 4),
            'p2_vs_p1_net_utility_gain_pct': round(
                (p2['net_utility_usd'] - p1['net_utility_usd']) / max(1e-9, abs(p1['net_utility_usd'])) * 100.0,
                2,
            ),
            'p2_vs_p0_net_utility_gain_pct': round(
                (p2['net_utility_usd'] - p0['net_utility_usd']) / max(1e-9, abs(p0['net_utility_usd'])) * 100.0,
                2,
            ),
            'p2_vs_p1_http_429_reduction_pct': round(
                (1.0 - p2['http_429_count'] / max(1e-9, p1['http_429_count'])) * 100.0,
                2,
            ),
            'p2_vs_p0_http_429_reduction_pct': round(
                (1.0 - p2['http_429_count'] / max(1e-9, p0['http_429_count'])) * 100.0,
                2,
            ),
            'p2_vs_p1_contagion_reduction_pct': round(
                (1.0 - p2['sibling_contagion_events'] / max(1e-9, p1['sibling_contagion_events'])) * 100.0,
                2,
            ),
            'p2_card_overage_usd': round(p2['card_overage_usd'], 6),
        },
    }


def _load_self_source() -> str:
    if '__file__' in globals() and __file__ != '<stdin>':
        fp = pathlib.Path(__file__)
        if fp.is_file():
            return fp.read_text(encoding='utf-8')
    parts = [__doc__ or '']
    mod = sys.modules[__name__]
    for _, obj in inspect.getmembers(mod):
        if getattr(obj, '__module__', None) == __name__:
            doc = getattr(obj, '__doc__', None)
            if isinstance(doc, str):
                parts.append(doc)
    return '\n'.join(parts)


def run_self_verification() -> Dict[str, Any]:
    """Birim testleri, PR #15 pencere testi, hard-cap testi ve 480s N=200 CRN simulasyonunu kosturur."""
    t_start = time.perf_counter()
    src_text = _load_self_source()
    assert chr(36) not in src_text, 'KURAL-3 ihlali: chr(36) bulundu'

    pr15_check = verify_pr15_window_rollover_fix()
    assert pr15_check['minute_60000ms_rollover_ok']
    assert pr15_check['day_86400000ms_rollover_ok']

    parents, slots = build_default_hierarchy()
    parents[0].hard_cap_micro_usd = 80_000
    parents[0].net_spend_micro_usd = 50_000
    eng_cap = CoupledResetWhittleEngine(parents, slots)
    ev_open = eng_cap.evaluate_slot('slot_a0', estimated_tokens=1_000, reserve_micro_usd=40_000)
    assert not ev_open.admissible and ev_open.status == 'HARD_CAP_CIRCUIT_OPEN'
    assert eng_cap.reserve('slot_a0', estimated_tokens=1_000, reserve_micro_usd=40_000) is None

    parents2, slots2 = build_default_hierarchy()
    eng_m = CoupledResetWhittleEngine(parents2, slots2, lambda_parent_bps=800, mu_sync_bps=500)
    eng_m.get_slot('slot_a1').age_hours = 8.0
    ev_s0 = eng_m.evaluate_slot('slot_a1', estimated_tokens=1_000)
    eng_m.get_slot('slot_a0').age_hours = 8.0
    lease_s0 = eng_m.reserve('slot_a0', estimated_tokens=1_000)
    assert lease_s0 is not None
    ev_s1 = eng_m.evaluate_slot('slot_a1', estimated_tokens=1_000)
    assert ev_s1.marginal_spillover_bps > ev_s0.marginal_spillover_bps
    assert ev_s1.w_coupled_bps < ev_s0.w_coupled_bps

    mc = run_480h_coupled_reset_monte_carlo(n_seeds=200, horizon_hours=480, wave_concurrency=4)
    assert mc['comparisons']['p2_card_overage_usd'] == 0.0, f'overage: {mc}'
    assert mc['comparisons']['p2_vs_p1_net_utility_gain_usd'] > 0.0, f'gain: {mc}'
    assert mc['comparisons']['p2_vs_p1_http_429_reduction_pct'] > 70.0, f'429_red: {mc}'
    assert mc['policies']['P2_COUPLED_RESET_WHITTLE']['sibling_contagion_events'] == 0.0, f'contagion: {mc}'

    elapsed_s = round(time.perf_counter() - t_start, 3)
    out = {
        'module': 'coupled_reset_whittle_hier_guard.py',
        'work_item': 'IS-AMAHMUT-C22B7E',
        'elapsed_sec': elapsed_s,
        'chr36_count': src_text.count(chr(36)),
        'sha256_checked_text': hashlib.sha256(src_text.encode('utf-8')).hexdigest(),
        'pr15_window_rollover_verification': pr15_check,
        'hard_cap_circuit_check': {
            'status': ev_open.status,
            'w_coupled_bps': ev_open.w_coupled_bps,
        },
        'spillover_monotonicity_check': {
            'w_coupled_inflight_0_bps': ev_s0.w_coupled_bps,
            'w_coupled_inflight_1_bps': ev_s1.w_coupled_bps,
            'spillover_inflight_0_bps': ev_s0.marginal_spillover_bps,
            'spillover_inflight_1_bps': ev_s1.marginal_spillover_bps,
        },
        'monte_carlo_480h_crn200': mc,
    }
    rendered = json.dumps(out, indent=2)
    assert chr(36) not in rendered
    return out


__all__ = [
    'BPS_SCALE',
    'ChildSlot',
    'CoupledEvalResult',
    'CoupledResetWhittleEngine',
    'DAY_WINDOW_MS',
    'DEFAULT_SYNC_GUARD_MS',
    'GATE_BLOCK_BPS',
    'HARD_CAP_CIRCUIT_OPEN_BPS',
    'HOUR_MS',
    'HierQuotaLease',
    'MINUTE_WINDOW_MS',
    'ParentPool',
    'WEYL_DAY_STEP_MS',
    'WEYL_MINUTE_STEP_MS',
    'bayesian_weibull_capture_and_hazard',
    'build_default_hierarchy',
    'compute_weyl_phase_offset_ms',
    'run_480h_coupled_reset_monte_carlo',
    'run_self_verification',
    'verify_pr15_window_rollover_fix',
]


if __name__ == '__main__':
    print(json.dumps(run_self_verification(), indent=2))
