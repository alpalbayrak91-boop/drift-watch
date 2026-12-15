# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Coupled Multi-Window Grant & Bounty Scheduler under Stochastic Outage Hazard.

Resolves the Bellman Window-Assignment State-Collapse defect (BLG-OM-73F6D1D7)
for autonomous R&D labs operating under coupled multi-clock rolling quota
windows (5h burst cap C_5h, 24h rolling daily cap C_24h, and 7d weekly cap C_7d
in integer micro_usd or integer request tokens), and provides exact rational
payout/cliff verifiers for 2026-12-15 KONU-5 radar targets (Brave Software
HackerOne Bug Bounty, Resend Free-Forever, Clerk Hobby Forever-Free, and PG17
TRT-07660EDC pre-update fencing token barrier scoring).

Strict hygiene:
  - Zero ASCII-36 characters anywhere (strictly USD or micro_usd).
  - Zero assert statements (python3 -O -W error clean).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import itertools
from typing import Dict, List, Optional, Sequence, Tuple, Union

SCHEDULER_VERSION = "1.0.0"

_ALLOWED_CURRENCY_UNITS = ("USD", "micro_usd")
_FORBIDDEN_CURRENCY_CODEPOINTS = frozenset((36, 163, 165, 8364))
_FORBIDDEN_CURRENCY_TOKENS = ("EUR", "GBP", "JPY", "CHF", "CNY")

RationalInput = Union[Fraction, int, Tuple[int, int], str]


def _require_strict_int(value: object, field_name: str) -> int:
    """Validate that value is a strict Python int (rejecting bool and float)."""
    if isinstance(value, bool) or not isinstance(value, int):
        raise ValueError(f"{field_name} must be a strict int, got {type(value).__name__}")
    return value


def validate_no_forbidden_currency_symbols(text: str, field_name: str) -> str:
    """Reject empty strings or strings containing forbidden currency codepoints."""
    if not isinstance(text, str):
        raise ValueError(f"{field_name} must be str, got {type(text).__name__}")
    for ch in text:
        if ord(ch) in _FORBIDDEN_CURRENCY_CODEPOINTS:
            raise ValueError(
                f"{field_name} contains forbidden currency codepoint ord={ord(ch)}; "
                "use USD or micro_usd only"
            )
    stripped = text.strip()
    if not stripped:
        raise ValueError(f"{field_name} must not be empty")
    return stripped


def validate_currency_unit(currency: str) -> str:
    """Fail-closed validation allowing only 'USD' or 'micro_usd'."""
    cleaned = validate_no_forbidden_currency_symbols(currency, "currency")
    upper = cleaned.upper()
    for tok in _FORBIDDEN_CURRENCY_TOKENS:
        if tok in upper:
            raise ValueError(f"Unsupported non-USD currency token in {cleaned!r}")
    if cleaned not in _ALLOWED_CURRENCY_UNITS:
        raise ValueError(
            f"currency must be one of {_ALLOWED_CURRENCY_UNITS}, got {cleaned!r}"
        )
    return cleaned


def to_exact_probability_fraction(value: RationalInput, field_name: str) -> Fraction:
    """Convert exact rational input into a validated probability in [0, 1]."""
    if isinstance(value, bool) or isinstance(value, float):
        raise ValueError(
            f"{field_name} must be exact Fraction, int, (num, den) tuple, or rational str; "
            f"got {type(value).__name__}"
        )
    if isinstance(value, Fraction):
        frac = value
    elif isinstance(value, int):
        frac = Fraction(value, 1)
    elif isinstance(value, tuple):
        if len(value) != 2:
            raise ValueError(f"{field_name} tuple must have length 2 (num, den)")
        num = _require_strict_int(value[0], f"{field_name}[0]")
        den = _require_strict_int(value[1], f"{field_name}[1]")
        if den <= 0:
            raise ValueError(f"{field_name} denominator must be > 0, got {den}")
        frac = Fraction(num, den)
    elif isinstance(value, str):
        cleaned = validate_no_forbidden_currency_symbols(value, field_name)
        try:
            frac = Fraction(cleaned)
        except (ValueError, ZeroDivisionError) as exc:
            raise ValueError(f"Invalid rational string for {field_name}: {cleaned!r}") from exc
    else:
        raise ValueError(f"Unsupported rational type for {field_name}: {type(value).__name__}")

    if frac < Fraction(0, 1) or frac > Fraction(1, 1):
        raise ValueError(f"{field_name} must lie in [0, 1], got {frac}")
    return frac


@dataclass(frozen=True)
class GrantTask:
    """Discrete non-preemptive R&D grant or bug bounty task specification."""

    task_id: str
    deadline_slot: int
    effort_slots: int
    q5: int
    q24: int
    q7: int
    alpha: int
    beta: int
    gross_payout_micro_usd: int
    app_cost_micro_usd: int = 0
    currency: str = "micro_usd"

    def __post_init__(self) -> None:
        clean_id = validate_no_forbidden_currency_symbols(self.task_id, "task_id")
        object.__setattr__(self, "task_id", clean_id)
        validate_currency_unit(self.currency)

        d_slot = _require_strict_int(self.deadline_slot, "deadline_slot")
        if d_slot < 0:
            raise ValueError(f"Expired deadline for {self.task_id}: deadline_slot={d_slot} < 0")

        effort = _require_strict_int(self.effort_slots, "effort_slots")
        if effort <= 0:
            raise ValueError(f"effort_slots must be >= 1 for {self.task_id}, got {effort}")

        for q_name, q_val in (("q5", self.q5), ("q24", self.q24), ("q7", self.q7)):
            checked = _require_strict_int(q_val, q_name)
            if checked < 0:
                raise ValueError(f"Negative quota {q_name}={checked} rejected for {self.task_id}")

        a_val = _require_strict_int(self.alpha, "alpha")
        b_val = _require_strict_int(self.beta, "beta")
        if a_val <= 0:
            raise ValueError(f"alpha must be > 0 for {self.task_id}, got {a_val}")
        if b_val <= 0:
            raise ValueError(f"beta must be > 0 for {self.task_id}, got {b_val}")

        gross = _require_strict_int(self.gross_payout_micro_usd, "gross_payout_micro_usd")
        cost = _require_strict_int(self.app_cost_micro_usd, "app_cost_micro_usd")
        if gross < 0:
            raise ValueError(f"gross_payout_micro_usd must be >= 0, got {gross}")
        if cost < 0:
            raise ValueError(f"app_cost_micro_usd must be >= 0, got {cost}")

    @property
    def posterior_success_prob(self) -> Fraction:
        return Fraction(self.alpha, self.alpha + self.beta)

    @property
    def quota_cost_vector(self) -> Tuple[int, int, int]:
        return (self.q5, self.q24, self.q7)


@dataclass(frozen=True)
class MultiWindowQuotaSpec:
    """Coupled (5h, 24h, 7d) rolling quota capacities and slot survival profile."""

    horizon_slots: int
    cap_5h: int
    cap_24h: int
    cap_7d: int
    slot_survival_probs: Sequence[RationalInput]
    window_24h_slots: int = 5
    initial_rolling_24h_usage: Sequence[int] = ()
    initial_7d_usage: int = 0
    currency: str = "micro_usd"

    def __post_init__(self) -> None:
        validate_currency_unit(self.currency)
        t_hor = _require_strict_int(self.horizon_slots, "horizon_slots")
        if t_hor <= 0:
            raise ValueError(f"horizon_slots must be >= 1, got {t_hor}")

        for cap_name, cap_val in (
            ("cap_5h", self.cap_5h),
            ("cap_24h", self.cap_24h),
            ("cap_7d", self.cap_7d),
        ):
            checked = _require_strict_int(cap_val, cap_name)
            if checked < 0:
                raise ValueError(f"Negative quota capacity {cap_name}={checked} rejected")

        w24 = _require_strict_int(self.window_24h_slots, "window_24h_slots")
        if w24 <= 0:
            raise ValueError(f"window_24h_slots must be >= 1, got {w24}")

        if not isinstance(self.slot_survival_probs, (tuple, list)):
            raise ValueError("slot_survival_probs must be a tuple or list of rationals")
        if len(self.slot_survival_probs) != t_hor:
            raise ValueError(
                f"slot_survival_probs length ({len(self.slot_survival_probs)}) "
                f"must equal horizon_slots ({t_hor})"
            )
        norm_probs = tuple(
            to_exact_probability_fraction(p, f"slot_survival_probs[{idx}]")
            for idx, p in enumerate(self.slot_survival_probs)
        )
        object.__setattr__(self, "slot_survival_probs", norm_probs)

        hist_len = w24 - 1
        if not isinstance(self.initial_rolling_24h_usage, (tuple, list)):
            raise ValueError("initial_rolling_24h_usage must be a sequence of ints")
        raw_hist = tuple(
            _require_strict_int(v, f"initial_rolling_24h_usage[{idx}]")
            for idx, v in enumerate(self.initial_rolling_24h_usage)
        )
        if any(v < 0 for v in raw_hist):
            raise ValueError("initial_rolling_24h_usage entries must be >= 0")
        if len(raw_hist) > hist_len:
            raise ValueError(
                f"initial_rolling_24h_usage length ({len(raw_hist)}) exceeds "
                f"window_24h_slots - 1 ({hist_len})"
            )
        padded_hist = (0,) * (hist_len - len(raw_hist)) + raw_hist
        if sum(padded_hist) > self.cap_24h:
            raise ValueError(
                f"initial_rolling_24h_usage sum ({sum(padded_hist)}) exceeds cap_24h ({self.cap_24h})"
            )
        object.__setattr__(self, "initial_rolling_24h_usage", padded_hist)

        init7 = _require_strict_int(self.initial_7d_usage, "initial_7d_usage")
        if init7 < 0 or init7 > self.cap_7d:
            raise ValueError(
                f"initial_7d_usage must satisfy 0 <= val <= cap_7d ({self.cap_7d}), got {init7}"
            )

    @property
    def slot_hazard_rates(self) -> Tuple[Fraction, ...]:
        return tuple(Fraction(1, 1) - p for p in self.slot_survival_probs)  # type: ignore[misc]


@dataclass(frozen=True)
class ScheduledTaskPlacement:
    task_id: str
    task_index: int
    start_slot: int
    end_slot_inclusive: int
    slot_survival_prob: Fraction
    expected_net_micro_usd: Fraction


@dataclass(frozen=True)
class MultiWindowScheduleResult:
    expected_net_micro_usd: Fraction
    placements: Tuple[ScheduledTaskPlacement, ...]
    completed_mask: int
    final_rolling_24h_usage: Tuple[int, ...]
    final_cumulative_7d_usage: int
    explored_states: int
    pareto_pruned_states: int
    bnb_pruned_states: int
    solver_name: str


@dataclass(frozen=True)
class SlotHazardRaevIndexResult:
    task_id: str
    current_slot: int
    admissible: bool
    status: str
    slot_survival_product: Fraction
    posterior_success_prob: Fraction
    raev_micro_usd: Fraction
    marginal_raev_per_slot: Fraction
    urgency_multiplier: Fraction
    resource_cost_factor: Fraction
    whittle_index_micro_usd_per_slot: Fraction
    slack_slots: int


def _validate_inputs(
    spec: MultiWindowQuotaSpec,
    tasks: Sequence[GrantTask],
) -> Tuple[GrantTask, ...]:
    if not isinstance(spec, MultiWindowQuotaSpec):
        raise ValueError("spec must be a MultiWindowQuotaSpec instance")
    if not isinstance(tasks, (tuple, list)):
        raise ValueError("tasks must be a list or tuple of GrantTask instances")
    seen_ids = set()
    validated: List[GrantTask] = []
    for idx, item in enumerate(tasks):
        if not isinstance(item, GrantTask):
            raise ValueError(f"tasks[{idx}] must be a GrantTask instance")
        if item.task_id in seen_ids:
            raise ValueError(f"Duplicate task_id rejected: {item.task_id!r}")
        seen_ids.add(item.task_id)
        validated.append(item)
    return tuple(validated)


def compute_task_slot_survival_product(
    spec: MultiWindowQuotaSpec,
    start_slot: int,
    effort_slots: int,
) -> Fraction:
    s_idx = _require_strict_int(start_slot, "start_slot")
    e_len = _require_strict_int(effort_slots, "effort_slots")
    if s_idx < 0 or e_len <= 0 or s_idx + e_len > spec.horizon_slots:
        raise ValueError(
            f"Invalid slot interval [{s_idx}, {s_idx + e_len - 1}] for horizon {spec.horizon_slots}"
        )
    probs: Tuple[Fraction, ...] = spec.slot_survival_probs  # type: ignore[assignment]
    prod = Fraction(1, 1)
    for tau in range(s_idx, s_idx + e_len):
        prod *= probs[tau]
    return prod


def compute_task_expected_net_micro_usd(
    spec: MultiWindowQuotaSpec,
    task: GrantTask,
    start_slot: int,
) -> Fraction:
    surv = compute_task_slot_survival_product(spec, start_slot, task.effort_slots)
    gross_ev = surv * task.posterior_success_prob * Fraction(task.gross_payout_micro_usd, 1)
    return gross_ev - Fraction(task.app_cost_micro_usd, 1)


def _suffix_sums(hist: Tuple[int, ...]) -> Tuple[int, ...]:
    n = len(hist)
    if n == 0:
        return ()
    out = [0] * n
    running = 0
    for idx in range(n - 1, -1, -1):
        running += hist[idx]
        out[idx] = running
    return tuple(out)


def _advance_rolling_24h_for_task(
    hist: Tuple[int, ...],
    q24_per_slot: int,
    effort_slots: int,
    cap_24h: int,
    window_24h_slots: int,
) -> Optional[Tuple[Tuple[int, ...], int]]:
    cur = hist
    min_rem_before = cap_24h
    for _ in range(effort_slots):
        used_in_win = sum(cur)
        rem_before = cap_24h - used_in_win
        if rem_before < min_rem_before:
            min_rem_before = rem_before
        if used_in_win + q24_per_slot > cap_24h:
            return None
        if window_24h_slots > 1:
            cur = cur[1:] + (q24_per_slot,)
        else:
            cur = ()
    return cur, min_rem_before


def _advance_rolling_24h_idle(
    hist: Tuple[int, ...],
    window_24h_slots: int,
) -> Tuple[int, ...]:
    if window_24h_slots <= 1:
        return ()
    return hist[1:] + (0,)


def evaluate_schedule_exact(
    spec: MultiWindowQuotaSpec,
    tasks: Sequence[GrantTask],
    raw_placements: Sequence[Tuple[int, int]],
) -> Tuple[Fraction, Tuple[ScheduledTaskPlacement, ...], Tuple[int, ...], int, int]:
    """Independently verify full-horizon multi-window feasibility and exact Fraction EV."""
    task_tuple = _validate_inputs(spec, tasks)
    t_hor = spec.horizon_slots
    w24 = spec.window_24h_slots
    init_hist: Tuple[int, ...] = spec.initial_rolling_24h_usage  # type: ignore[assignment]

    slot_owner = [-1] * t_hor
    u5 = [0] * t_hor
    u24 = [0] * t_hor
    u7 = [0] * t_hor

    seen_tasks = set()
    completed_mask = 0
    ordered_pairs = sorted(raw_placements, key=lambda item: (item[1], item[0]))
    built_placements: List[ScheduledTaskPlacement] = []
    total_ev = Fraction(0, 1)

    for t_idx_raw, start_raw in ordered_pairs:
        t_idx = _require_strict_int(t_idx_raw, "task_index")
        start_s = _require_strict_int(start_raw, "start_slot")
        if t_idx < 0 or t_idx >= len(task_tuple):
            raise ValueError(f"Out-of-range task_index={t_idx}")
        if t_idx in seen_tasks:
            raise ValueError(f"Duplicate placement for task_index={t_idx}")
        seen_tasks.add(t_idx)

        task = task_tuple[t_idx]
        end_s = start_s + task.effort_slots - 1
        if start_s < 0 or end_s >= t_hor:
            raise ValueError(
                f"Placement [{start_s}, {end_s}] for {task.task_id} exceeds horizon {t_hor}"
            )
        if end_s > task.deadline_slot:
            raise ValueError(
                f"Placement [{start_s}, {end_s}] violates deadline {task.deadline_slot} "
                f"for {task.task_id}"
            )

        for tau in range(start_s, end_s + 1):
            if slot_owner[tau] != -1:
                raise ValueError(f"Overlapping tasks at slot {tau}")
            slot_owner[tau] = t_idx
            u5[tau] = task.q5
            u24[tau] = task.q24
            u7[tau] = task.q7

        surv_prob = compute_task_slot_survival_product(spec, start_s, task.effort_slots)
        ev_task = compute_task_expected_net_micro_usd(spec, task, start_s)
        total_ev += ev_task
        completed_mask |= 1 << t_idx
        built_placements.append(
            ScheduledTaskPlacement(
                task_id=task.task_id,
                task_index=t_idx,
                start_slot=start_s,
                end_slot_inclusive=end_s,
                slot_survival_prob=surv_prob,
                expected_net_micro_usd=ev_task,
            )
        )

    for tau in range(t_hor):
        if u5[tau] > spec.cap_5h:
            raise ValueError(f"5h burst cap breached at slot {tau}: {u5[tau]} > {spec.cap_5h}")

    full_u24 = list(init_hist) + u24
    offset = len(init_hist)
    for tau in range(t_hor):
        pos = offset + tau
        win_start = max(0, pos - w24 + 1)
        win_sum = sum(full_u24[win_start : pos + 1])
        if win_sum > spec.cap_24h:
            raise ValueError(
                f"24h rolling cap breached at slot {tau}: {win_sum} > {spec.cap_24h}"
            )

    final_7d = spec.initial_7d_usage + sum(u7)
    if final_7d > spec.cap_7d:
        raise ValueError(f"7d cumulative cap breached: {final_7d} > {spec.cap_7d}")

    final_hist = tuple(full_u24[len(full_u24) - (w24 - 1) :]) if w24 > 1 else ()
    return total_ev, tuple(built_placements), final_hist, final_7d, completed_mask


def exact_cross_multiply_cmp(left: Fraction, right: Fraction) -> int:
    """Compare two exact Fractions using pure integer cross-multiplication."""
    if not isinstance(left, Fraction) or not isinstance(right, Fraction):
        raise ValueError("exact_cross_multiply_cmp requires Fraction arguments")
    diff = left.numerator * right.denominator - right.numerator * left.denominator
    if diff > 0:
        return 1
    if diff < 0:
        return -1
    return 0


def compute_slot_hazard_raev_index(
    task: GrantTask,
    spec: MultiWindowQuotaSpec,
    current_slot: int = 0,
    rolling_24h_usage: Optional[Sequence[int]] = None,
    cumulative_7d_usage: Optional[int] = None,
) -> SlotHazardRaevIndexResult:
    """Compute Multi-Clock Hazard-Adjusted Whittle / Marginal RAEV-per-Slot Index."""
    if not isinstance(task, GrantTask):
        raise ValueError("task must be a GrantTask instance")
    if not isinstance(spec, MultiWindowQuotaSpec):
        raise ValueError("spec must be a MultiWindowQuotaSpec instance")

    slot_t = _require_strict_int(current_slot, "current_slot")
    if slot_t < 0 or slot_t >= spec.horizon_slots:
        raise ValueError(
            f"current_slot must satisfy 0 <= current_slot < {spec.horizon_slots}, got {slot_t}"
        )
    if task.deadline_slot < slot_t:
        raise ValueError(
            f"Expired deadline for {task.task_id}: deadline_slot={task.deadline_slot} "
            f"< current_slot={slot_t}"
        )

    hist_len = spec.window_24h_slots - 1
    if rolling_24h_usage is None:
        hist: Tuple[int, ...] = (
            spec.initial_rolling_24h_usage  # type: ignore[assignment]
            if slot_t == 0
            else (0,) * hist_len
        )
    else:
        if not isinstance(rolling_24h_usage, (tuple, list)):
            raise ValueError("rolling_24h_usage must be a sequence of ints")
        raw_h = tuple(
            _require_strict_int(v, f"rolling_24h_usage[{i}]")
            for i, v in enumerate(rolling_24h_usage)
        )
        if any(v < 0 for v in raw_h) or len(raw_h) > hist_len:
            raise ValueError("Invalid rolling_24h_usage entries or length")
        hist = (0,) * (hist_len - len(raw_h)) + raw_h
        if sum(hist) > spec.cap_24h:
            raise ValueError("rolling_24h_usage sum exceeds cap_24h")

    used_7d = (
        spec.initial_7d_usage
        if cumulative_7d_usage is None
        else _require_strict_int(cumulative_7d_usage, "cumulative_7d_usage")
    )
    if used_7d < 0 or used_7d > spec.cap_7d:
        raise ValueError("cumulative_7d_usage out of bounds")

    end_slot = slot_t + task.effort_slots - 1
    slack = task.deadline_slot - end_slot
    zero = Fraction(0, 1)

    if end_slot >= spec.horizon_slots or slack < 0:
        return SlotHazardRaevIndexResult(
            task_id=task.task_id,
            current_slot=slot_t,
            admissible=False,
            status="INFEASIBLE_HORIZON_OR_DEADLINE",
            slot_survival_product=zero,
            posterior_success_prob=task.posterior_success_prob,
            raev_micro_usd=zero,
            marginal_raev_per_slot=zero,
            urgency_multiplier=zero,
            resource_cost_factor=Fraction(1, 1),
            whittle_index_micro_usd_per_slot=zero,
            slack_slots=slack,
        )

    if task.q5 > spec.cap_5h:
        return SlotHazardRaevIndexResult(
            task_id=task.task_id,
            current_slot=slot_t,
            admissible=False,
            status="BLOCKED_5H_CAP",
            slot_survival_product=zero,
            posterior_success_prob=task.posterior_success_prob,
            raev_micro_usd=zero,
            marginal_raev_per_slot=zero,
            urgency_multiplier=zero,
            resource_cost_factor=Fraction(1, 1),
            whittle_index_micro_usd_per_slot=zero,
            slack_slots=slack,
        )

    step_24 = _advance_rolling_24h_for_task(
        hist, task.q24, task.effort_slots, spec.cap_24h, spec.window_24h_slots
    )
    if step_24 is None:
        return SlotHazardRaevIndexResult(
            task_id=task.task_id,
            current_slot=slot_t,
            admissible=False,
            status="BLOCKED_24H_ROLLING_CAP",
            slot_survival_product=zero,
            posterior_success_prob=task.posterior_success_prob,
            raev_micro_usd=zero,
            marginal_raev_per_slot=zero,
            urgency_multiplier=zero,
            resource_cost_factor=Fraction(1, 1),
            whittle_index_micro_usd_per_slot=zero,
            slack_slots=slack,
        )

    total_q7 = task.q7 * task.effort_slots
    rem_7d = spec.cap_7d - used_7d
    if total_q7 > rem_7d:
        return SlotHazardRaevIndexResult(
            task_id=task.task_id,
            current_slot=slot_t,
            admissible=False,
            status="BLOCKED_7D_CAP",
            slot_survival_product=zero,
            posterior_success_prob=task.posterior_success_prob,
            raev_micro_usd=zero,
            marginal_raev_per_slot=zero,
            urgency_multiplier=zero,
            resource_cost_factor=Fraction(1, 1),
            whittle_index_micro_usd_per_slot=zero,
            slack_slots=slack,
        )

    surv_prod = compute_task_slot_survival_product(spec, slot_t, task.effort_slots)
    raev = compute_task_expected_net_micro_usd(spec, task, slot_t)
    if raev <= zero:
        return SlotHazardRaevIndexResult(
            task_id=task.task_id,
            current_slot=slot_t,
            admissible=False,
            status="NON_POSITIVE_RAEV",
            slot_survival_product=surv_prod,
            posterior_success_prob=task.posterior_success_prob,
            raev_micro_usd=raev,
            marginal_raev_per_slot=raev / Fraction(task.effort_slots, 1),
            urgency_multiplier=Fraction(1, 1),
            resource_cost_factor=Fraction(1, 1),
            whittle_index_micro_usd_per_slot=zero,
            slack_slots=slack,
        )

    marginal = raev / Fraction(task.effort_slots, 1)
    urgency = Fraction(spec.horizon_slots + 1, spec.horizon_slots + 1 + slack)
    _, min_rem_24 = step_24
    p5 = Fraction(task.q5, spec.cap_5h) if spec.cap_5h > 0 else zero
    p24 = Fraction(task.q24, min_rem_24) if min_rem_24 > 0 else zero
    p7 = Fraction(total_q7, rem_7d) if rem_7d > 0 else zero
    resource_factor = Fraction(1, 1) + (p5 + p24 + p7) / Fraction(3, 1)
    whittle = (marginal * urgency) / resource_factor

    return SlotHazardRaevIndexResult(
        task_id=task.task_id,
        current_slot=slot_t,
        admissible=True,
        status="ADMISSIBLE",
        slot_survival_product=surv_prod,
        posterior_success_prob=task.posterior_success_prob,
        raev_micro_usd=raev,
        marginal_raev_per_slot=marginal,
        urgency_multiplier=urgency,
        resource_cost_factor=resource_factor,
        whittle_index_micro_usd_per_slot=whittle,
        slack_slots=slack,
    )


def rank_tasks_by_slot_hazard_raev(
    tasks: Sequence[GrantTask],
    spec: MultiWindowQuotaSpec,
    current_slot: int = 0,
    rolling_24h_usage: Optional[Sequence[int]] = None,
    cumulative_7d_usage: Optional[int] = None,
) -> Tuple[SlotHazardRaevIndexResult, ...]:
    """Deterministically rank tasks by exact cross-multiplied Whittle index."""
    task_tuple = _validate_inputs(spec, tasks)
    scored = [
        compute_slot_hazard_raev_index(
            t, spec, current_slot, rolling_24h_usage, cumulative_7d_usage
        )
        for t in task_tuple
    ]

    ordered: List[SlotHazardRaevIndexResult] = []
    for item in scored:
        inserted = False
        for pos, existing in enumerate(ordered):
            if item.admissible and not existing.admissible:
                ordered.insert(pos, item)
                inserted = True
                break
            if item.admissible == existing.admissible:
                cmp_w = exact_cross_multiply_cmp(
                    item.whittle_index_micro_usd_per_slot,
                    existing.whittle_index_micro_usd_per_slot,
                )
                if cmp_w > 0:
                    ordered.insert(pos, item)
                    inserted = True
                    break
                if cmp_w == 0:
                    cmp_r = exact_cross_multiply_cmp(
                        item.raev_micro_usd, existing.raev_micro_usd
                    )
                    if cmp_r > 0 or (
                        cmp_r == 0
                        and (item.slack_slots, item.task_id)
                        < (existing.slack_slots, existing.task_id)
                    ):
                        ordered.insert(pos, item)
                        inserted = True
                        break
        if not inserted:
            ordered.append(item)
    return tuple(ordered)


@dataclass
class _BellmanFrontierEntry:
    ev: Fraction
    hist: Tuple[int, ...]
    suffix: Tuple[int, ...]
    u7: int
    placements: Tuple[Tuple[int, int], ...]


def _insert_pareto_frontier(
    frontier: List[_BellmanFrontierEntry],
    candidate: _BellmanFrontierEntry,
) -> Tuple[bool, int]:
    for existing in frontier:
        if (
            existing.ev >= candidate.ev
            and existing.u7 <= candidate.u7
            and all(es <= cs for es, cs in zip(existing.suffix, candidate.suffix))
        ):
            return False, 1

    kept: List[_BellmanFrontierEntry] = []
    pruned = 0
    for existing in frontier:
        if (
            candidate.ev >= existing.ev
            and candidate.u7 <= existing.u7
            and all(cs <= es for cs, es in zip(candidate.suffix, existing.suffix))
        ):
            pruned += 1
        else:
            kept.append(existing)
    kept.append(candidate)
    frontier[:] = kept
    return True, pruned


def solve_exact_multiwindow_schedule(
    spec: MultiWindowQuotaSpec,
    tasks: Sequence[GrantTask],
    enable_bnb_pruning: bool = True,
) -> MultiWindowScheduleResult:
    """Exact Slot-Indexed Resource-Constrained Bellman / Branch-and-Bound DP."""
    task_tuple = _validate_inputs(spec, tasks)
    m_tasks = len(task_tuple)
    t_hor = spec.horizon_slots
    w24 = spec.window_24h_slots
    init_hist: Tuple[int, ...] = spec.initial_rolling_24h_usage  # type: ignore[assignment]

    task_ev_at: List[List[Optional[Fraction]]] = [
        [None] * t_hor for _ in range(m_tasks)
    ]
    max_pos_ev_from_slot: List[List[Fraction]] = [
        [Fraction(0, 1)] * (t_hor + 1) for _ in range(m_tasks)
    ]

    for j, task in enumerate(task_tuple):
        if task.q5 <= spec.cap_5h and task.q24 <= spec.cap_24h and (
            task.q7 * task.effort_slots <= spec.cap_7d
        ):
            for s in range(t_hor):
                end_s = s + task.effort_slots - 1
                if end_s < t_hor and end_s <= task.deadline_slot:
                    task_ev_at[j][s] = compute_task_expected_net_micro_usd(spec, task, s)

        best_tail = Fraction(0, 1)
        for s in range(t_hor - 1, -1, -1):
            val = task_ev_at[j][s]
            if val is not None and val > best_tail:
                best_tail = val
            max_pos_ev_from_slot[j][s] = best_tail

    best_ev = Fraction(0, 1)
    best_entry = _BellmanFrontierEntry(
        ev=Fraction(0, 1),
        hist=init_hist,
        suffix=_suffix_sums(init_hist),
        u7=spec.initial_7d_usage,
        placements=(),
    )

    layers: List[Dict[int, List[_BellmanFrontierEntry]]] = [
        {} for _ in range(t_hor + 1)
    ]
    layers[0][0] = [best_entry]

    explored_states = 0
    pareto_pruned = 0
    bnb_pruned = 0

    for slot_t in range(t_hor):
        rem_slots = t_hor - slot_t
        layer = layers[slot_t]
        if not layer:
            continue

        for mask, frontier in layer.items():
            rem_gains: List[Tuple[Fraction, int]] = []
            for j in range(m_tasks):
                if not (mask & (1 << j)):
                    g_val = max_pos_ev_from_slot[j][slot_t]
                    if g_val > Fraction(0, 1):
                        rem_gains.append((g_val, task_tuple[j].effort_slots))
            rem_gains.sort(key=lambda pair: pair[0] / Fraction(pair[1], 1), reverse=True)
            ub_add = Fraction(0, 1)
            cap_left = rem_slots
            for g_val, eff in rem_gains:
                if cap_left <= 0:
                    break
                if eff <= cap_left:
                    ub_add += g_val
                    cap_left -= eff
                else:
                    ub_add += g_val * Fraction(cap_left, eff)
                    cap_left = 0

            for state in frontier:
                explored_states += 1
                if enable_bnb_pruning and (state.ev + ub_add < best_ev):
                    bnb_pruned += 1
                    continue

                idle_hist = _advance_rolling_24h_idle(state.hist, w24)
                idle_cand = _BellmanFrontierEntry(
                    ev=state.ev,
                    hist=idle_hist,
                    suffix=_suffix_sums(idle_hist),
                    u7=state.u7,
                    placements=state.placements,
                )
                dest_idle = layers[slot_t + 1].setdefault(mask, [])
                _, p_cnt = _insert_pareto_frontier(dest_idle, idle_cand)
                pareto_pruned += p_cnt
                if idle_cand.ev > best_ev:
                    best_ev = idle_cand.ev

                for j in range(m_tasks):
                    if mask & (1 << j):
                        continue
                    ev_j = task_ev_at[j][slot_t]
                    if ev_j is None:
                        continue
                    task = task_tuple[j]
                    new_u7 = state.u7 + task.q7 * task.effort_slots
                    if new_u7 > spec.cap_7d:
                        continue
                    step_24 = _advance_rolling_24h_for_task(
                        state.hist, task.q24, task.effort_slots, spec.cap_24h, w24
                    )
                    if step_24 is None:
                        continue
                    next_hist, _ = step_24
                    next_slot = slot_t + task.effort_slots
                    next_mask = mask | (1 << j)
                    next_ev = state.ev + ev_j
                    cand = _BellmanFrontierEntry(
                        ev=next_ev,
                        hist=next_hist,
                        suffix=_suffix_sums(next_hist),
                        u7=new_u7,
                        placements=state.placements + ((j, slot_t),),
                    )
                    dest = layers[next_slot].setdefault(next_mask, [])
                    kept_flag, p_cnt2 = _insert_pareto_frontier(dest, cand)
                    pareto_pruned += p_cnt2
                    if kept_flag and next_ev > best_ev:
                        best_ev = next_ev

    winner: Optional[_BellmanFrontierEntry] = None
    for mask, frontier in layers[t_hor].items():
        for entry in frontier:
            if winner is None or entry.ev > winner.ev or (
                entry.ev == winner.ev and entry.placements < winner.placements
            ):
                winner = entry

    if winner is None:
        winner = best_entry

    ver_ev, ver_placements, ver_hist, ver_u7, ver_mask = evaluate_schedule_exact(
        spec, task_tuple, winner.placements
    )
    if ver_ev != winner.ev:
        raise RuntimeError(f"Internal EV mismatch: {ver_ev} != {winner.ev}")

    return MultiWindowScheduleResult(
        expected_net_micro_usd=ver_ev,
        placements=ver_placements,
        completed_mask=ver_mask,
        final_rolling_24h_usage=ver_hist,
        final_cumulative_7d_usage=ver_u7,
        explored_states=explored_states,
        pareto_pruned_states=pareto_pruned,
        bnb_pruned_states=bnb_pruned,
        solver_name="exact_multiwindow_bellman_bnb"
        if enable_bnb_pruning
        else "exact_multiwindow_bellman_full",
    )


def solve_bruteforce_oracle(
    spec: MultiWindowQuotaSpec,
    tasks: Sequence[GrantTask],
) -> MultiWindowScheduleResult:
    """Independent Combinatorial Brute-Force Assignment Oracle (M <= 6, T <= 8)."""
    task_tuple = _validate_inputs(spec, tasks)
    m_tasks = len(task_tuple)
    t_hor = spec.horizon_slots
    if m_tasks > 6 or t_hor > 8:
        raise ValueError(
            f"Brute-force oracle restricted to M <= 6, T <= 8; got M={m_tasks}, T={t_hor}"
        )

    options_per_task: List[List[Optional[int]]] = []
    for task in task_tuple:
        opts: List[Optional[int]] = [None]
        for s in range(t_hor):
            end_s = s + task.effort_slots - 1
            if end_s < t_hor and end_s <= task.deadline_slot:
                opts.append(s)
        options_per_task.append(opts)

    best_ev = Fraction(0, 1)
    best_raw: Tuple[Tuple[int, int], ...] = ()
    explored = 0

    for choice_vec in itertools.product(*options_per_task):
        explored += 1
        raw = tuple(
            (j, s) for j, s in enumerate(choice_vec) if s is not None
        )
        try:
            ev, _, _, _, _ = evaluate_schedule_exact(spec, task_tuple, raw)
        except ValueError:
            continue
        norm_raw = tuple(sorted(raw, key=lambda item: (item[1], item[0])))
        if ev > best_ev or (ev == best_ev and norm_raw < best_raw):
            best_ev = ev
            best_raw = norm_raw

    ver_ev, ver_placements, ver_hist, ver_u7, ver_mask = evaluate_schedule_exact(
        spec, task_tuple, best_raw
    )
    return MultiWindowScheduleResult(
        expected_net_micro_usd=ver_ev,
        placements=ver_placements,
        completed_mask=ver_mask,
        final_rolling_24h_usage=ver_hist,
        final_cumulative_7d_usage=ver_u7,
        explored_states=explored,
        pareto_pruned_states=0,
        bnb_pruned_states=0,
        solver_name="combinatorial_bruteforce_oracle",
    )


def solve_naive_mask_only_edf_dp(
    spec: MultiWindowQuotaSpec,
    tasks: Sequence[GrantTask],
) -> MultiWindowScheduleResult:
    """Naive subset-only dp[mask] solver illustrating BLG-OM-73F6D1D7 state collapse."""
    task_tuple = _validate_inputs(spec, tasks)
    m_tasks = len(task_tuple)
    t_hor = spec.horizon_slots

    edf_order = sorted(
        range(m_tasks),
        key=lambda j: (task_tuple[j].deadline_slot, task_tuple[j].task_id),
    )

    dp: Dict[int, Tuple[Fraction, Tuple[Tuple[int, int], ...]]] = {
        0: (Fraction(0, 1), ())
    }
    explored = 0

    for j in edf_order:
        task = task_tuple[j]
        snapshot = list(dp.items())
        for mask, (_, prev_raw) in snapshot:
            if mask & (1 << j):
                continue
            new_mask = mask | (1 << j)
            for s in range(t_hor):
                end_s = s + task.effort_slots - 1
                if end_s >= t_hor or end_s > task.deadline_slot:
                    continue
                explored += 1
                cand_raw = tuple(
                    sorted(prev_raw + ((j, s),), key=lambda item: (item[1], item[0]))
                )
                try:
                    cand_ev, _, _, _, _ = evaluate_schedule_exact(
                        spec, task_tuple, cand_raw
                    )
                except ValueError:
                    continue
                cur = dp.get(new_mask)
                if cur is None or cand_ev > cur[0] or (
                    cand_ev == cur[0] and cand_raw < cur[1]
                ):
                    dp[new_mask] = (cand_ev, cand_raw)

    best_ev = Fraction(0, 1)
    best_raw: Tuple[Tuple[int, int], ...] = ()
    for _, (ev, raw) in dp.items():
        if ev > best_ev or (ev == best_ev and raw < best_raw):
            best_ev = ev
            best_raw = raw

    ver_ev, ver_placements, ver_hist, ver_u7, ver_mask = evaluate_schedule_exact(
        spec, task_tuple, best_raw
    )
    return MultiWindowScheduleResult(
        expected_net_micro_usd=ver_ev,
        placements=ver_placements,
        completed_mask=ver_mask,
        final_rolling_24h_usage=ver_hist,
        final_cumulative_7d_usage=ver_u7,
        explored_states=explored,
        pareto_pruned_states=0,
        bnb_pruned_states=0,
        solver_name="naive_mask_only_edf_dp",
    )


def witness_bellman_collapse_counterexample() -> Dict[str, object]:
    """Constructive counterexample proving strict positive micro_usd loss of dp[mask]."""
    spec = MultiWindowQuotaSpec(
        horizon_slots=4,
        cap_5h=100,
        cap_24h=100,
        cap_7d=200,
        slot_survival_probs=(
            Fraction(4, 5),
            Fraction(9, 10),
            Fraction(1, 2),
            Fraction(4, 5),
        ),
        window_24h_slots=3,
    )
    tasks = (
        GrantTask(
            task_id="GRANT_URGENT_B",
            deadline_slot=1,
            effort_slots=1,
            q5=60,
            q24=60,
            q7=60,
            alpha=1,
            beta=1,
            gross_payout_micro_usd=50_000_000,
            app_cost_micro_usd=0,
        ),
        GrantTask(
            task_id="GRANT_FLEX_A",
            deadline_slot=3,
            effort_slots=1,
            q5=60,
            q24=60,
            q7=60,
            alpha=1,
            beta=1,
            gross_payout_micro_usd=10_000_000,
            app_cost_micro_usd=0,
        ),
    )

    exact_res = solve_exact_multiwindow_schedule(spec, tasks, enable_bnb_pruning=True)
    oracle_res = solve_bruteforce_oracle(spec, tasks)
    naive_res = solve_naive_mask_only_edf_dp(spec, tasks)

    loss_micro_usd = exact_res.expected_net_micro_usd - naive_res.expected_net_micro_usd
    if exact_res.expected_net_micro_usd != oracle_res.expected_net_micro_usd:
        raise RuntimeError("Exact solver and brute-force oracle diverged on witness")
    if loss_micro_usd <= Fraction(0, 1):
        raise RuntimeError("Expected strictly positive state-collapse loss on witness")

    return {
        "exact_micro_usd": exact_res.expected_net_micro_usd,
        "oracle_micro_usd": oracle_res.expected_net_micro_usd,
        "naive_mask_only_micro_usd": naive_res.expected_net_micro_usd,
        "collapse_loss_micro_usd": loss_micro_usd,
        "exact_placements": tuple(
            (p.task_id, p.start_slot) for p in exact_res.placements
        ),
        "naive_placements": tuple(
            (p.task_id, p.start_slot) for p in naive_res.placements
        ),
    }


@dataclass(frozen=True)
class BraveBountyTier:
    severity: str
    min_usd: Fraction
    max_usd: Fraction
    avg_90d_usd: Fraction
    resolved_share: Fraction


BRAVE_HACKERONE_20261215_TIERS: Tuple[BraveBountyTier, ...] = (
    BraveBountyTier(
        severity="Low",
        min_usd=Fraction(50, 1),
        max_usd=Fraction(100, 1),
        avg_90d_usd=Fraction(90, 1),
        resolved_share=Fraction(3696, 10000),
    ),
    BraveBountyTier(
        severity="Medium",
        min_usd=Fraction(100, 1),
        max_usd=Fraction(250, 1),
        avg_90d_usd=Fraction(176, 1),
        resolved_share=Fraction(4400, 10000),
    ),
    BraveBountyTier(
        severity="High",
        min_usd=Fraction(250, 1),
        max_usd=Fraction(1000, 1),
        avg_90d_usd=Fraction(861, 1),
        resolved_share=Fraction(1552, 10000),
    ),
    BraveBountyTier(
        severity="Critical",
        min_usd=Fraction(1000, 1),
        max_usd=Fraction(10000, 1),
        avg_90d_usd=Fraction(5500, 1),
        resolved_share=Fraction(352, 10000),
    ),
)


def evaluate_brave_bounty_expected_payout_usd(
    tiers: Sequence[BraveBountyTier] = BRAVE_HACKERONE_20261215_TIERS,
    per_trial_triage_prob: RationalInput = Fraction(1, 4),
) -> Dict[str, object]:
    """Exact rational audit of Brave Software HackerOne payout table (2026-12-15 UTC)."""
    p_triage = to_exact_probability_fraction(per_trial_triage_prob, "per_trial_triage_prob")
    share_sum = sum((t.resolved_share for t in tiers), Fraction(0, 1))
    if share_sum != Fraction(1, 1):
        raise ValueError(f"Tier shares must sum to 1, got {share_sum}")

    weighted_avg_usd = Fraction(0, 1)
    min_floor_usd: Optional[Fraction] = None
    for t in tiers:
        if t.avg_90d_usd < t.min_usd or t.avg_90d_usd > t.max_usd:
            raise ValueError(f"90d average out of range for {t.severity}")
        weighted_avg_usd += t.avg_90d_usd * t.resolved_share
        if min_floor_usd is None or t.min_usd < min_floor_usd:
            min_floor_usd = t.min_usd

    if min_floor_usd is None:
        raise ValueError("tiers must not be empty")

    weighted_micro_usd = sum(
        int(t.avg_90d_usd * 1_000_000) * int(t.resolved_share * 10000)
        for t in tiers
    )
    if weighted_micro_usd % 10000 != 0:
        raise RuntimeError("Unexpected remainder in micro_usd dot-product")
    weighted_micro_usd //= 10000

    if Fraction(weighted_micro_usd, 1_000_000) != weighted_avg_usd:
        raise RuntimeError("Dual-method Brave payout mismatch")

    p_refill_3 = Fraction(1, 1) - (Fraction(1, 1) - p_triage) ** 3

    return {
        "source_url": "https://hackerone.com/brave",
        "verified_date_utc": "2026-12-15",
        "weighted_resolved_payout_usd": weighted_avg_usd,
        "weighted_resolved_payout_micro_usd": weighted_micro_usd,
        "clears_currencycloud_local_50_usd_on_low_min": min_floor_usd >= Fraction(50, 1),
        "clears_currencycloud_swift_100_usd_on_weighted_avg": weighted_avg_usd >= Fraction(100, 1),
        "clears_usdc_btc_15_usd_on_low_min": min_floor_usd >= Fraction(15, 1),
        "trial_3_refill_prob": p_refill_3,
        "ai_ban_strike_limit": 2,
        "max_report_words_ai_policy": 300,
    }


def audit_zero_card_forever_free_cliffs() -> Dict[str, Dict[str, object]]:
    """Exact quota-cliff envelope audit for Resend Free-Forever and Clerk Hobby."""
    resend_daily = 100
    resend_monthly = 3000
    return {
        "resend_free_forever": {
            "card_required": False,
            "daily_cap": resend_daily,
            "monthly_cap": resend_monthly,
            "effective_31d_sendable": min(31 * resend_daily, resend_monthly),
            "effective_28d_sendable": min(28 * resend_daily, resend_monthly),
            "rps_team_cap": 10,
            "pro_annual_equiv_usd": 240,
        },
        "clerk_hobby_forever_free": {
            "card_required": False,
            "mru_cap": 50000,
            "mro_cap": 100,
            "api_key_verifications_mo": 100000,
            "m2m_verifications_mo": 100000,
            "pro_annual_equiv_usd": 240,
        },
    }


def verify_fenced_write_barrier_bps(
    lease_epoch: int,
    fencing_token: int,
    pre_update_last_written_token: Optional[int],
    pit_stop_drain: bool = False,
    use_fixed_pre_update_cte: bool = True,
) -> int:
    """Exact model of PG17 v15_fleet_control.fn_fenced_write_commit (TRT-07660EDC)."""
    epoch = _require_strict_int(lease_epoch, "lease_epoch")
    tok = _require_strict_int(fencing_token, "fencing_token")
    if pre_update_last_written_token is not None:
        _require_strict_int(pre_update_last_written_token, "pre_update_last_written_token")

    if tok <= 0 or epoch <= 0:
        return -28000
    if tok < epoch:
        return -20000

    if use_fixed_pre_update_cte:
        compared_last = 0 if pre_update_last_written_token is None else pre_update_last_written_token
    else:
        compared_last = tok if pre_update_last_written_token is not None else -1

    if compared_last < 0:
        return -28000
    if tok < compared_last:
        return -20000

    drain_penalty = 4000 if pit_stop_drain else 0
    if tok == compared_last:
        return 9000 - drain_penalty
    return 10000 - drain_penalty
