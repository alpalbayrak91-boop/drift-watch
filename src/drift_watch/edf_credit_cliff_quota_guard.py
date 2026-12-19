# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Time-Windowed EDF Quota Knapsack and Non-Cash Credit-Cliff Guard.

Provides exact rational/integer evaluation for API/compute quota workloads with:
  1. Quarter-hour (15-minute) deterministic duration normalization (int/str/Decimal/Fraction),
  2. Non-cash credit-voucher cliff detection (footnote zero-cash override & seat-split),
  3. Entity-registration withholding gate with automatic progressive bracket fallback,
  4. Canonical endpoint/workload deduplication,
  5. Earliest-Deadline-First (EDF) time-windowed 0/1 dynamic programming scheduler.

Zero assert statements (python3 -O invariant), zero float arithmetic, zero ASCII-36.
"""

from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal, InvalidOperation
from fractions import Fraction
from typing import Dict, Iterable, List, Optional, Sequence, Tuple, Union

DurationInput = Union[int, str, Decimal, Fraction]

PROGRESSIVE_EXCESS_BRACKETS_MINOR: Tuple[Tuple[Optional[int], int], ...] = (
    (19_000_000, 1500),
    (40_000_000, 2000),
    (150_000_000, 2700),
    (530_000_000, 3500),
    (None, 4000),
)


def require_nonneg_int(value: object, name: str) -> int:
    """Ensure value is an exact non-negative int (rejecting bool, float, Fraction)."""
    if isinstance(value, bool) or not isinstance(value, int):
        raise ValueError(f"{name} must be an exact int, got {type(value).__name__}")
    if value < 0:
        raise ValueError(f"{name} must be >= 0, got {value}")
    return value


def normalize_quarter_hour_ticks(duration: DurationInput, name: str = "duration") -> int:
    """Normalize duration in hours into exact 15-minute integer ticks (1 hour = 4 ticks)."""
    if isinstance(duration, bool) or isinstance(duration, float):
        raise ValueError(f"{name} rejects bool/float; pass int, str, Decimal, or Fraction")
    if isinstance(duration, int):
        frac = Fraction(duration, 1)
    elif isinstance(duration, Fraction):
        frac = duration
    elif isinstance(duration, Decimal):
        if not duration.is_finite():
            raise ValueError(f"{name} Decimal must be finite")
        sign, digits, exp = duration.as_tuple()
        num = 0
        for d in digits:
            num = num * 10 + d
        if sign:
            num = -num
        if isinstance(exp, int) and exp >= 0:
            frac = Fraction(num * (10 ** exp), 1)
        else:
            frac = Fraction(num, 10 ** (-int(exp)))
    elif isinstance(duration, str):
        text = duration.strip()
        if not text:
            raise ValueError(f"{name} cannot be empty")
        try:
            if "/" in text:
                frac = Fraction(text)
            else:
                return normalize_quarter_hour_ticks(Decimal(text), name=name)
        except (ValueError, ZeroDivisionError, InvalidOperation) as exc:
            raise ValueError(f"Invalid {name}: {duration!r}") from exc
    else:
        raise ValueError(f"Unsupported type for {name}: {type(duration).__name__}")

    if frac <= 0:
        raise ValueError(f"{name} must be > 0, got {frac}")
    ticks = frac * 4
    if ticks.denominator != 1:
        raise ValueError(f"{name}={duration!r} must be a multiple of 0.25 hours")
    return int(ticks.numerator)


def parse_unit_probability(prob: Union[Fraction, str, Decimal, int]) -> Fraction:
    """Parse exact probability in [0, 1] without floating-point conversion."""
    if isinstance(prob, bool) or isinstance(prob, float):
        raise ValueError("probability rejects bool/float")
    if isinstance(prob, Fraction):
        frac = prob
    elif isinstance(prob, int):
        frac = Fraction(prob, 1)
    elif isinstance(prob, Decimal):
        if not prob.is_finite():
            raise ValueError("probability Decimal must be finite")
        frac = Fraction(str(prob))
    elif isinstance(prob, str):
        frac = Fraction(prob.strip())
    else:
        raise ValueError(f"Unsupported probability type: {type(prob).__name__}")
    if frac < 0 or frac > 1:
        raise ValueError(f"probability out of [0, 1]: {frac}")
    return frac


@dataclass(frozen=True)
class EntityRetentionContext:
    """Entity eligibility & withholding parameters in integer minor units."""
    registered_exporter_entity: bool
    repatriated_settlement: bool = True
    qualifying_technical_scope: bool = True
    restricted_tier_member: bool = True
    automated_pipeline_active: bool = False
    annual_exemption_minor: int = 35_000_000
    prior_accumulated_minor: int = 0
    fx_local_minor_per_usd_cent: int = 36


@dataclass(frozen=True)
class QuotaWorkloadItem:
    """Input specification for a time-windowed workload with cash vs voucher terms."""
    workload_id: str
    endpoint_key: str
    headline_cents: int
    cash_cents: int
    voucher_cents: int
    voucher_liquidity_bps: int
    fee_cents: int
    failure_cost_cents: int
    success_prob: Union[Fraction, str]
    duration_hours: DurationInput
    deadline_hours: DurationInput
    retention_mode: str  # 'entity_deduction' | 'incidental_exemption' | 'statutory_exempt'
    seat_divisor: int = 1
    single_operator: bool = True
    voucher_only_override: bool = False
    requires_restricted_tier: bool = False
    forbids_automated_pipeline: bool = False


@dataclass(frozen=True)
class EvaluatedWorkload:
    """Evaluated workload after credit-cliff, policy, and retention gates."""
    workload_id: str
    endpoint_key: str
    ticks: int
    deadline_ticks: int
    liquid_gross_cents: int
    effective_withholding_bps: int
    net_yield_cents: int
    expected_cents_exact: Fraction
    expected_cents_floor: int
    status_code: str


def compute_progressive_withholding_minor(
    gain_minor: int,
    prior_minor: int,
    exemption_minor: int,
) -> int:
    """Compute incremental progressive withholding above annual_exemption_minor."""
    require_nonneg_int(gain_minor, "gain_minor")
    require_nonneg_int(prior_minor, "prior_minor")
    require_nonneg_int(exemption_minor, "exemption_minor")
    if gain_minor == 0:
        return 0

    def total_tax(amount: int) -> int:
        if amount <= exemption_minor:
            return 0
        taxable = amount - exemption_minor
        acc = 0
        low = 0
        for high, bps in PROGRESSIVE_EXCESS_BRACKETS_MINOR:
            if high is None:
                span = taxable - low
            else:
                if taxable <= low:
                    break
                span = min(taxable, high) - low
            if span > 0:
                acc += (span * bps) // 10000
            if high is not None:
                low = high
                if taxable <= high:
                    break
        return acc

    return total_tax(prior_minor + gain_minor) - total_tax(prior_minor)


def evaluate_quota_workload(
    item: QuotaWorkloadItem,
    ctx: EntityRetentionContext,
) -> EvaluatedWorkload:
    """Evaluate exact expected yield in USD cents under credit-cliff and retention gates."""
    headline = require_nonneg_int(item.headline_cents, "headline_cents")
    cash = require_nonneg_int(item.cash_cents, "cash_cents")
    voucher = require_nonneg_int(item.voucher_cents, "voucher_cents")
    liq_bps = require_nonneg_int(item.voucher_liquidity_bps, "voucher_liquidity_bps")
    if liq_bps > 10000:
        raise ValueError("voucher_liquidity_bps must be <= 10000")
    fee = require_nonneg_int(item.fee_cents, "fee_cents")
    fail_cost = require_nonneg_int(item.failure_cost_cents, "failure_cost_cents")
    divisor = require_nonneg_int(item.seat_divisor, "seat_divisor")
    if divisor < 1:
        raise ValueError("seat_divisor must be >= 1")

    ticks = normalize_quarter_hour_ticks(item.duration_hours, "duration_hours")
    deadline_ticks = normalize_quarter_hour_ticks(item.deadline_hours, "deadline_hours")
    prob = parse_unit_probability(item.success_prob)

    if item.requires_restricted_tier and not ctx.restricted_tier_member:
        return EvaluatedWorkload(
            workload_id=item.workload_id,
            endpoint_key=item.endpoint_key,
            ticks=ticks,
            deadline_ticks=deadline_ticks,
            liquid_gross_cents=0,
            effective_withholding_bps=0,
            net_yield_cents=0,
            expected_cents_exact=Fraction(0, 1),
            expected_cents_floor=0,
            status_code="BLOCKED_TIER_ELIGIBILITY",
        )

    if item.forbids_automated_pipeline and ctx.automated_pipeline_active:
        return EvaluatedWorkload(
            workload_id=item.workload_id,
            endpoint_key=item.endpoint_key,
            ticks=ticks,
            deadline_ticks=deadline_ticks,
            liquid_gross_cents=0,
            effective_withholding_bps=0,
            net_yield_cents=0,
            expected_cents_exact=Fraction(0, 1),
            expected_cents_floor=0,
            status_code="BLOCKED_AUTOMATION_POLICY",
        )

    if item.voucher_only_override:
        adj_cash = 0
    elif item.single_operator and divisor > 1:
        adj_cash = cash // divisor
    else:
        adj_cash = cash

    liquid_gross = adj_cash + (voucher * liq_bps) // 10000
    if liquid_gross == 0 and headline > 0:
        loss_ev = -(Fraction(1, 1) - prob) * Fraction(fail_cost, 1)
        return EvaluatedWorkload(
            workload_id=item.workload_id,
            endpoint_key=item.endpoint_key,
            ticks=ticks,
            deadline_ticks=deadline_ticks,
            liquid_gross_cents=0,
            effective_withholding_bps=0,
            net_yield_cents=0,
            expected_cents_exact=loss_ev,
            expected_cents_floor=loss_ev.numerator // loss_ev.denominator,
            status_code="ZERO_LIQUID_CREDIT_CLIFF",
        )

    pre_tax = liquid_gross - fee if liquid_gross > fee else 0
    qualifies_entity_deduction = (
        ctx.registered_exporter_entity
        and ctx.repatriated_settlement
        and ctx.qualifying_technical_scope
    )

    if item.retention_mode == "statutory_exempt":
        withheld_cents = 0
        status = "OK_STATUTORY_EXEMPT"
    elif item.retention_mode == "entity_deduction":
        if qualifies_entity_deduction:
            withheld_cents = 0
            status = "OK_ENTITY_100PCT_DEDUCTION"
        else:
            gain_minor = pre_tax * ctx.fx_local_minor_per_usd_cent
            tax_minor = compute_progressive_withholding_minor(
                gain_minor, ctx.prior_accumulated_minor, ctx.annual_exemption_minor
            )
            withheld_cents = (
                tax_minor + ctx.fx_local_minor_per_usd_cent - 1
            ) // ctx.fx_local_minor_per_usd_cent
            status = "FALLBACK_PROGRESSIVE_UNREGISTERED"
    elif item.retention_mode == "incidental_exemption":
        gain_minor = pre_tax * ctx.fx_local_minor_per_usd_cent
        tax_minor = compute_progressive_withholding_minor(
            gain_minor, ctx.prior_accumulated_minor, ctx.annual_exemption_minor
        )
        withheld_cents = (
            tax_minor + ctx.fx_local_minor_per_usd_cent - 1
        ) // ctx.fx_local_minor_per_usd_cent
        status = "OK_INCIDENTAL_THRESHOLD"
    else:
        raise ValueError(f"Unsupported retention_mode: {item.retention_mode!r}")

    if withheld_cents > pre_tax:
        withheld_cents = pre_tax
    net_yield = pre_tax - withheld_cents
    eff_bps = 0 if pre_tax == 0 else (withheld_cents * 10000) // pre_tax
    ev_exact = prob * Fraction(net_yield, 1) - (Fraction(1, 1) - prob) * Fraction(fail_cost, 1)
    ev_floor = ev_exact.numerator // ev_exact.denominator

    return EvaluatedWorkload(
        workload_id=item.workload_id,
        endpoint_key=item.endpoint_key,
        ticks=ticks,
        deadline_ticks=deadline_ticks,
        liquid_gross_cents=liquid_gross,
        effective_withholding_bps=eff_bps,
        net_yield_cents=net_yield,
        expected_cents_exact=ev_exact,
        expected_cents_floor=ev_floor,
        status_code=status,
    )


def deduplicate_workloads(items: Iterable[EvaluatedWorkload]) -> List[EvaluatedWorkload]:
    """Collapse duplicate workload_id or normalized endpoint_key entries deterministically."""
    by_id: Dict[str, EvaluatedWorkload] = {}
    endpoint_to_id: Dict[str, str] = {}
    for item in items:
        wid = item.workload_id.strip().upper()
        ep = item.endpoint_key.strip().lower().rstrip("/")
        target = wid if wid in by_id else endpoint_to_id.get(ep)
        if target is None:
            by_id[wid] = item
            if ep:
                endpoint_to_id[ep] = wid
        else:
            prev = by_id[target]
            if item.expected_cents_exact > prev.expected_cents_exact or (
                item.expected_cents_exact == prev.expected_cents_exact and item.ticks < prev.ticks
            ):
                by_id[target] = item
                if ep:
                    endpoint_to_id[ep] = target
    return sorted(by_id.values(), key=lambda w: (w.deadline_ticks, w.ticks, w.workload_id))


@dataclass(frozen=True)
class EdfQuotaSchedule:
    """Optimal time-windowed EDF 0/1 schedule result."""
    selected: Tuple[EvaluatedWorkload, ...]
    total_expected_cents_floor: int
    total_expected_cents_exact: Fraction
    total_ticks_used: int
    budget_ticks: int


def schedule_edf_quota_knapsack(
    candidates: Sequence[EvaluatedWorkload],
    budget_hours: DurationInput,
) -> EdfQuotaSchedule:
    """Solve exact time-windowed 0/1 knapsack in EDF order enforcing all task deadlines."""
    budget_ticks = normalize_quarter_hour_ticks(budget_hours, "budget_hours")
    deduped = deduplicate_workloads(candidates)
    eligible = [
        w for w in deduped
        if w.expected_cents_floor > 0 and w.ticks <= min(budget_ticks, w.deadline_ticks)
    ]
    eligible.sort(key=lambda w: (w.deadline_ticks, w.ticks, w.workload_id))

    dp: Dict[int, Tuple[int, Tuple[int, ...]]] = {0: (0, ())}
    for idx, item in enumerate(eligible):
        limit = min(budget_ticks, item.deadline_ticks)
        next_dp = dict(dp)
        for used, (val, seq) in dp.items():
            fin = used + item.ticks
            if fin <= limit:
                cand = val + item.expected_cents_floor
                prev = next_dp.get(fin)
                if prev is None or cand > prev[0]:
                    next_dp[fin] = (cand, seq + (idx,))
        dp = next_dp

    best_t = 0
    best_val = 0
    best_seq: Tuple[int, ...] = ()
    for used, (val, seq) in dp.items():
        if val > best_val or (val == best_val and used < best_t):
            best_val = val
            best_t = used
            best_seq = seq

    chosen = tuple(eligible[i] for i in best_seq)
    exact_total = sum((w.expected_cents_exact for w in chosen), Fraction(0, 1))
    return EdfQuotaSchedule(
        selected=chosen,
        total_expected_cents_floor=best_val,
        total_expected_cents_exact=exact_total,
        total_ticks_used=best_t,
        budget_ticks=budget_ticks,
    )
