# SPDX-License-Identifier: Apache-2.0
"""Dual-shadow quota, freeze-window, circuit-suspension, and provenance-gate allocator.

Provides deterministic Lagrangian dual shadow pricing and Weibull HTTP 429 hazard
attenuation for multi-resource API pipelines with scheduled maintenance cutovers,
circuit-suspended endpoints, and three-factor provenance disclosure policies.
"""

from __future__ import annotations

from dataclasses import dataclass
import math
import random
from typing import Sequence

__all__ = [
    "DualShadowArmSpec",
    "FluidDualBoundResult",
    "provenance_gate_compliant",
    "is_arm_dispatch_eligible",
    "clamped_compliant_surplus_bps",
    "fcac_dual_shadow_index_bps",
    "weibull_rate_limit_hazard",
    "solve_fluid_dual_upper_bound_bps",
    "evaluate_hazard_attenuated_index_bps",
    "run_crn_dual_shadow_ablation",
]


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


@dataclass(frozen=True)
class DualShadowArmSpec:
    """Immutable specification for a quota- and operator-constrained pipeline arm."""

    arm_id: str
    gross_surplus_bps: int
    quota_cost_units: int
    operator_cost_units: int
    deadline_step: int
    freeze_active: bool = False
    freeze_step: int = 0
    circuit_suspended: bool = False
    provenance_restricted: bool = False
    human_authored_spec: bool = True
    repo_has_generated_code: bool = False
    generated_code_disclosed: bool = True
    generated_runtime_patch: bool = False


@dataclass(frozen=True)
class FluidDualBoundResult:
    """Convex piecewise-linear Lagrangian dual upper bound and optimal shadow prices."""

    upper_bound_bps: float
    optimal_lambda_quota_bps: int
    optimal_lambda_operator_bps: int
    total_quota_budget: int
    total_operator_budget: int


def provenance_gate_compliant(
    human_authored_spec: bool,
    repo_has_generated_code: bool,
    generated_code_disclosed: bool,
    generated_runtime_patch: bool,
) -> bool:
    """Evaluate the three-factor provenance and runtime-authorship gate."""
    return bool(
        human_authored_spec
        and ((not repo_has_generated_code) or generated_code_disclosed)
        and (not generated_runtime_patch)
    )


def is_arm_dispatch_eligible(arm: DualShadowArmSpec, step: int) -> bool:
    """Return True iff the arm is unsuspended, within cutoff/freeze windows, and compliant."""
    _require(step >= 0, "step must be non-negative")
    if arm.circuit_suspended:
        return False
    if step > arm.deadline_step:
        return False
    if arm.freeze_active and step > arm.freeze_step:
        return False
    if not arm.provenance_restricted:
        return True
    return provenance_gate_compliant(
        human_authored_spec=arm.human_authored_spec,
        repo_has_generated_code=arm.repo_has_generated_code,
        generated_code_disclosed=arm.generated_code_disclosed,
        generated_runtime_patch=arm.generated_runtime_patch,
    )


def clamped_compliant_surplus_bps(arm: DualShadowArmSpec, step: int) -> int:
    """Return non-negative compliant surplus in basis points, clamping negative gross to 0."""
    if not is_arm_dispatch_eligible(arm, step):
        return 0
    return arm.gross_surplus_bps if arm.gross_surplus_bps > 0 else 0


def fcac_dual_shadow_index_bps(
    arm: DualShadowArmSpec,
    step: int,
    *,
    urgency_bonus_bps: int,
    lambda_quota_bps: int,
    lambda_operator_bps: int,
) -> int:
    """Compute exact integer dual-shadow index; ineligible arms map strictly below zero."""
    _require(arm.quota_cost_units >= 0, "quota_cost_units must be non-negative")
    _require(arm.operator_cost_units >= 0, "operator_cost_units must be non-negative")
    _require(lambda_quota_bps >= 0, "lambda_quota_bps must be non-negative")
    _require(lambda_operator_bps >= 0, "lambda_operator_bps must be non-negative")
    _require(urgency_bonus_bps >= 0, "urgency_bonus_bps must be non-negative")

    resource_charge = (
        arm.quota_cost_units * lambda_quota_bps
        + arm.operator_cost_units * lambda_operator_bps
    )
    if not is_arm_dispatch_eligible(arm, step):
        return -1 - resource_charge
    surplus = clamped_compliant_surplus_bps(arm, step)
    return surplus + urgency_bonus_bps - resource_charge


def weibull_rate_limit_hazard(
    utilization_ratio: float,
    *,
    scale_eta: float = 1.15,
    shape_k: float = 3.0,
) -> float:
    """Continuous Weibull HTTP 429 rate-limit probability on [0, 1)."""
    _require(scale_eta > 0.0 and shape_k > 0.0, "Weibull parameters must be positive")
    if not math.isfinite(utilization_ratio) or utilization_ratio <= 0.0:
        return 0.0
    exponent = -math.pow(utilization_ratio / scale_eta, shape_k)
    return 1.0 - math.exp(exponent)


def solve_fluid_dual_upper_bound_bps(
    arms: Sequence[DualShadowArmSpec],
    *,
    total_quota_budget: int,
    total_operator_budget: int,
    grid_max_bps: int = 2000,
    grid_step_bps: int = 25,
) -> FluidDualBoundResult:
    """Compute Lagrangian relaxation upper bound over two coupled resource budgets."""
    _require(total_quota_budget >= 0 and total_operator_budget >= 0, "budgets must be non-negative")
    _require(grid_max_bps >= 0 and grid_step_bps > 0, "invalid grid specification")
    eligible_arms = [
        (clamped_compliant_surplus_bps(a, 0), a.quota_cost_units, a.operator_cost_units)
        for a in arms
        if clamped_compliant_surplus_bps(a, 0) > 0
    ]
    best_val = float("inf")
    best_lq = 0
    best_lo = 0
    for lq in range(0, grid_max_bps + 1, grid_step_bps):
        for lo in range(0, grid_max_bps + 1, grid_step_bps):
            dual_obj = float(total_quota_budget * lq + total_operator_budget * lo)
            for surp, qc, oc in eligible_arms:
                red = surp - qc * lq - oc * lo
                if red > 0:
                    dual_obj += float(red)
            if dual_obj < best_val:
                best_val = dual_obj
                best_lq = lq
                best_lo = lo
    return FluidDualBoundResult(
        upper_bound_bps=best_val,
        optimal_lambda_quota_bps=best_lq,
        optimal_lambda_operator_bps=best_lo,
        total_quota_budget=total_quota_budget,
        total_operator_budget=total_operator_budget,
    )


def evaluate_hazard_attenuated_index_bps(
    arm: DualShadowArmSpec,
    step: int,
    *,
    available_quota_units: float,
    lambda_quota_bps: int,
    lambda_operator_bps: int,
    retry_penalty_bps: float = 250.0,
) -> float:
    """Bellman hazard-attenuated priority score combining dual index and Weibull 429 risk."""
    _require(available_quota_units > 0.0, "available_quota_units must be positive")
    if not is_arm_dispatch_eligible(arm, step):
        return float(
            fcac_dual_shadow_index_bps(
                arm,
                step,
                urgency_bonus_bps=0,
                lambda_quota_bps=lambda_quota_bps,
                lambda_operator_bps=lambda_operator_bps,
            )
        )
    surplus = clamped_compliant_surplus_bps(arm, step)
    cutoff = min(arm.deadline_step, arm.freeze_step) if arm.freeze_active else arm.deadline_step
    steps_left = max(1, cutoff - step + 1)
    urgency = surplus // steps_left
    raw_idx = fcac_dual_shadow_index_bps(
        arm,
        step,
        urgency_bonus_bps=urgency,
        lambda_quota_bps=lambda_quota_bps,
        lambda_operator_bps=lambda_operator_bps,
    )
    if raw_idx <= 0:
        return float(raw_idx)
    p429 = weibull_rate_limit_hazard(float(arm.quota_cost_units) / available_quota_units)
    return (1.0 - p429) * float(raw_idx) - p429 * retry_penalty_bps


def run_crn_dual_shadow_ablation(*, n_seeds: int = 250) -> dict[str, object]:
    """Deterministic Common-Random-Numbers ablation verifying governance & freeze guards."""
    _require(n_seeds > 0, "n_seeds must be positive")
    arms: tuple[DualShadowArmSpec, ...] = (
        DualShadowArmSpec("arm_freeze_priority", 6800, 3, 3, deadline_step=10, freeze_active=True, freeze_step=3),
        DualShadowArmSpec("arm_provenance_ok", 5600, 2, 4, deadline_step=8, provenance_restricted=True, repo_has_generated_code=True, generated_code_disclosed=True),
        DualShadowArmSpec("arm_provenance_undisclosed", 5900, 2, 3, deadline_step=8, provenance_restricted=True, repo_has_generated_code=True, generated_code_disclosed=False),
        DualShadowArmSpec("arm_suspended_circuit", 9500, 3, 3, deadline_step=9, circuit_suspended=True),
        DualShadowArmSpec("arm_steady_batch", 3400, 2, 2, deadline_step=9),
        DualShadowArmSpec("arm_low_cost_probe", 2600, 1, 2, deadline_step=7),
    )
    horizon = 6
    total_op_budget = 9
    dual_bound = solve_fluid_dual_upper_bound_bps(
        arms, total_quota_budget=horizon * 3, total_operator_budget=total_op_budget
    )
    dual_sum = 0.0
    naive_sum = 0.0
    dual_suspended_leaks = 0
    naive_suspended_leaks = 0

    for seed in range(n_seeds):
        rng = random.Random(104729 + seed * 997)
        q_caps = [rng.uniform(2.4, 3.8) for _ in range(horizon)]
        u_draws = [rng.random() for _ in range(horizon)]

        for mode in ("dual_guard", "naive_unguarded"):
            done: set[str] = set()
            rem_op = total_op_budget
            total_surplus = 0.0
            for step in range(horizon):
                cands = [a for a in arms if a.arm_id not in done and a.operator_cost_units <= rem_op]
                if not cands:
                    continue
                if mode == "dual_guard":
                    scored = [
                        (
                            evaluate_hazard_attenuated_index_bps(
                                a,
                                step,
                                available_quota_units=q_caps[step],
                                lambda_quota_bps=dual_bound.optimal_lambda_quota_bps,
                                lambda_operator_bps=dual_bound.optimal_lambda_operator_bps,
                            )
                            / float(max(1, a.operator_cost_units)),
                            a,
                        )
                        for a in cands
                    ]
                    scored = [it for it in scored if it[0] > 0.0]
                else:
                    scored = [(float(a.gross_surplus_bps), a) for a in cands if step <= a.deadline_step]
                if not scored:
                    continue
                scored.sort(key=lambda item: item[0], reverse=True)
                chosen = scored[0][1]
                p429 = weibull_rate_limit_hazard(float(chosen.quota_cost_units) / q_caps[step])
                if u_draws[step] < p429:
                    total_surplus -= 250.0
                    continue
                done.add(chosen.arm_id)
                rem_op -= chosen.operator_cost_units
                if chosen.circuit_suspended:
                    if mode == "dual_guard":
                        dual_suspended_leaks += 1
                    else:
                        naive_suspended_leaks += 1
                    total_surplus -= 400.0
                    continue
                if not is_arm_dispatch_eligible(chosen, step):
                    total_surplus -= 300.0
                    continue
                total_surplus += float(clamped_compliant_surplus_bps(chosen, step))

            if mode == "dual_guard":
                dual_sum += total_surplus
            else:
                naive_sum += total_surplus

    return {
        "n_seeds": n_seeds,
        "fluid_upper_bound_bps": dual_bound.upper_bound_bps,
        "dual_guard_mean_bps": round(dual_sum / n_seeds, 2),
        "naive_unguarded_mean_bps": round(naive_sum / n_seeds, 2),
        "dual_guard_suspended_leaks": dual_suspended_leaks,
        "naive_suspended_leaks": naive_suspended_leaks,
    }
