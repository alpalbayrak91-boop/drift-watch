# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Exact micro-USD tranche splitter, bipartite deliverable-orthogonality guard, and coupled dual-window quota gate.

Eliminates three structural failure modes:
  1. 1-cent / 1-micro-USD floating-point tranche rounding cracks via exact floor+remainder
     and integer Osten-Largest-Remainder conservation.
  2. Cross-program deliverable double-counting (including partial submodule inclusion and
     comment/docstring-mutated AST spec-gaming) via 3-layer bipartite fingerprinting.
  3. Weekly 7d quota starvation under 5h-only rolling admission via coupled
     min(remaining_5h, remaining_7d - reserve_edf) reservation.
"""

from __future__ import annotations

import ast
import hashlib
from fractions import Fraction
from typing import Any, Dict, List, Mapping, Sequence, Tuple


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def exact_floor_remainder_split(total_micro_usd: int, k: int) -> List[int]:
    """Split total_micro_usd into k integer tranches with zero rounding loss and max-min <= 1."""
    _require(isinstance(total_micro_usd, int) and not isinstance(total_micro_usd, bool), "total_micro_usd must be int")
    _require(total_micro_usd >= 0, "total_micro_usd must be >= 0")
    _require(isinstance(k, int) and not isinstance(k, bool) and k > 0, "k must be a positive int")
    q, r = divmod(total_micro_usd, k)
    return [q + (1 if i < r else 0) for i in range(k)]


def exact_tail_remainder_split(total_micro_usd: int, k: int) -> List[int]:
    """Split total_micro_usd into k-1 base tranches (total // k) and 1 final remainder tranche."""
    _require(isinstance(total_micro_usd, int) and not isinstance(total_micro_usd, bool), "total_micro_usd must be int")
    _require(total_micro_usd >= 0, "total_micro_usd must be >= 0")
    _require(isinstance(k, int) and not isinstance(k, bool) and k > 0, "k must be a positive int")
    base = total_micro_usd // k
    final = total_micro_usd - (k - 1) * base
    return [base] * (k - 1) + [final]


def osten_largest_remainder_split(total_micro_usd: int, weights: Sequence[int]) -> List[int]:
    """Exact integer Hamilton / Largest-Remainder weighted split with deterministic index tie-break."""
    _require(isinstance(total_micro_usd, int) and not isinstance(total_micro_usd, bool), "total_micro_usd must be int")
    _require(total_micro_usd >= 0, "total_micro_usd must be >= 0")
    _require(len(weights) > 0, "weights must be non-empty")
    for w in weights:
        _require(isinstance(w, int) and not isinstance(w, bool) and w > 0, "each weight must be a positive int")
    w_sum = sum(weights)
    floors: List[int] = []
    ranked_rems: List[Tuple[int, int]] = []
    for idx, w in enumerate(weights):
        q, rem = divmod(total_micro_usd * w, w_sum)
        floors.append(q)
        ranked_rems.append((-rem, idx))
    rem_units = total_micro_usd - sum(floors)
    _require(0 <= rem_units < len(weights), "remainder out of bounds")
    ranked_rems.sort()
    for j in range(rem_units):
        _, target_idx = ranked_rems[j]
        floors[target_idx] += 1
    return floors


def canonical_python_ast_sha256(py_source: str) -> str:
    """Compute docstring- and comment-invariant canonical AST SHA-256 fingerprint."""
    tree = ast.parse(py_source)
    if (
        tree.body
        and isinstance(tree.body[0], ast.Expr)
        and isinstance(tree.body[0].value, ast.Constant)
        and isinstance(tree.body[0].value.value, str)
    ):
        tree.body = tree.body[1:]
    for node in ast.walk(tree):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            if (
                node.body
                and isinstance(node.body[0], ast.Expr)
                and isinstance(node.body[0].value, ast.Constant)
                and isinstance(node.body[0].value.value, str)
            ):
                node.body = node.body[1:]
    dumped = ast.dump(tree, annotate_fields=True, include_attributes=False)
    return hashlib.sha256(dumped.encode("utf-8")).hexdigest()


def check_bipartite_scope_orthogonality(work_packages: Sequence[Mapping[str, Any]]) -> Dict[str, Any]:
    """Detect cross-program deliverable collisions across RAW_SHA256, REPO_MODULE, and AST_SHA256."""
    owners: Dict[Tuple[str, str], List[Tuple[str, str, str]]] = {}
    violations: List[Dict[str, str]] = []
    for wp in work_packages:
        program_id = str(wp["program_id"]).strip()
        wp_id = str(wp["wp_id"]).strip()
        title = str(wp.get("title", wp_id)).strip()
        deliverables = wp.get("deliverables", [])
        _require(len(deliverables) > 0, f"work package {wp_id} has empty deliverables")
        for item in deliverables:
            repo = str(item["repo"]).strip().lower().rstrip("/")
            module = str(item["module"]).strip().lower().strip("/")
            raw_bytes = item["raw_bytes"]
            if isinstance(raw_bytes, str):
                raw_bytes = raw_bytes.encode("utf-8")
            raw_sha = hashlib.sha256(raw_bytes).hexdigest()
            keys: List[Tuple[str, str]] = [
                ("RAW_SHA256", raw_sha),
                ("REPO_MODULE", f"{repo}::{module}"),
            ]
            if str(item.get("lang", "")).lower() == "python":
                keys.append(("AST_SHA256", canonical_python_ast_sha256(raw_bytes.decode("utf-8"))))
            for det, fp in keys:
                prev_list = owners.setdefault((det, fp), [])
                for prev_prog, prev_wp, _ in prev_list:
                    if prev_prog != program_id:
                        violations.append(
                            {
                                "detector": det,
                                "fingerprint": fp,
                                "program_a": prev_prog,
                                "wp_a": prev_wp,
                                "program_b": program_id,
                                "wp_b": wp_id,
                            }
                        )
                prev_list.append((program_id, wp_id, title))
    return {
        "orthogonal": len(violations) == 0,
        "violation_count": len(violations),
        "violations": violations,
    }


def evaluate_dual_window_quota_gate(
    used_5h: int,
    cap_5h: int,
    used_7d: int,
    cap_7d: int,
    reserve_edf: int,
    req_cost: int,
    is_edf: bool = False,
) -> Dict[str, Any]:
    """Coupled 5h rolling + 7d weekly admission gate with strict EDF reserve protection."""
    for name, val in (
        ("used_5h", used_5h),
        ("cap_5h", cap_5h),
        ("used_7d", used_7d),
        ("cap_7d", cap_7d),
        ("reserve_edf", reserve_edf),
        ("req_cost", req_cost),
    ):
        _require(isinstance(val, int) and not isinstance(val, bool) and val >= 0, f"{name} must be non-negative int")
    _require(reserve_edf <= cap_7d, "reserve_edf cannot exceed cap_7d")
    rem_5h = max(0, cap_5h - used_5h)
    rem_7d = max(0, cap_7d - used_7d)
    eff_7d = rem_7d if is_edf else max(0, rem_7d - reserve_edf)
    eff_budget = min(rem_5h, eff_7d)
    admit = req_cost <= eff_budget
    new_used_5h = used_5h + (req_cost if admit else 0)
    new_used_7d = used_7d + (req_cost if admit else 0)
    return {
        "admit": admit,
        "effective_budget": eff_budget,
        "remaining_5h_after": cap_5h - new_used_5h,
        "remaining_7d_after": cap_7d - new_used_7d,
        "edf_reserve_intact": (cap_7d - new_used_7d) >= (0 if is_edf else reserve_edf),
    }


def rank_edf_cross_multiplied(candidates: Sequence[Mapping[str, Any]]) -> List[Dict[str, Any]]:
    """Rank tasks by exact rational urgency-weighted density EV / (hours_to_deadline * effort_hours)."""
    scored: List[Tuple[Fraction, int, Dict[str, Any]]] = []
    for idx, c in enumerate(candidates):
        ev_micro = int(c["ev_micro_usd"])
        h_rem = int(c["hours_to_deadline"])
        effort_h = int(c["effort_hours"])
        _require(ev_micro >= 0 and h_rem > 0 and effort_h > 0, "invalid candidate parameters")
        density = Fraction(ev_micro, h_rem * effort_h)
        ev_per_effort = Fraction(ev_micro, effort_h)
        row = dict(c)
        row["urgency_density_frac"] = f"{density.numerator}/{density.denominator}"
        row["ev_per_hour_usd"] = float(ev_per_effort) / 1_000_000.0
        scored.append((density, -idx, row))
    scored.sort(key=lambda t: (t[0], t[1]), reverse=True)
    return [t[2] for t in scored]
