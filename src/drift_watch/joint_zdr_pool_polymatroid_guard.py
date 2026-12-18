# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Joint Multi-Product ZDR Pool Polymatroid Router & 5-Slice cgroup v2 Control-Plane Guard.

Prevents two production failure modes in multi-product free-tier LLM routing and 4096 MiB
control-plane migrations:
1. Shared-Pool N-x Double-Counting & ZDR Starvation: evaluates N workloads jointly across
   heterogeneous shared pools (Cloudflare 10,000 Neurons/day, OpenRouter account-wide 50 RPD,
   Groq per-model RPD/TPM/TPD, Google AI Studio project-level RPD) via two independent exact
   integer/rational solvers (Edmonds-Karp two-phase ZDR max-flow vs ZDR-first polymatroid
   waterfall), and enforces OpenRouter `provider={"zdr": True, "data_collection": "deny"}`.
2. 5-Slice cgroup v2 Control-Plane Zero-OOM Gate: enforces sum(MemoryMax) + kernel_margin <= RAM.

Zero external dependencies (Python >= 3.10 stdlib only), zero float arithmetic, zero ast.Assert
(-O safe), and strict USD currency hygiene (zero ASCII-36, KURAL-3).
"""

from __future__ import annotations

import ast
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
import hashlib
from pathlib import Path
from typing import Dict, List, Mapping, Optional, Sequence, Tuple

MINUTES_PER_DAY: int = 1440
NEURON_RATE_DENOM: int = 1_000_000

OPENROUTER_VERIFIED_FREE_ZDR_ENDPOINTS: frozenset[str] = frozenset({
    "perplexity/pplx-decider-v1.3:free",
    "perplexity/pplx-decider-flash-v1.3:free",
    "scaledown/toolcall:free",
    "scaledown/toolcall-fast:free",
    "z-ai/glm-5.3:free",
})


def require_strict_nonneg_int(value: object, field_name: str) -> int:
    """Reject bool, float, None, str, and negative integers fail-closed without assert."""
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{field_name} must be strict int, got {type(value).__name__}")
    if value < 0:
        raise ValueError(f"{field_name} must be >= 0, got {value}")
    return value


def require_strict_pos_int(value: object, field_name: str) -> int:
    iv = require_strict_nonneg_int(value, field_name)
    if iv == 0:
        raise ValueError(f"{field_name} must be > 0")
    return iv


def joint_zdr_polymatroid_gate6_bps(
    g1: object,
    g2: object,
    g3: object,
    g4: object,
    g5: object,
    g6: object,
) -> int:
    """Pure-AST 6-slot readiness gate (__code__.co_names == ()). Returns -35000 on non-bool inputs."""
    if (
        (g1 is not True and g1 is not False)
        or (g2 is not True and g2 is not False)
        or (g3 is not True and g3 is not False)
        or (g4 is not True and g4 is not False)
        or (g5 is not True and g5 is not False)
        or (g6 is not True and g6 is not False)
    ):
        return -35000
    base = (
        (1600 if g1 else 0)
        + (1600 if g2 else 0)
        + (1500 if g3 else 0)
        + (1500 if g4 else 0)
        + (1500 if g5 else 0)
        + (1500 if g6 else 0)
    )
    synergy = 800 if (g1 and g2 and g5 and g6) else 0
    return base + synergy


@dataclass(frozen=True)
class JointPoolSpec:
    pool_id: str
    rpm: int
    rpd: Optional[int]
    tpm: Optional[int]
    tpd: Optional[int]
    neuron_daily_cap: Optional[int]
    in_neurons_per_1m: int
    out_neurons_per_1m: int
    card_required: bool
    zdr_verified: bool
    production_allowed: bool
    general_chat_capable: bool = True


@dataclass(frozen=True)
class JointWorkloadDemand:
    workload_id: str
    target_rpd: int
    input_tokens: int
    output_tokens: int
    requires_zdr: bool
    is_production: bool
    requires_general_chat: bool = True

    @property
    def total_tokens(self) -> int:
        return self.input_tokens + self.output_tokens


@dataclass(frozen=True)
class CgroupSliceSpec:
    slice_name: str
    peak_mib: int
    memory_max_mib: int


def compute_pool_single_workload_cap(pool: JointPoolSpec, w: JointWorkloadDemand) -> Tuple[int, str]:
    """Compute discrete daily capacity of `pool` if dedicated exclusively to workload `w`."""
    in_tok = require_strict_nonneg_int(w.input_tokens, "input_tokens")
    out_tok = require_strict_nonneg_int(w.output_tokens, "output_tokens")
    tok = in_tok + out_tok
    if tok == 0:
        return 0, "ZERO_TOKENS"
    if pool.card_required:
        return 0, "CARD_REQUIRED"
    if w.requires_general_chat and not pool.general_chat_capable:
        return 0, "NOT_GENERAL_CHAT"
    if w.is_production and not pool.production_allowed:
        return 0, "NON_PRODUCTION_LICENSE"
    if w.requires_zdr and not pool.zdr_verified:
        return 0, "PRIVACY_NON_ZDR"

    rpm = require_strict_nonneg_int(pool.rpm, "rpm")
    if pool.neuron_daily_cap is not None:
        ncap = require_strict_nonneg_int(pool.neuron_daily_cap, "neuron_daily_cap")
        in_n = require_strict_nonneg_int(pool.in_neurons_per_1m, "in_neurons_per_1m")
        out_n = require_strict_nonneg_int(pool.out_neurons_per_1m, "out_neurons_per_1m")
        cost_per_req = Fraction(in_tok * in_n + out_tok * out_n, NEURON_RATE_DENOM)
        if cost_per_req <= 0:
            return 0, "INVALID_NEURON_RATE"
        by_neurons = int(Fraction(ncap, 1) // cost_per_req)
        return min(MINUTES_PER_DAY * rpm, by_neurons), "NEURON_POOL"

    if rpm == 0 or pool.rpd == 0:
        return 0, "ZERO_QUOTA"
    tpm = None if pool.tpm is None else require_strict_nonneg_int(pool.tpm, "tpm")
    per_min = rpm if (tpm is None or tpm == 0) else min(rpm, tpm // tok)
    if per_min == 0:
        return 0, "SINGLE_REQ_EXCEEDS_TPM"
    cap = MINUTES_PER_DAY * per_min
    reason = "MINUTE_PACE"
    if pool.rpd is not None:
        rpd_val = require_strict_nonneg_int(pool.rpd, "rpd")
        if rpd_val < cap:
            cap = rpd_val
            reason = "RPD"
    if pool.tpd is not None:
        tpd_val = require_strict_nonneg_int(pool.tpd, "tpd")
        if tpd_val > 0:
            by_tpd = tpd_val // tok
            if by_tpd < cap:
                cap = by_tpd
                reason = "TPD"
    return cap, reason


def validate_openrouter_zdr_request(
    model_id: str,
    provider_prefs: Optional[Mapping[str, object]],
    requires_zdr: bool,
) -> Tuple[bool, str]:
    """Fail closed when OpenRouter `:free` requests require ZDR without explicit ZDR + deny flags."""
    if not isinstance(requires_zdr, bool):
        raise TypeError("requires_zdr must be bool")
    if not requires_zdr:
        return True, "OK_NON_ZDR_ALLOWED"
    if provider_prefs is None:
        return False, "BLOCKED_MISSING_PROVIDER_ZDR_PREFS"
    zdr_flag = provider_prefs.get("zdr")
    dc_flag = provider_prefs.get("data_collection")
    if zdr_flag is not True or dc_flag != "deny":
        return False, "BLOCKED_DEFAULT_DATA_COLLECTION_ALLOW"
    if model_id.strip() not in OPENROUTER_VERIFIED_FREE_ZDR_ENDPOINTS:
        return False, "BLOCKED_MODEL_NOT_IN_FREE_ZDR_SET"
    return True, "OK_OPENROUTER_ZDR_PINNED"


def allocate_joint_polymatroid_waterfall(
    pools: Sequence[JointPoolSpec],
    workloads: Sequence[JointWorkloadDemand],
) -> Dict[str, object]:
    """ZDR-first polymatroid waterfall with exact RPD, TPD, and rational Neuron conservation."""
    active = [p for p in pools if not p.card_required and p.general_chat_capable]
    rem_rpd: Dict[str, int] = {}
    rem_tpd: Dict[str, Optional[int]] = {}
    rem_neurons: Dict[str, Optional[Fraction]] = {}
    for p in active:
        rem_rpd[p.pool_id] = p.rpd if p.rpd is not None else MINUTES_PER_DAY * p.rpm
        rem_tpd[p.pool_id] = p.tpd
        rem_neurons[p.pool_id] = (
            Fraction(p.neuron_daily_cap, 1) if p.neuron_daily_cap is not None else None
        )

    ordered_w = sorted(
        workloads,
        key=lambda w: (
            0 if w.requires_zdr else (1 if not w.is_production else 2),
            -w.total_tokens,
            w.workload_id,
        ),
    )
    alloc: Dict[str, Dict[str, int]] = {w.workload_id: {} for w in workloads}
    for w in ordered_w:
        need = require_strict_nonneg_int(w.target_rpd, "target_rpd")
        cand_pools = sorted(
            active,
            key=lambda p: (
                0 if (not w.is_production and not p.production_allowed) else 1,
                0 if (not w.requires_zdr and not p.zdr_verified) else 1,
                p.pool_id,
            ),
        )
        for p in cand_pools:
            if need == 0:
                break
            cap_w, _ = compute_pool_single_workload_cap(p, w)
            if cap_w == 0:
                continue
            avail = min(cap_w, rem_rpd[p.pool_id])
            if rem_tpd[p.pool_id] is not None and rem_tpd[p.pool_id] > 0:
                avail = min(avail, rem_tpd[p.pool_id] // w.total_tokens)
            if rem_neurons[p.pool_id] is not None:
                cost_n = Fraction(
                    w.input_tokens * p.in_neurons_per_1m + w.output_tokens * p.out_neurons_per_1m,
                    NEURON_RATE_DENOM,
                )
                avail = min(avail, int(rem_neurons[p.pool_id] // cost_n))
            take = min(need, max(0, avail))
            if take > 0:
                alloc[w.workload_id][p.pool_id] = take
                rem_rpd[p.pool_id] -= take
                if rem_tpd[p.pool_id] is not None:
                    rem_tpd[p.pool_id] -= take * w.total_tokens
                if rem_neurons[p.pool_id] is not None:
                    cost_n = Fraction(
                        w.input_tokens * p.in_neurons_per_1m + w.output_tokens * p.out_neurons_per_1m,
                        NEURON_RATE_DENOM,
                    )
                    rem_neurons[p.pool_id] -= cost_n * take
                need -= take

    fulfilled = {w.workload_id: sum(alloc[w.workload_id].values()) for w in workloads}
    target_sum = sum(w.target_rpd for w in workloads)
    fulfilled_sum = sum(fulfilled.values())
    return {
        "total_target_rpd": target_sum,
        "total_fulfilled_rpd": fulfilled_sum,
        "all_fulfilled": fulfilled_sum == target_sum,
        "fulfilled_by_workload": fulfilled,
        "allocation_matrix": alloc,
    }


def allocate_joint_two_phase_maxflow(
    pools: Sequence[JointPoolSpec],
    workloads: Sequence[JointWorkloadDemand],
) -> Dict[str, object]:
    """Independent Method A: Two-phase ZDR-priority Edmonds-Karp integer max-flow."""
    def edmonds_karp(n_nodes: int, edges: List[Tuple[int, int, int]], s: int, t: int) -> Tuple[int, List[List[int]]]:
        cap = [[0] * n_nodes for _ in range(n_nodes)]
        flow = [[0] * n_nodes for _ in range(n_nodes)]
        adj: List[List[int]] = [[] for _ in range(n_nodes)]
        for u, v, c in edges:
            if c > 0:
                cap[u][v] += c
                adj[u].append(v)
                adj[v].append(u)
        tot = 0
        while True:
            par = [-1] * n_nodes
            par[s] = s
            q = deque([s])
            while q and par[t] == -1:
                u = q.popleft()
                for v in adj[u]:
                    if par[v] == -1 and cap[u][v] - flow[u][v] > 0:
                        par[v] = u
                        q.append(v)
            if par[t] == -1:
                break
            aug = 10**12
            cur = t
            while cur != s:
                prev = par[cur]
                rem = cap[prev][cur] - flow[prev][cur]
                if rem < aug:
                    aug = rem
                cur = prev
            cur = t
            while cur != s:
                prev = par[cur]
                flow[prev][cur] += aug
                flow[cur][prev] -= aug
                cur = prev
            tot += aug
        return tot, flow

    active = [p for p in pools if not p.card_required and p.general_chat_capable]
    zdr_w = [w for w in workloads if w.requires_zdr]
    flex_w = [w for w in workloads if not w.requires_zdr]
    np_len = len(active)

    alloc: Dict[str, Dict[str, int]] = {w.workload_id: {} for w in workloads}
    used_p1: Dict[str, int] = {p.pool_id: 0 for p in active}
    p1_tok: Dict[str, int] = {p.pool_id: 0 for p in active}
    p1_neurons: Dict[str, Fraction] = {p.pool_id: Fraction(0, 1) for p in active}

    flow1 = 0
    if zdr_w:
        max_in = max(w.input_tokens for w in zdr_w)
        max_out = max(w.output_tokens for w in zdr_w)
        max_tok = max(w.total_tokens for w in zdr_w)
        rep = JointWorkloadDemand("_zdr_rep", 1, max_in, max_out, True, any(w.is_production for w in zdr_w))
        s1, t1 = 0, 1 + np_len + len(zdr_w)
        e1: List[Tuple[int, int, int]] = []
        for pi, p in enumerate(active):
            cp, _ = compute_pool_single_workload_cap(p, rep)
            if cp > 0:
                e1.append((s1, 1 + pi, cp))
                for wi, w in enumerate(zdr_w):
                    cw, _ = compute_pool_single_workload_cap(p, w)
                    if cw > 0:
                        e1.append((1 + pi, 1 + np_len + wi, cw))
        for wi, w in enumerate(zdr_w):
            e1.append((1 + np_len + wi, t1, w.target_rpd))
        flow1, fm1 = edmonds_karp(t1 + 1, e1, s1, t1)
        for pi, p in enumerate(active):
            for wi, w in enumerate(zdr_w):
                u = fm1[1 + pi][1 + np_len + wi]
                if u > 0:
                    alloc[w.workload_id][p.pool_id] = u
                    used_p1[p.pool_id] += u
                    p1_tok[p.pool_id] += u * max_tok
                    if p.neuron_daily_cap is not None:
                        p1_neurons[p.pool_id] += Fraction(
                            u * (w.input_tokens * p.in_neurons_per_1m + w.output_tokens * p.out_neurons_per_1m),
                            NEURON_RATE_DENOM,
                        )

    flow2 = 0
    if flex_w:
        s2, t2 = 0, 1 + np_len + len(flex_w)
        e2: List[Tuple[int, int, int]] = []
        for pi, p in enumerate(active):
            elig_w = [w for w in flex_w if compute_pool_single_workload_cap(p, w)[0] > 0]
            if not elig_w:
                continue
            if p.neuron_daily_cap is not None:
                worst_in = max(w.input_tokens for w in elig_w)
                worst_out = max(w.output_tokens for w in elig_w)
                u_cost = Fraction(
                    worst_in * p.in_neurons_per_1m + worst_out * p.out_neurons_per_1m,
                    NEURON_RATE_DENOM,
                )
                rem_cap = int((Fraction(p.neuron_daily_cap, 1) - p1_neurons[p.pool_id]) // u_cost)
            elif p.tpd is not None and p.tpd > 0:
                worst_tok = max(w.total_tokens for w in elig_w)
                rem_rpd = (p.rpd if p.rpd is not None else MINUTES_PER_DAY * p.rpm) - used_p1[p.pool_id]
                rem_tpd = (p.tpd - p1_tok[p.pool_id]) // worst_tok
                rem_cap = min(max(0, rem_rpd), max(0, rem_tpd))
            else:
                base = p.rpd if p.rpd is not None else min(MINUTES_PER_DAY * p.rpm, 10_000)
                rem_cap = max(0, base - used_p1[p.pool_id])
            if rem_cap > 0:
                e2.append((s2, 1 + pi, rem_cap))
                for wi, w in enumerate(flex_w):
                    cw, _ = compute_pool_single_workload_cap(p, w)
                    if cw > 0:
                        e2.append((1 + pi, 1 + np_len + wi, min(rem_cap, cw)))
        for wi, w in enumerate(flex_w):
            e2.append((1 + np_len + wi, t2, w.target_rpd))
        flow2, fm2 = edmonds_karp(t2 + 1, e2, s2, t2)
        for pi, p in enumerate(active):
            for wi, w in enumerate(flex_w):
                u = fm2[1 + pi][1 + np_len + wi]
                if u > 0:
                    alloc[w.workload_id][p.pool_id] = alloc[w.workload_id].get(p.pool_id, 0) + u

    fulfilled = {w.workload_id: sum(alloc[w.workload_id].values()) for w in workloads}
    target_sum = sum(w.target_rpd for w in workloads)
    return {
        "total_target_rpd": target_sum,
        "total_fulfilled_rpd": flow1 + flow2,
        "all_fulfilled": (flow1 + flow2) == target_sum,
        "fulfilled_by_workload": fulfilled,
        "allocation_matrix": alloc,
    }


def evaluate_cgroup_v2_slice_budget(
    slices: Sequence[CgroupSliceSpec],
    total_ram_mib: int,
    min_kernel_margin_mib: int,
) -> Dict[str, object]:
    """Verify multi-slice cgroup v2 control-plane zero-OOM admission invariant."""
    ram = require_strict_pos_int(total_ram_mib, "total_ram_mib")
    margin = require_strict_pos_int(min_kernel_margin_mib, "min_kernel_margin_mib")
    if not slices:
        raise ValueError("slices must be non-empty")
    peak_sum = 0
    max_sum = 0
    for s in slices:
        p = require_strict_nonneg_int(s.peak_mib, "peak_mib")
        m = require_strict_pos_int(s.memory_max_mib, "memory_max_mib")
        if p > m:
            return {
                "admitted": False,
                "reason_code": f"SLICE_PEAK_EXCEEDS_MAX:{s.slice_name}",
                "peak_sum_mib": peak_sum,
                "memory_max_sum_mib": max_sum,
                "free_margin_mib": 0,
            }
        peak_sum += p
        max_sum += m
    admitted = (max_sum + margin) <= ram
    return {
        "admitted": admitted,
        "reason_code": "OK_ZERO_OOM_GUARDED" if admitted else "REJECTED_INSUFFICIENT_KERNEL_MARGIN",
        "peak_sum_mib": peak_sum,
        "memory_max_sum_mib": max_sum,
        "free_margin_mib": ram - max_sum if ram >= max_sum else 0,
    }


def verify_joint_zdr_guard_hygiene(module_path: Optional[Path] = None) -> Dict[str, object]:
    """Self-audit: verify 0 ast.Assert, 0 ASCII-36 bytes, Pure-AST co_names == (), and SHA-256."""
    target = module_path if module_path is not None else Path(__file__).resolve()
    raw = target.read_bytes()
    ascii36_count = raw.count(bytes([36]))
    tree = ast.parse(raw.decode("utf-8"))
    assert_count = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Assert))
    co_names = joint_zdr_polymatroid_gate6_bps.__code__.co_names
    return {
        "ascii36_count": ascii36_count,
        "assert_count": assert_count,
        "gate6_co_names_empty": co_names == (),
        "sha256": hashlib.sha256(raw).hexdigest(),
    }
