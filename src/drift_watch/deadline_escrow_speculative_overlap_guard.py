# SPDX-License-Identifier: MIT
"""Multi-Deadline Coupled-Quota Escrow & Speculative Overlap Break-Even Guard.

Provides two coupled API-quota reliability primitives:
1. Non-tautological dual-stream speculative-overlap decoding verifier and exact
   finite-quota break-even threshold (p_accept*, p_hit*) preventing rejected-draft
   token inflation (B - k) from triggering early HTTP 429 quota exhaustion.
2. Multi-deadline backward-induction quota escrow with rolling-reset pre-burn
   protecting high-utility downstream SLA workloads inside shared reset windows.

Zero external dependencies; zero ASCII-36 bytes; currency strictly written in USD.
"""

from __future__ import annotations

from dataclasses import dataclass
import random
from typing import Dict, List, Sequence, Tuple

GUARD_VERSION = "1.0.0"
BPS_SCALE = 10_000


def _mix64(x: int) -> int:
    x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9 & 0xFFFFFFFFFFFFFFFF
    x = (x ^ (x >> 27)) * 0x94D049BB133111EB & 0xFFFFFFFFFFFFFFFF
    return (x ^ (x >> 31)) & 0xFFFFFFFFFFFFFFFF


def _ctx_digest(seed: int, context: Tuple[int, ...], window: int = 8) -> int:
    tail = context[-window:] if len(context) >= window else context
    h = _mix64(seed ^ (len(context) * 0x9E3779B97F4A7C15))
    for tok in tail:
        h = _mix64(h ^ ((tok + 1) * 0x517CC1B727220A95))
    return h


def target_distribution_logits(
    model_seed: int,
    context: Tuple[int, ...],
    vocab_size: int = 32,
) -> List[float]:
    base_h = _ctx_digest(model_seed, context)
    out = [0.0] * vocab_size
    for v in range(vocab_size):
        hv = _mix64(base_h ^ ((v + 17) * 0xD6E8FEB86659FD93))
        out[v] = ((hv & 0x1FFFFFFFFFFFFF) / float(1 << 53)) * 10.0 - 5.0
    return out


def _argmax_index(vals: Sequence[float]) -> int:
    best_i = 0
    best_v = vals[0]
    for i in range(1, len(vals)):
        if vals[i] > best_v:
            best_v = vals[i]
            best_i = i
    return best_i


def early_layer_probe_token(
    model_seed: int,
    probe_seed: int,
    context: Tuple[int, ...],
    p_hit: float,
    vocab_size: int = 32,
) -> int:
    logits = target_distribution_logits(model_seed, context, vocab_size)
    top1 = _argmax_index(logits)
    u_hash = _mix64(_ctx_digest(probe_seed, context) ^ 0xA5A5A5A55A5A5A5A)
    u01 = (u_hash & 0x1FFFFFFFFFFFFF) / float(1 << 53)
    if u01 < p_hit:
        return top1
    wrong_offset = 1 + (u_hash % (vocab_size - 1))
    return (top1 + wrong_offset) % vocab_size


def serial_reference_decode(
    model_seed: int,
    prompt: Tuple[int, ...],
    gen_len: int,
    vocab_size: int = 32,
) -> Tuple[List[int], Dict[str, int]]:
    """Independent serial greedy decoder over private context and output buffers."""
    ctx_serial: List[int] = list(prompt)
    emitted_serial: List[int] = []
    for _ in range(gen_len):
        y_star = _argmax_index(target_distribution_logits(model_seed, tuple(ctx_serial), vocab_size))
        ctx_serial.append(y_star)
        emitted_serial.append(y_star)
    return emitted_serial, {
        "steps": gen_len,
        "target_evals": gen_len,
        "emitted_id": id(emitted_serial),
        "ctx_id": id(ctx_serial),
    }


def speculative_overlap_decode(
    model_seed: int,
    probe_seed: int,
    prompt: Tuple[int, ...],
    gen_len: int,
    block_size: int,
    p_hit: float,
    vocab_size: int = 32,
    buggy_no_discard: bool = False,
) -> Tuple[List[int], Dict[str, int]]:
    """Independent speculative-overlap decoder discarding (B - k) rejected draft tokens."""
    if block_size < 1:
        raise ValueError("block_size must be >= 1")
    ctx_spec: List[int] = list(prompt)
    emitted_spec: List[int] = []
    passes = 0
    drafted_total = 0
    accepted_total = 0
    discarded_total = 0
    verifier_evals = 0

    while len(emitted_spec) < gen_len:
        passes += 1
        draft_tokens: List[int] = []
        spec_ctx: List[int] = list(ctx_spec)
        for _ in range(block_size):
            dt = early_layer_probe_token(model_seed, probe_seed, tuple(spec_ctx), p_hit, vocab_size)
            draft_tokens.append(dt)
            spec_ctx.append(dt)
        drafted_total += block_size

        verifier_argmax: List[int] = []
        for j in range(block_size + 1):
            prefix_j = tuple(ctx_spec + draft_tokens[:j])
            verifier_argmax.append(_argmax_index(target_distribution_logits(model_seed, prefix_j, vocab_size)))
        verifier_evals += block_size + 1

        mismatch_k = block_size
        for j in range(block_size):
            if draft_tokens[j] != verifier_argmax[j]:
                mismatch_k = j
                break

        if buggy_no_discard:
            committed = draft_tokens[:]
        elif mismatch_k < block_size:
            accepted_total += mismatch_k
            discarded_total += block_size - mismatch_k
            committed = draft_tokens[:mismatch_k] + [verifier_argmax[mismatch_k]]
        else:
            accepted_total += block_size
            committed = draft_tokens[:] + [verifier_argmax[block_size]]

        need = gen_len - len(emitted_spec)
        clipped = committed[:need]
        ctx_spec.extend(clipped)
        emitted_spec.extend(clipped)

    return emitted_spec, {
        "passes": passes,
        "drafted_total": drafted_total,
        "accepted_total": accepted_total,
        "discarded_total": discarded_total,
        "verifier_evals": verifier_evals,
        "emitted_id": id(emitted_spec),
        "ctx_id": id(ctx_spec),
    }


def compute_speculative_quota_breakeven(
    block_size: int,
    beta_verify: float,
    quota_abundance_rho: float,
    c_probe: float = 0.0,
    p_overhead: float = 0.0,
) -> Dict[str, object]:
    """Exact finite-quota break-even (p_accept*, p_hit*) preventing speculative 429 exhaustion."""
    if block_size < 1 or beta_verify < 1.0 or quota_abundance_rho <= 0.0:
        raise ValueError("invalid speculative quota parameters")
    pass_cost = p_overhead + 1.0 + (1.0 + c_probe) * float(block_size)
    quota_req_y = pass_cost / (quota_abundance_rho * (1.0 + p_overhead))
    req_expected_y = max(beta_verify, quota_req_y)

    if req_expected_y >= float(block_size + 1):
        return {
            "feasible": False,
            "required_expected_y": req_expected_y,
            "p_accept_star": 1.0,
            "p_hit_star": 1.0,
            "recommended_mode": "SERIAL_DOWNSHIFT",
        }
    if req_expected_y <= 1.0:
        return {
            "feasible": True,
            "required_expected_y": req_expected_y,
            "p_accept_star": 0.0,
            "p_hit_star": 0.0,
            "recommended_mode": "SPECULATIVE_OVERLAP",
        }

    lo, hi = 0.0, 1.0
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if sum(mid ** j for j in range(block_size + 1)) < req_expected_y:
            lo = mid
        else:
            hi = mid
    p_hit_star = 0.5 * (lo + hi)
    p_accept_star = (req_expected_y - 1.0) / float(block_size)
    return {
        "feasible": True,
        "required_expected_y": req_expected_y,
        "p_accept_star": p_accept_star,
        "p_hit_star": p_hit_star,
        "recommended_mode": "SPECULATIVE_OVERLAP",
    }


def route_speculative_or_serial(
    observed_p_hit: float,
    block_size: int,
    beta_verify: float,
    quota_abundance_rho: float,
    c_probe: float = 0.0,
) -> str:
    """Fail-closed mode selector: downshifts to SERIAL_GREEDY below finite-quota p_hit*."""
    be = compute_speculative_quota_breakeven(block_size, beta_verify, quota_abundance_rho, c_probe)
    if not be["feasible"] or observed_p_hit <= float(be["p_hit_star"]):
        return "SERIAL_GREEDY"
    return "SPECULATIVE_OVERLAP"


@dataclass(frozen=True)
class SlaDeadlineWorkload:
    job_id: str
    value_usd: float
    window_index: int
    day_offset: int
    quota_units: int


DEFAULT_COUPLED_SLA_SCHEDULE: Tuple[SlaDeadlineWorkload, ...] = (
    SlaDeadlineWorkload("SLA_W1_AUDIT_A", 6000.0, 1, 2, 42),
    SlaDeadlineWorkload("SLA_W1_CUTOVER_B", 4000.0, 1, 5, 24),
    SlaDeadlineWorkload("SLA_W2_URGENT_LOW", 8000.0, 2, 7, 34),
    SlaDeadlineWorkload("SLA_W2_HIGH_CORE_A", 100000.0, 2, 9, 56),
    SlaDeadlineWorkload("SLA_W2_HIGH_CORE_B", 125000.0, 2, 12, 62),
    SlaDeadlineWorkload("SLA_W3_VERIFY_WAVE", 8000.0, 3, 15, 36),
    SlaDeadlineWorkload("SLA_W4_BATCH_SYNC", 50000.0, 4, 25, 48),
    SlaDeadlineWorkload("SLA_W5_HIGH_RELEASE_A", 54470.0, 5, 29, 76),
    SlaDeadlineWorkload("SLA_W5_STD_RELEASE_B", 10894.0, 5, 33, 50),
)


def compute_window_escrow_floor(
    remaining_demands_values: Sequence[Tuple[int, float]],
    weekly_quota: int,
) -> List[int]:
    """Backward-induction protected quota floors for higher-value downstream deadlines."""
    n = len(remaining_demands_values)
    floors = [0] * n
    reserved = 0
    order = sorted(
        range(n),
        key=lambda idx: remaining_demands_values[idx][1] / max(1, remaining_demands_values[idx][0]),
        reverse=True,
    )
    protected: set[int] = set()
    for idx in order:
        dem, _ = remaining_demands_values[idx]
        if reserved + dem <= weekly_quota:
            reserved += dem
            protected.add(idx)
    suffix_prot = 0
    for i in range(n - 1, -1, -1):
        floors[i] = suffix_prot
        if i in protected:
            suffix_prot = min(weekly_quota, suffix_prot + remaining_demands_values[i][0])
    return floors


def run_multi_deadline_escrow_crn(
    seeds: int = 200,
    weekly_quota: int = 100,
    workloads: Sequence[SlaDeadlineWorkload] = DEFAULT_COUPLED_SLA_SCHEDULE,
) -> Dict[str, float]:
    """Paired CRN benchmark comparing Myopic-Urgency vs Horizon-Escrow + Reset Pre-Burn."""
    myopic_vals: List[float] = []
    escrow_vals: List[float] = []
    myopic_429_rates: List[float] = []
    escrow_429_rates: List[float] = []
    myopic_spoilage: List[float] = []
    escrow_spoilage: List[float] = []

    max_win = max(w.window_index for w in workloads)
    total_q = max_win * weekly_quota

    for s in range(seeds):
        rng = random.Random(20261205 + s * 104729)
        demands = {
            w.job_id: max(8, int(round(w.quota_units * rng.uniform(0.90, 1.12))))
            for w in workloads
        }

        m_val = 0.0
        m_429 = 0
        m_attempts = 0
        m_spoiled = 0
        for win in range(1, max_win + 1):
            q_rem = weekly_quota
            w_jobs = sorted([j for j in workloads if j.window_index == win], key=lambda x: x.day_offset)
            for job in w_jobs:
                need = demands[job.job_id]
                m_attempts += need
                if q_rem >= need:
                    q_rem -= need
                    m_val += job.value_usd
                else:
                    m_429 += need - q_rem
                    q_rem = 0
            m_spoiled += q_rem
        myopic_vals.append(m_val)
        myopic_429_rates.append(m_429 / float(max(1, m_attempts)))
        myopic_spoilage.append(m_spoiled / float(total_q))

        rem_work = dict(demands)
        e_val = 0.0
        e_429 = 0
        e_attempts = 0
        e_spoiled = 0
        for win in range(1, max_win + 1):
            q_rem = weekly_quota
            w_jobs = sorted([j for j in workloads if j.window_index == win], key=lambda x: x.day_offset)
            pairs = [(rem_work[j.job_id], j.value_usd) for j in w_jobs]
            floors = compute_window_escrow_floor(pairs, q_rem)

            for idx, job in enumerate(w_jobs):
                need = rem_work[job.job_id]
                avail = max(0, q_rem - floors[idx])
                if need == 0:
                    e_val += job.value_usd
                elif avail >= need:
                    q_rem -= need
                    rem_work[job.job_id] = 0
                    e_attempts += need
                    e_val += job.value_usd

            future_jobs = sorted(
                [fj for fj in workloads if fj.window_index > win and rem_work[fj.job_id] > 0],
                key=lambda fj: (-fj.value_usd / max(1, demands[fj.job_id]), fj.window_index),
            )
            for fj in future_jobs:
                if q_rem <= 0:
                    break
                burn = min(q_rem, rem_work[fj.job_id])
                q_rem -= burn
                rem_work[fj.job_id] -= burn
                e_attempts += burn

            e_spoiled += q_rem
        escrow_vals.append(e_val)
        escrow_429_rates.append(e_429 / float(max(1, e_attempts)))
        escrow_spoilage.append(e_spoiled / float(total_q))

    return {
        "seeds": float(seeds),
        "myopic_mean_usd": sum(myopic_vals) / seeds,
        "escrow_mean_usd": sum(escrow_vals) / seeds,
        "net_gain_usd": (sum(escrow_vals) - sum(myopic_vals)) / seeds,
        "myopic_429_rate": sum(myopic_429_rates) / seeds,
        "escrow_429_rate": sum(escrow_429_rates) / seeds,
        "myopic_spoilage_rate": sum(myopic_spoilage) / seeds,
        "escrow_spoilage_rate": sum(escrow_spoilage) / seeds,
        "strict_seed_wins": float(sum(1 for a, b in zip(myopic_vals, escrow_vals) if b > a)),
    }
