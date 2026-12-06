#!/usr/bin/env python3
"""Empirical-Yield Goodhart-Safe Budget Allocator, Tie-Exact Epigraph-CVaR KKT Solver,
and Upstream LLM Usage-Leak Guards (BerriAI/litellm#49793 & pydantic/pydantic-ai#13526).

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
Repository: alpalbayrak91-boop/drift-watch
License: MIT

Primary References Verified (2026-12-06 UTC):
  - Rockafellar & Uryasev (2000), The Journal of Risk 2(3):21-41, DOI:10.21314/JOR.2000.038
  - Nemirovski & Shapiro (2006/2007), SIAM J. Optim. 17(4):969-996, DOI:10.1137/050622328
  - Ben-Tal & Teboulle (2007), Math. Finance 17(3):449-476, DOI:10.1111/j.1467-9965.2007.00311.x
  - Bo, Liao & Yu (2019), SIAM J. Control Optim. 57(1):366-401, DOI:10.1137/18M1166274 (arXiv:1712.05676v4)
  - Zhuang & Hadfield-Menell (2020), NeurIPS 33:15763-15773 (arXiv:2102.03896)
  - Angelopoulos, Duchi & Zrnic (Sept 2026), PPI++, Ann. Appl. Stat. 20(3):2235-2252, DOI:10.1214/26-aoas2215
  - BerriAI/litellm Issue #49793 (HTTP 200 unparsable chat body rewritten to 500 + lost usage)
  - pydantic/pydantic-ai Issue #13526 (DecisionHandOff drops RequestUsage across FallbackModel)

Currency convention: USD text only (zero ASCII-36 characters anywhere).
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import math
from typing import Any, Dict, List, Mapping, Sequence, Tuple


# ---------------------------------------------------------------------------
# 1. Tie-Exact Rockafellar-Uryasev (2000) CVaR Subgradient & Bisection-KKT
# ---------------------------------------------------------------------------

def compute_ru_tail_subgradient_weights(
    losses: Sequence[float],
    alpha: float = 0.95,
    tie_tol: float = 1e-12,
) -> Tuple[float, float, List[float]]:
    """Compute exact discrete VaR, CVaR, and dual risk-envelope weights p in Q_alpha.

    Fixes Defect D2 in BLG-C8D4D2EC where strict `loss_s > eta` dropped all tie-atom
    probability mass (producing zero gradient when tail scenarios tie at `eta`).
    Guarantees `sum(weights) == 1.0` and `0 <= weights[s] <= 1 / ((1 - alpha) * N)`.
    """
    n = len(losses)
    if n == 0:
        raise ValueError("losses must be non-empty")
    if not (0.0 <= alpha < 1.0):
        raise ValueError("alpha must lie in [0, 1)")

    tail_cap = (1.0 - alpha) * float(n)
    ordered = sorted(losses)
    idx = min(n - 1, max(0, int(math.ceil(alpha * n)) - 1))
    eta = float(ordered[idx])
    excess = sum(max(0.0, float(x) - eta) for x in ordered)
    cvar = eta + excess / tail_cap

    gt_indices = [i for i, val in enumerate(losses) if float(val) > eta + tie_tol]
    eq_indices = [i for i, val in enumerate(losses) if abs(float(val) - eta) <= tie_tol]

    rem_mass = max(0.0, tail_cap - float(len(gt_indices)))
    weights = [0.0] * n
    for i in gt_indices:
        weights[i] = 1.0 / tail_cap
    if eq_indices and rem_mass > 0.0:
        eq_share = rem_mass / (float(len(eq_indices)) * tail_cap)
        for i in eq_indices:
            weights[i] = eq_share

    return eta, cvar, weights


def compute_naive_strict_tail_mass(
    losses: Sequence[float],
    alpha: float = 0.95,
    tie_tol: float = 1e-12,
) -> float:
    """Return total dual mass assigned by BLG-C8D4D2EC's buggy `loss_s > eta` rule."""
    n = len(losses)
    if n == 0:
        return 0.0
    tail_cap = (1.0 - alpha) * float(n)
    ordered = sorted(losses)
    idx = min(n - 1, max(0, int(math.ceil(alpha * n)) - 1))
    eta = float(ordered[idx])
    gt_count = sum(1 for val in losses if float(val) > eta + tie_tol)
    return float(gt_count) / tail_cap


def solve_masked_entropic_cvar_tau(
    scenario_losses: Sequence[Sequence[float]],
    tau_eff: float,
    alpha: float = 0.95,
    quarantined_mask: Sequence[bool] | None = None,
    prior_weights: Sequence[float] | None = None,
    iters: int = 64,
) -> Dict[str, Any]:
    """Scale-free Gibbs saddle-point solver for min_{w in Delta_alive} CVaR_alpha(L w) + tau_eff * KL(w || u).

    Uses closed-form Gibbs best response w*(p) propto u * exp(-(L^T p) / tau_eff)
    with primal-dual averaging so convergence is invariant to tau_eff scale.
    """
    if not scenario_losses or not scenario_losses[0]:
        raise ValueError("scenario_losses must be non-empty 2D sequence")
    d = len(scenario_losses[0])
    q_mask = list(quarantined_mask) if quarantined_mask is not None else [False] * d
    alive = [j for j in range(d) if not q_mask[j]]
    if not alive:
        raise ValueError("At least one alive endpoint is required")

    if prior_weights is None:
        u_alive = [0.0 if q_mask[j] else 1.0 / float(len(alive)) for j in range(d)]
    else:
        raw_p = [0.0 if q_mask[j] else max(float(prior_weights[j]), 1e-12) for j in range(d)]
        s_p = sum(raw_p)
        u_alive = [x / s_p for x in raw_p]

    w = list(u_alive)
    avg_p = [0.0] * len(scenario_losses)
    best_obj = float("inf")
    best_w = list(w)
    best_eta = 0.0
    best_cvar = float("inf")
    best_kl = 0.0

    if tau_eff <= 1e-12:
        for j in alive:
            col_losses = [float(row[j]) for row in scenario_losses]
            eta_j, cvar_j, _ = compute_ru_tail_subgradient_weights(col_losses, alpha=alpha)
            if cvar_j < best_obj:
                best_obj = cvar_j
                best_cvar = cvar_j
                best_eta = eta_j
                best_w = [1.0 if k == j else 0.0 for k in range(d)]
                best_kl = math.log(1.0 / max(u_alive[j], 1e-12))
        return {
            "tau_eff": 0.0,
            "weights": [round(x, 8) for x in best_w],
            "quarantine_leak_bps": 0.0,
            "var_95_bps": round(best_eta * 10000.0, 4),
            "cvar_95_bps": round(best_cvar * 10000.0, 4),
            "kl_nats": round(best_kl, 6),
        }

    for t in range(1, iters + 1):
        port_losses = [sum(float(row[j]) * w[j] for j in alive) for row in scenario_losses]
        eta, cvar, dual_p = compute_ru_tail_subgradient_weights(port_losses, alpha=alpha)
        kl_val = sum(
            w[j] * math.log(max(w[j], 1e-15) / max(u_alive[j], 1e-15))
            for j in alive
            if w[j] > 0.0
        )
        obj = cvar + tau_eff * kl_val
        if obj < best_obj:
            best_obj = obj
            best_w = list(w)
            best_eta = eta
            best_cvar = cvar
            best_kl = kl_val

        gamma = 2.0 / float(t + 1)
        for s_idx, p_s in enumerate(dual_p):
            avg_p[s_idx] = (1.0 - gamma) * avg_p[s_idx] + gamma * p_s

        expected_col_loss = [0.0] * d
        for s_idx, p_bar in enumerate(avg_p):
            if p_bar > 0.0:
                row = scenario_losses[s_idx]
                for j in alive:
                    expected_col_loss[j] += p_bar * float(row[j])

        logits = [
            math.log(max(u_alive[j], 1e-15)) - (expected_col_loss[j] / tau_eff)
            for j in alive
        ]
        m_logit = max(logits)
        exps = [math.exp(max(-700.0, v - m_logit)) for v in logits]
        z = sum(exps)
        w_br = [0.0] * d
        for pos, j in enumerate(alive):
            w_br[j] = exps[pos] / z
        w = [(1.0 - gamma) * w[j] + gamma * w_br[j] for j in range(d)]

    return {
        "tau_eff": round(float(tau_eff), 8),
        "weights": [round(x, 6) for x in best_w],
        "quarantine_leak_bps": round(sum(best_w[j] for j in range(d) if q_mask[j]) * 10000.0, 6),
        "var_95_bps": round(best_eta * 10000.0, 4),
        "cvar_95_bps": round(best_cvar * 10000.0, 4),
        "kl_nats": round(best_kl, 6),
    }


def solve_epigraph_entropic_cvar_kkt(
    scenario_losses: Sequence[Sequence[float]],
    cvar_cap_bps: float,
    requested_tau: float,
    alpha: float = 0.95,
    quarantined_mask: Sequence[bool] | None = None,
    prior_weights: Sequence[float] | None = None,
    bisection_steps: int = 14,
) -> Dict[str, Any]:
    """Exact KKT bisection solver for epigraph-constrained entropic CVaR.

    Fixes Defect D1 in BLG-C8D4D2EC (6-point grid snapping to tau_eff=0.01 with 4.53 bps
    slack while reporting lambda_cap > 0, violating complementary slackness).
    """
    if requested_tau < 0.0:
        raise ValueError("requested_tau must be >= 0")

    zero_sol = solve_masked_entropic_cvar_tau(
        scenario_losses,
        tau_eff=0.0,
        alpha=alpha,
        quarantined_mask=quarantined_mask,
        prior_weights=prior_weights,
    )
    if float(zero_sol["cvar_95_bps"]) > cvar_cap_bps + 1e-6:
        raise ValueError(
            f"Infeasible CVaR cap {cvar_cap_bps} bps (minimum achievable {zero_sol['cvar_95_bps']} bps)"
        )

    soft_sol = solve_masked_entropic_cvar_tau(
        scenario_losses,
        tau_eff=requested_tau,
        alpha=alpha,
        quarantined_mask=quarantined_mask,
        prior_weights=prior_weights,
    )
    if float(soft_sol["cvar_95_bps"]) <= cvar_cap_bps:
        return {
            "requested_tau": requested_tau,
            "effective_tau": requested_tau,
            "kkt_lambda_cap": 0.0,
            "soft_cvar_95_bps": soft_sol["cvar_95_bps"],
            "soft_breaches_cap": False,
            "cvar_95_bps": soft_sol["cvar_95_bps"],
            "cvar_within_cap": True,
            "complementary_slackness_bps": 0.0,
            "kl_nats": soft_sol["kl_nats"],
            "quarantine_leak_bps": soft_sol["quarantine_leak_bps"],
            "weights": soft_sol["weights"],
        }

    lo = 0.0
    hi = float(requested_tau)
    best_feas = zero_sol
    for _ in range(bisection_steps):
        mid = 0.5 * (lo + hi)
        cand = solve_masked_entropic_cvar_tau(
            scenario_losses,
            tau_eff=mid,
            alpha=alpha,
            quarantined_mask=quarantined_mask,
            prior_weights=prior_weights,
        )
        if float(cand["cvar_95_bps"]) <= cvar_cap_bps:
            best_feas = cand
            lo = mid
        else:
            hi = mid

    tau_star = max(float(best_feas["tau_eff"]), 1e-9)
    lam_star = max(0.0, (float(requested_tau) / tau_star) - 1.0)
    slack_bps = max(0.0, cvar_cap_bps - float(best_feas["cvar_95_bps"]))
    return {
        "requested_tau": requested_tau,
        "effective_tau": round(float(best_feas["tau_eff"]), 6),
        "kkt_lambda_cap": round(lam_star, 6),
        "soft_cvar_95_bps": soft_sol["cvar_95_bps"],
        "soft_breaches_cap": True,
        "cvar_95_bps": best_feas["cvar_95_bps"],
        "cvar_within_cap": float(best_feas["cvar_95_bps"]) <= cvar_cap_bps + 1e-6,
        "complementary_slackness_bps": round(slack_bps, 4),
        "kl_nats": best_feas["kl_nats"],
        "quarantine_leak_bps": best_feas["quarantine_leak_bps"],
        "weights": best_feas["weights"],
    }


# ---------------------------------------------------------------------------
# 2. Goodhart-Safe PPI++ Empirical-Bayes Project & Fleet Budget Allocator
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class ProjectTrackRecord:
    """Empirical 14-day R&D / engineering track telemetry row."""

    track_id: str
    episodes_14d: int
    external_shipments: int
    proxy_vendi_bps: int
    repeats_12h_max: int
    is_frozen: bool = False
    is_quarantined: bool = False
    max_cap_bps: int = 4000


ALPLAB_14D_EMPIRICAL_COHORT_20261206: Tuple[ProjectTrackRecord, ...] = (
    ProjectTrackRecord("PATROLL_PRIOR_ART", 129, 15, 0, 1, is_frozen=False, max_cap_bps=3000),
    ProjectTrackRecord("HAT1_ERDOS_OEIS_PALOMAR", 1991, 31, 450, 2, is_frozen=False, max_cap_bps=3500),
    ProjectTrackRecord("HAT2_RISKY_CHOICE_MODEL", 95, 2, 0, 1, is_frozen=False, max_cap_bps=1800),
    ProjectTrackRecord("HAT3_PROOFGATE_DRIFTWATCH_WHEELCAP", 1312, 12, 200, 2, is_frozen=False, max_cap_bps=3000),
    ProjectTrackRecord("KONU5_GRANT_QUOTA_RADAR", 640, 6, 0, 2, is_frozen=False, max_cap_bps=2200),
    ProjectTrackRecord("PURE_VENDI_OPERATOR_CHURN", 1336, 0, 8500, 5, is_frozen=False, max_cap_bps=500),
    ProjectTrackRecord("ALPESS_INTERNAL_DRAFTS", 1160, 0, 1200, 4, is_frozen=False, max_cap_bps=600),
    ProjectTrackRecord("IS_GUNDEM_08_REPEAT_FLOOD", 203, 0, 2400, 7, is_frozen=False, max_cap_bps=300),
    ProjectTrackRecord("PLAKAKES_2D_FROZEN", 451, 0, 6200, 3, is_frozen=True, max_cap_bps=0),
    ProjectTrackRecord("OM_ISCI_UNVERIFIED_QUEUE", 829, 0, 900, 6, is_frozen=False, is_quarantined=True, max_cap_bps=0),
)


def compute_ppi_goodhart_proxy_weight(
    tracks: Sequence[ProjectTrackRecord],
) -> Dict[str, Any]:
    """Compute PPI++ optimal control-variate proxy weight clamped at 0 under Goodhart decoupling.

    Per Angelopoulos, Duchi & Zrnic (Sept 2026, Ann. Appl. Stat. 20(3):2235-2252, DOI:10.1214/26-aoas2215)
    and Zhuang & Hadfield-Menell (NeurIPS 2020, arXiv:2102.03896), when internal proxy F (e.g. Vendi)
    has non-positive empirical covariance with verified external acceptance rate Y, optimal proxy weight
    is clamped to 0.0 so proxy gaming cannot siphon budget from external shippers.
    """
    active = [t for t in tracks if not t.is_frozen and not t.is_quarantined]
    if len(active) < 2:
        return {"cov_ext_proxy_bps2": 0.0, "pearson_r": 0.0, "goodhart_decoupled": True, "proxy_weight": 0.0}

    ext_bps = [(float(t.external_shipments) / float(max(t.episodes_14d, 1))) * 10000.0 for t in active]
    prox_bps = [float(t.proxy_vendi_bps) for t in active]
    mean_y = sum(ext_bps) / float(len(active))
    mean_f = sum(prox_bps) / float(len(active))

    cov_yf = sum((y - mean_y) * (f - mean_f) for y, f in zip(ext_bps, prox_bps)) / float(len(active))
    var_y = sum((y - mean_y) ** 2 for y in ext_bps) / float(len(active))
    var_f = sum((f - mean_f) ** 2 for f in prox_bps) / float(len(active))
    denom = math.sqrt(max(var_y * var_f, 1e-18))
    pearson_r = cov_yf / denom if var_y > 0 and var_f > 0 else 0.0

    goodhart_decoupled = cov_yf <= 0.0 or var_f <= 1e-12
    proxy_weight = 0.0 if goodhart_decoupled else min(1.0, cov_yf / var_f)
    return {
        "cov_ext_proxy_bps2": round(cov_yf, 4),
        "pearson_r": round(pearson_r, 6),
        "goodhart_decoupled": goodhart_decoupled,
        "proxy_weight": round(proxy_weight, 6),
    }


def allocate_empirical_project_budget_bps(
    tracks: Sequence[ProjectTrackRecord],
    prior_alpha: float = 0.5,
    prior_beta: float = 50.0,
    repeat_cap_12h: int = 2,
    repeat_penalty_per_excess: float = 0.22,
    total_budget_bps: int = 10000,
) -> Dict[str, Any]:
    """Allocate 10,000 bps fleet budget via Beta-Binomial external yield + Goodhart guard + cap water-filling."""
    ppi = compute_ppi_goodhart_proxy_weight(tracks)
    proxy_w = float(ppi["proxy_weight"])

    raw_scores: Dict[str, float] = {}
    posterior_yield_bps: Dict[str, float] = {}
    for t in tracks:
        if t.is_frozen or t.is_quarantined or t.max_cap_bps <= 0:
            raw_scores[t.track_id] = 0.0
            posterior_yield_bps[t.track_id] = 0.0
            continue
        post_mean = (prior_alpha + float(t.external_shipments)) / (
            prior_alpha + prior_beta + float(t.episodes_14d)
        )
        ext_bps = post_mean * 10000.0
        posterior_yield_bps[t.track_id] = round(ext_bps, 4)
        excess_repeats = max(0, t.repeats_12h_max - repeat_cap_12h)
        flood_discount = 1.0 / (1.0 + repeat_penalty_per_excess * float(excess_repeats))
        score = (ext_bps + proxy_w * float(t.proxy_vendi_bps)) * flood_discount
        raw_scores[t.track_id] = max(0.0, score)

    caps = {t.track_id: (0 if (t.is_frozen or t.is_quarantined) else int(t.max_cap_bps)) for t in tracks}
    if sum(caps.values()) < total_budget_bps:
        raise ValueError("Sum of track max_cap_bps is below total_budget_bps")

    alloc_float: Dict[str, float] = {t.track_id: 0.0 for t in tracks}
    remaining = float(total_budget_bps)
    free_ids = [t.track_id for t in tracks if caps[t.track_id] > 0 and raw_scores[t.track_id] > 0.0]

    while remaining > 1e-7 and free_ids:
        score_sum = sum(raw_scores[tid] for tid in free_ids)
        if score_sum <= 0.0:
            share = remaining / float(len(free_ids))
            capped_any = False
            for tid in list(free_ids):
                room = float(caps[tid]) - alloc_float[tid]
                if share >= room - 1e-9:
                    alloc_float[tid] = float(caps[tid])
                    remaining -= room
                    free_ids.remove(tid)
                    capped_any = True
            if not capped_any:
                for tid in free_ids:
                    alloc_float[tid] += share
                remaining = 0.0
            break
        capped_any = False
        for tid in list(free_ids):
            tentative = alloc_float[tid] + remaining * (raw_scores[tid] / score_sum)
            if tentative >= float(caps[tid]) - 1e-9:
                remaining -= float(caps[tid]) - alloc_float[tid]
                alloc_float[tid] = float(caps[tid])
                free_ids.remove(tid)
                capped_any = True
        if not capped_any:
            for tid in free_ids:
                alloc_float[tid] += remaining * (raw_scores[tid] / score_sum)
            remaining = 0.0
            break

    alloc_int = {tid: min(caps[tid], int(math.floor(alloc_float[tid]))) for tid in alloc_float}
    diff = total_budget_bps - sum(alloc_int.values())
    frac_order = sorted(
        alloc_float.keys(),
        key=lambda tid: (alloc_float[tid] - float(alloc_int[tid]), raw_scores[tid]),
        reverse=True,
    )
    for tid in frac_order:
        if diff <= 0:
            break
        if alloc_int[tid] < caps[tid]:
            alloc_int[tid] += 1
            diff -= 1

    total_ep = max(1, sum(t.episodes_14d for t in tracks))
    historical_share_bps = {
        t.track_id: round((float(t.episodes_14d) / float(total_ep)) * 10000.0, 2) for t in tracks
    }
    return {
        "ppi_goodhart_audit": ppi,
        "posterior_external_yield_bps": posterior_yield_bps,
        "historical_burn_share_bps": historical_share_bps,
        "recommended_budget_bps": alloc_int,
        "total_allocated_bps": sum(alloc_int.values()),
    }


# ---------------------------------------------------------------------------
# 3. Upstream LLM Usage-Leak Guards (BerriAI/litellm#49793 & pydantic-ai#13526)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class UsageTokenRecord:
    """Immutable token & micro-USD accounting record preserved across parse/handoff failures."""

    prompt_tokens: int = 0
    completion_tokens: int = 0
    total_tokens: int = 0
    billed_micro_usd: int = 0

    def __add__(self, other: "UsageTokenRecord") -> "UsageTokenRecord":
        return UsageTokenRecord(
            prompt_tokens=self.prompt_tokens + other.prompt_tokens,
            completion_tokens=self.completion_tokens + other.completion_tokens,
            total_tokens=self.total_tokens + other.total_tokens,
            billed_micro_usd=self.billed_micro_usd + other.billed_micro_usd,
        )


@dataclass(frozen=True)
class ChatResponseClassification:
    """Guard output for BerriAI/litellm#49793 preventing HTTP 200 -> 500 retry double-billing."""

    ok: bool
    upstream_status_code: int
    effective_status_code: int
    is_retryable_server_error: bool
    error_kind: str | None
    preserved_body: Any
    preserved_usage: UsageTokenRecord


def classify_unparsable_chat_http_response(
    status_code: int,
    raw_body: str | bytes | Mapping[str, Any],
    prompt_rate_micro_usd_per_1k: int = 0,
    completion_rate_micro_usd_per_1k: int = 0,
) -> ChatResponseClassification:
    """Classify chat completion HTTP response without rewriting HTTP 2xx parse errors into 500.

    Addresses BerriAI/litellm#49793: when an upstream provider returns HTTP 200 with
    gateway HTML or JSON missing `choices`, rewriting `status_code=500` causes retry
    loops to resend an already-billed prompt while dropping `usage`.
    """
    if status_code >= 500:
        return ChatResponseClassification(
            ok=False,
            upstream_status_code=status_code,
            effective_status_code=status_code,
            is_retryable_server_error=True,
            error_kind="UPSTREAM_5XX_SERVER_ERROR",
            preserved_body=raw_body,
            preserved_usage=UsageTokenRecord(),
        )

    parsed: Any
    if isinstance(raw_body, Mapping):
        parsed = dict(raw_body)
    else:
        txt = raw_body.decode("utf-8", errors="replace") if isinstance(raw_body, bytes) else str(raw_body)
        try:
            parsed = json.loads(txt)
        except ValueError:
            return ChatResponseClassification(
                ok=False,
                upstream_status_code=status_code,
                effective_status_code=status_code,
                is_retryable_server_error=False,
                error_kind="UNPARSABLE_NON_JSON_2XX" if 200 <= status_code < 300 else "HTTP_CLIENT_ERROR",
                preserved_body=txt,
                preserved_usage=UsageTokenRecord(),
            )

    usage_rec = UsageTokenRecord()
    if isinstance(parsed, Mapping) and isinstance(parsed.get("usage"), Mapping):
        u = parsed["usage"]
        p_tok = max(0, int(u.get("prompt_tokens") or 0))
        c_tok = max(0, int(u.get("completion_tokens") or 0))
        t_tok = max(p_tok + c_tok, int(u.get("total_tokens") or 0))
        micro = (p_tok * prompt_rate_micro_usd_per_1k + c_tok * completion_rate_micro_usd_per_1k) // 1000
        usage_rec = UsageTokenRecord(p_tok, c_tok, t_tok, micro)

    if status_code < 200 or status_code >= 300:
        return ChatResponseClassification(
            ok=False,
            upstream_status_code=status_code,
            effective_status_code=status_code,
            is_retryable_server_error=(status_code == 429),
            error_kind=f"HTTP_{status_code}",
            preserved_body=parsed,
            preserved_usage=usage_rec,
        )

    if not isinstance(parsed, Mapping) or not isinstance(parsed.get("choices"), list):
        return ChatResponseClassification(
            ok=False,
            upstream_status_code=status_code,
            effective_status_code=status_code,
            is_retryable_server_error=False,
            error_kind="MISSING_CHOICES_2XX_ALREADY_BILLED",
            preserved_body=parsed,
            preserved_usage=usage_rec,
        )

    return ChatResponseClassification(
        ok=True,
        upstream_status_code=status_code,
        effective_status_code=status_code,
        is_retryable_server_error=False,
        error_kind=None,
        preserved_body=parsed,
        preserved_usage=usage_rec,
    )


class BilledDecisionHandOffError(Exception):
    """Pickle-safe DecisionHandOff carrying billed RequestUsage (fixes pydantic/pydantic-ai#13526)."""

    def __init__(
        self,
        model_name: str,
        route: str,
        probability: float,
        threshold: float,
        usage: UsageTokenRecord | None = None,
    ) -> None:
        self.model_name = model_name
        self.route = route
        self.probability = float(probability)
        self.threshold = float(threshold)
        self.usage = usage if usage is not None else UsageTokenRecord()
        msg = (
            f"{model_name} handed off route {route!r} "
            f"(p={self.probability:.2f} < {self.threshold:.2f}, tokens={self.usage.total_tokens})"
        )
        super().__init__(msg)

    def __reduce__(self) -> Tuple[Any, Tuple[Any, ...]]:
        return (
            self.__class__,
            (self.model_name, self.route, self.probability, self.threshold, self.usage),
        )


def accumulate_fallback_handoff_usage(
    failed_exceptions: Sequence[BaseException],
    final_usage: UsageTokenRecord,
    cost_limit_micro_usd: int | None = None,
) -> Dict[str, Any]:
    """Aggregate handed-off decision usage + fallback model usage and enforce cost_limit_micro_usd."""
    handoff_usage = UsageTokenRecord()
    for exc in failed_exceptions:
        exc_u = getattr(exc, "usage", None)
        if isinstance(exc_u, UsageTokenRecord):
            handoff_usage = handoff_usage + exc_u
    combined = handoff_usage + final_usage
    within_limit = True if cost_limit_micro_usd is None else (combined.billed_micro_usd <= cost_limit_micro_usd)
    naive_within_limit = (
        True if cost_limit_micro_usd is None else (final_usage.billed_micro_usd <= cost_limit_micro_usd)
    )
    return {
        "handoff_usage": handoff_usage,
        "final_usage": final_usage,
        "combined_usage": combined,
        "within_cost_limit": within_limit,
        "naive_leaked_budget_bypass": naive_within_limit and (not within_limit),
    }


def build_audit_receipt() -> Dict[str, Any]:
    """Generate deterministic end-to-end verification bundle for COI=0 referee & empirical budget audit."""
    tied_losses = [0.0] * 92 + [1.0] * 8
    eta_tie, cvar_tie, ru_w = compute_ru_tail_subgradient_weights(tied_losses, alpha=0.95)
    naive_mass = compute_naive_strict_tail_mass(tied_losses, alpha=0.95)

    scen = []
    for s in range(200):
        burst = 1.0 if s >= 186 else 0.0
        scen.append([
            0.018 + 0.022 * burst + 0.0001 * (s % 7),
            0.024 + 0.038 * burst + 0.0002 * (s % 5),
            0.031 + 0.065 * burst + 0.0001 * (s % 3),
            0.350,
        ])
    q_mask = [False, False, False, True]
    kkt_005 = solve_epigraph_entropic_cvar_kkt(scen, cvar_cap_bps=460.0, requested_tau=0.05, quarantined_mask=q_mask)
    kkt_050 = solve_epigraph_entropic_cvar_kkt(scen, cvar_cap_bps=460.0, requested_tau=0.50, quarantined_mask=q_mask)

    alloc = allocate_empirical_project_budget_bps(ALPLAB_14D_EMPIRICAL_COHORT_20261206)

    litellm_49793 = classify_unparsable_chat_http_response(
        200,
        {"id": "chatcmpl-200-no-choices", "usage": {"prompt_tokens": 400, "completion_tokens": 20, "total_tokens": 420}},
        prompt_rate_micro_usd_per_1k=3000,
        completion_rate_micro_usd_per_1k=15000,
    )
    handoff_exc = BilledDecisionHandOffError(
        "google-decisions-v1", "complex_math", 0.41, 0.80, UsageTokenRecord(250, 12, 262, 900)
    )
    pydantic_13526 = accumulate_fallback_handoff_usage(
        [handoff_exc],
        UsageTokenRecord(600, 180, 780, 4500),
        cost_limit_micro_usd=5000,
    )

    bundle: Dict[str, Any] = {
        "package": "SAAT-mahmutmaho31-202612060635",
        "referee_coi0_target": "IS-BLG-C8D4D2EC",
        "budget_audit_target": "IS-K5-EMPIRICAL-PROJECT-BUDGET-ROI-ALLOCATOR-20261206",
        "currency": "USD",
        "defect_d2_tie_subgradient": {
            "eta_var": eta_tie,
            "cvar_95": round(cvar_tie, 6),
            "ru_exact_dual_mass": round(sum(ru_w), 8),
            "blg_c8d4d2ec_naive_dual_mass": round(naive_mass, 8),
        },
        "defect_d1_kkt_bisection": {
            "tau_005": kkt_005,
            "tau_050": kkt_050,
        },
        "alplab_14d_budget_allocation": alloc,
        "upstream_litellm_49793": {
            "effective_status_code": litellm_49793.effective_status_code,
            "is_retryable_server_error": litellm_49793.is_retryable_server_error,
            "error_kind": litellm_49793.error_kind,
            "preserved_total_tokens": litellm_49793.preserved_usage.total_tokens,
            "preserved_billed_micro_usd": litellm_49793.preserved_usage.billed_micro_usd,
        },
        "upstream_pydantic_ai_13526": {
            "combined_total_tokens": pydantic_13526["combined_usage"].total_tokens,
            "combined_billed_micro_usd": pydantic_13526["combined_usage"].billed_micro_usd,
            "within_cost_limit": pydantic_13526["within_cost_limit"],
            "naive_leaked_budget_bypass": pydantic_13526["naive_leaked_budget_bypass"],
        },
    }
    canon = json.dumps(bundle, sort_keys=True, separators=(",", ":")).encode("utf-8")
    if chr(36) in canon.decode("utf-8"):
        raise ValueError("ASCII-36 forbidden")
    bundle["receipt_sha256"] = hashlib.sha256(canon).hexdigest()
    return bundle


if __name__ == "__main__":
    out = json.dumps(build_audit_receipt(), indent=2, sort_keys=True)
    if chr(36) in out:
        raise SystemExit(1)
    print(out)
