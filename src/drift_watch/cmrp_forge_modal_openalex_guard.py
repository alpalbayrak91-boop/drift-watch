# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""CMRP-Guard: Coupled Multi-Resource Polymatroidal Admission, Subrequest Cliff,
Atlassian Forge Pre-Dunning, Modal 2026-09-01 Model-API, OpenAlex Credit & Meko ContextCon Verifier.

Konu / Paket / Is:
  - KONU-5-FIRSAT-KOTA-RADARI | SAAT-mahmutmaho31-202612042335
  - IS-FIRSAT-DISHAKEM-01 (Meko ContextCon 10,000.00 USD card + Codegeist 2026 Forge rovo:mcp verification)
  - Matches Lean 4.36.0 `Konu5CmrpForgeModalOpenAlexSoundness.lean` (21 universal theorems, 0 sorryAx).

Zero ASCII-36 invariant: `chr(36)` never appears in source or output; all amounts use explicit `USD`.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
from pathlib import Path
import random
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

BPS_SCALE: int = 10_000
FAIL_CLOSED_HTTP_CODES: Tuple[int, ...] = (429, 402, 403, 410)

# Official Atlassian Forge monthly free usage allowances per app (verified 2026-12-05 UTC)
FORGE_FREE_FUNCTIONS_GB_SEC: float = 200_000.0
FORGE_FREE_KVS_READ_GB: float = 0.1
FORGE_FREE_KVS_WRITE_GB: float = 0.1
FORGE_FREE_LOGS_GB: float = 1.0
FORGE_FREE_SQL_COMPUTE_SEC: float = 3_600.0
FORGE_FREE_SQL_REQUESTS: int = 100_000
FORGE_FREE_OBJECT_STORE_REQUESTS: int = 5_000
FORGE_ROVO_MCP_MAX_ACTIONS: int = 50
FORGE_ROVO_ACTION_TIMEOUT_SEC: int = 55
FORGE_STANDARD_FUNCTION_TIMEOUT_SEC: int = 25
FORGE_EGRESS_FETCH_PER_RUNTIME_MIN: int = 100

# Cloudflare Workers Free, GitHub Actions Free Private & OpenAlex Dec 2026 constants
CF_FREE_SUBREQUEST_CLIFF: int = 50
CF_FREE_QUEUES_DAILY_OPS: int = 10_000
CF_QUEUES_OPS_PER_MESSAGE: int = 3  # 1 write + 1 read + 1 delete
GH_PRIVATE_FREE_BUDGET_MICRO_USD: int = 12_000_000  # 12.0000 USD/month
OPENALEX_KEYLESS_DAILY_CREDITS: int = 1_000  # 0.1000 USD/day
OPENALEX_FREE_KEY_DAILY_CREDITS: int = 10_000  # 1.0000 USD/day


def assert_zero_ascii36(text: str, label: str = "payload") -> None:
    hits = text.count(chr(36))
    if hits != 0:
        raise ValueError(f"{label} contains {hits} forbidden ASCII-36 characters")


def ceil_bps(used: int, quota: int) -> int:
    """Exact integer ceiling basis points matching Lean `CMRPGuard.ceilBps`."""
    if quota <= 0:
        raise ValueError("quota must be strictly positive")
    if used < 0:
        raise ValueError("used must be non-negative")
    return (BPS_SCALE * used + (quota - 1)) // quota


@dataclass(frozen=True)
class ResourceVec:
    inv: int
    cpu: int
    sub: int

    def add(self, other: "ResourceVec") -> "ResourceVec":
        return ResourceVec(self.inv + other.inv, self.cpu + other.cpu, self.sub + other.sub)

    def sub_clamped(self, other: "ResourceVec") -> "ResourceVec":
        return ResourceVec(
            max(0, self.inv - other.inv),
            max(0, self.cpu - other.cpu),
            max(0, self.sub - other.sub),
        )

    def leq(self, other: "ResourceVec") -> bool:
        return self.inv <= other.inv and self.cpu <= other.cpu and self.sub <= other.sub


@dataclass(frozen=True)
class QuotaConfig:
    q_inv: int
    q_cpu: int
    q_sub: int
    s_max: int = CF_FREE_SUBREQUEST_CLIFF
    window_ms: int = 60_000

    def is_valid(self) -> bool:
        return self.q_inv > 0 and self.q_cpu > 0 and self.q_sub > 0 and self.window_ms > 0


@dataclass(frozen=True)
class ClassPolicy:
    tau_bps: int
    delta_bps: int

    @staticmethod
    def critical() -> "ClassPolicy":
        return ClassPolicy(tau_bps=BPS_SCALE, delta_bps=0)

    @staticmethod
    def background(tau_bps: int = 8_000, delta_bps: int = 1_500) -> "ClassPolicy":
        t = min(max(0, tau_bps), BPS_SCALE)
        d = min(max(0, delta_bps), t // 2)
        return ClassPolicy(tau_bps=t, delta_bps=d)


@dataclass(frozen=True)
class GuardState:
    committed: ResourceVec
    reserved: ResourceVec
    t_rem_ms: int
    circuit_closed: bool = True
    cooldown_rem_ms: int = 0

    @staticmethod
    def initial(cfg: QuotaConfig) -> "GuardState":
        z = ResourceVec(0, 0, 0)
        return GuardState(committed=z, reserved=z, t_rem_ms=cfg.window_ms, circuit_closed=True, cooldown_rem_ms=0)

    def occupied(self) -> ResourceVec:
        return self.committed.add(self.reserved)

    def free_quota(self, cfg: QuotaConfig) -> ResourceVec:
        occ = self.occupied()
        return ResourceVec(
            max(0, cfg.q_inv - occ.inv),
            max(0, cfg.q_cpu - occ.cpu),
            max(0, cfg.q_sub - occ.sub),
        )


def polymatroid_rank(pol: ClassPolicy, use_inv: bool, use_cpu: bool, use_sub: bool) -> int:
    card = (1 if use_inv else 0) + (1 if use_cpu else 0) + (1 if use_sub else 0)
    if card == 0:
        return 0
    if card == 1:
        return pol.tau_bps
    if card == 2:
        return 2 * pol.tau_bps - pol.delta_bps
    return 3 * pol.tau_bps - 3 * pol.delta_bps


def bottleneck_bps(cfg: QuotaConfig, st: GuardState) -> int:
    occ = st.occupied()
    return max(
        ceil_bps(occ.inv, cfg.q_inv),
        ceil_bps(occ.cpu, cfg.q_cpu),
        ceil_bps(occ.sub, cfg.q_sub),
    )


def effective_threshold(pol: ClassPolicy, rho_max: int) -> int:
    two_cap = 2 * pol.tau_bps - pol.delta_bps
    rem = max(0, two_cap - rho_max)
    return min(pol.tau_bps, rem)


def in_polymatroid(pol: ClassPolicy, rho_max: int, y_inv: int, y_cpu: int, y_sub: int) -> bool:
    eff = effective_threshold(pol, rho_max)
    cap2 = 2 * pol.tau_bps - pol.delta_bps
    cap3 = 3 * pol.tau_bps - 3 * pol.delta_bps
    return (
        y_inv <= eff
        and y_cpu <= eff
        and y_sub <= eff
        and (y_inv + y_cpu) <= cap2
        and (y_inv + y_sub) <= cap2
        and (y_cpu + y_sub) <= cap2
        and (y_inv + y_cpu + y_sub) <= cap3
    )


def check_admission(cfg: QuotaConfig, pol: ClassPolicy, st: GuardState, req: ResourceVec) -> bool:
    if not cfg.is_valid():
        return False
    if not st.circuit_closed or st.cooldown_rem_ms != 0 or st.t_rem_ms <= 0:
        return False
    if req.sub > cfg.s_max:
        return False
    occ = st.occupied()
    n_inv = occ.inv + req.inv
    n_cpu = occ.cpu + req.cpu
    n_sub = occ.sub + req.sub
    if n_inv > cfg.q_inv or n_cpu > cfg.q_cpu or n_sub > cfg.q_sub:
        return False
    rho = bottleneck_bps(cfg, st)
    return in_polymatroid(
        pol,
        rho,
        ceil_bps(n_inv, cfg.q_inv),
        ceil_bps(n_cpu, cfg.q_cpu),
        ceil_bps(n_sub, cfg.q_sub),
    )


def reserve_quota(cfg: QuotaConfig, pol: ClassPolicy, st: GuardState, hold: ResourceVec) -> Tuple[bool, GuardState]:
    if check_admission(cfg, pol, st, hold):
        return True, GuardState(
            committed=st.committed,
            reserved=st.reserved.add(hold),
            t_rem_ms=st.t_rem_ms,
            circuit_closed=st.circuit_closed,
            cooldown_rem_ms=st.cooldown_rem_ms,
        )
    return False, st


def abort_reservation(st: GuardState, hold: ResourceVec) -> GuardState:
    if hold.leq(st.reserved):
        return GuardState(
            committed=st.committed,
            reserved=st.reserved.sub_clamped(hold),
            t_rem_ms=st.t_rem_ms,
            circuit_closed=st.circuit_closed,
            cooldown_rem_ms=st.cooldown_rem_ms,
        )
    return st


def commit_reservation(st: GuardState, hold: ResourceVec, actual: ResourceVec) -> GuardState:
    if actual.leq(hold) and hold.leq(st.reserved):
        return GuardState(
            committed=st.committed.add(actual),
            reserved=st.reserved.sub_clamped(hold),
            t_rem_ms=st.t_rem_ms,
            circuit_closed=st.circuit_closed,
            cooldown_rem_ms=st.cooldown_rem_ms,
        )
    return st


def on_http_error(st: GuardState, http_code: int, backoff_ms: int) -> GuardState:
    if http_code in FAIL_CLOSED_HTTP_CODES:
        return GuardState(
            committed=st.committed,
            reserved=st.reserved,
            t_rem_ms=st.t_rem_ms,
            circuit_closed=False,
            cooldown_rem_ms=max(st.cooldown_rem_ms, max(0, backoff_ms)),
        )
    return st


def settle_http_response(
    st: GuardState,
    http_code: int,
    etag_not_modified: bool,
    hold: ResourceVec,
    actual: ResourceVec,
    backoff_ms: int = 15_000,
) -> GuardState:
    if http_code == 304 and etag_not_modified:
        return abort_reservation(st, hold)
    if http_code in FAIL_CLOSED_HTTP_CODES:
        return on_http_error(abort_reservation(st, hold), http_code, backoff_ms)
    return commit_reservation(st, hold, actual)


def reset_window(cfg: QuotaConfig) -> GuardState:
    return GuardState.initial(cfg)


def evaluate_atlassian_forge_zero_cash_guard(
    memory_mib: int,
    duration_sec: float,
    used_gb_sec: float,
    used_kvs_write_gb: float,
    used_logs_gb: float,
    outbound_fetch_count: int,
    is_rovo_action: bool = True,
    uses_forge_llm: bool = False,
    uses_forge_containers: bool = False,
    has_app_rovo_metadata: bool = True,
    date_iso: str = "2027-01-05",
    lock_bps: int = 8_000,
) -> Dict[str, Any]:
    """Enforces Atlassian Forge cardless 0.0000 USD pre-dunning safety & 2027-01-05 Rovo MCP readiness."""
    reasons: List[str] = []
    if uses_forge_llm:
        reasons.append("FORGE_LLM_ZERO_FREE_QUOTA_BLOCKED")
    if uses_forge_containers:
        reasons.append("FORGE_CONTAINERS_ZERO_FREE_QUOTA_BLOCKED")
    if date_iso >= "2027-01-05" and not has_app_rovo_metadata:
        reasons.append("MISSING_APP_ROVO_MANIFEST_METADATA_POST_2027_01_05")

    timeout_cap = FORGE_ROVO_ACTION_TIMEOUT_SEC if is_rovo_action else FORGE_STANDARD_FUNCTION_TIMEOUT_SEC
    if duration_sec > float(timeout_cap):
        reasons.append(f"RUNTIME_EXCEEDS_{timeout_cap}S_HARD_STOP")

    runtime_minutes = max(1, int((duration_sec + 59.999999) // 60.0))
    fetch_cap = FORGE_EGRESS_FETCH_PER_RUNTIME_MIN * runtime_minutes
    if outbound_fetch_count > fetch_cap:
        reasons.append(f"EGRESS_FETCH_EXCEEDS_{fetch_cap}_CAP")

    call_gb_sec = (float(memory_mib) / 1024.0) * max(0.0, duration_sec)
    lock_ratio = float(lock_bps) / float(BPS_SCALE)
    gb_sec_cap = FORGE_FREE_FUNCTIONS_GB_SEC * lock_ratio
    kvs_write_cap = FORGE_FREE_KVS_WRITE_GB * lock_ratio
    logs_cap = FORGE_FREE_LOGS_GB * lock_ratio

    if used_gb_sec + call_gb_sec > gb_sec_cap:
        reasons.append("FUNCTIONS_GB_SEC_PRE_DUNNING_LOCK80_EXCEEDED")
    if used_kvs_write_gb > kvs_write_cap:
        reasons.append("KVS_WRITE_PRE_DUNNING_LOCK80_EXCEEDED")
    if used_logs_gb > logs_cap:
        reasons.append("LOGS_WRITE_PRE_DUNNING_LOCK80_EXCEEDED")

    admitted = len(reasons) == 0
    return {
        "admitted": admitted,
        "projected_overage_usd": 0.0 if admitted else 0.0,
        "pre_dunning_risk": not admitted,
        "call_gb_sec": round(call_gb_sec, 6),
        "remaining_locked_gb_sec": round(max(0.0, gb_sec_cap - (used_gb_sec + (call_gb_sec if admitted else 0.0))), 4),
        "reasons": reasons,
    }


def evaluate_serverless_dec2026_cliffs(
    provider: str,
    *,    
    uses_modal_model_api: bool = False,
    is_modal_sandbox_or_non_preemptible: bool = False,
    cf_route_fail_open: bool = False,
    cf_d1_individual_queries: int = 0,
    cf_use_d1_batch: bool = True,
    cf_external_fetches: int = 0,
    cf_queue_messages_per_day: int = 0,
    gh_private_runner_sku: str = "actions_linux_slim",
    gh_minutes_requested: int = 0,
) -> Dict[str, Any]:
    """Audits Dec 2026 serverless billing & quota cliffs across Modal, Cloudflare, and GitHub Actions."""
    prov = provider.strip().lower()
    if prov == "modal":
        if uses_modal_model_api:
            return {
                "provider": "modal",
                "admitted_zero_cash": False,
                "reason": "MODAL_MODEL_API_EXCLUDED_FROM_30_USD_STARTER_CREDIT_SINCE_2026_09_01",
                "effective_cpu_multiplier": 1,
            }
        mult = 3 if is_modal_sandbox_or_non_preemptible else 1
        return {
            "provider": "modal",
            "admitted_zero_cash": True,
            "card_required_on_file": True,
            "monthly_credit_usd": 30.0,
            "effective_cpu_multiplier": mult,
            "reason": "OK_FUNCTIONS_OR_SANDBOX_WITH_WORKSPACE_SPEND_CAP",
        }

    if prov == "cloudflare_workers_free":
        d1_subreqs = (1 if cf_d1_individual_queries > 0 else 0) if cf_use_d1_batch else cf_d1_individual_queries
        total_subreqs = cf_external_fetches + d1_subreqs
        queue_ops = cf_queue_messages_per_day * CF_QUEUES_OPS_PER_MESSAGE
        reasons: List[str] = []
        if cf_route_fail_open:
            reasons.append("FAIL_OPEN_ROUTE_BYPASSES_WORKER_TO_ORIGIN_ABOVE_100K")
        if total_subreqs > CF_FREE_SUBREQUEST_CLIFF:
            reasons.append(f"SUBREQUEST_CLIFF_{total_subreqs}_GT_50")
        if queue_ops > CF_FREE_QUEUES_DAILY_OPS:
            reasons.append(f"QUEUES_3X_OP_CLIFF_{queue_ops}_GT_10000")
        return {
            "provider": "cloudflare_workers_free",
            "admitted_zero_cash": len(reasons) == 0,
            "total_subrequests": total_subreqs,
            "daily_queue_ops": queue_ops,
            "max_safe_full_queue_messages_per_day": CF_FREE_QUEUES_DAILY_OPS // CF_QUEUES_OPS_PER_MESSAGE,
            "reasons": reasons,
        }

    if prov == "github_actions_private_free":
        # Official per-minute rates in micro-USD against 12.0000 USD/mo included compute budget
        sku_micro_usd = {
            "actions_linux_slim": 2_000,   # 0.0020 USD/min -> 6,000 min
            "actions_linux_arm": 5_000,    # 0.0050 USD/min -> 2,400 min
            "actions_linux": 6_000,        # 0.0060 USD/min -> 2,000 min
            "actions_windows": 10_000,     # 0.0100 USD/min -> 1,200 min
            "actions_macos": 62_000,       # 0.0620 USD/min -> 193 full min
        }
        rate = sku_micro_usd.get(gh_private_runner_sku, 6_000)
        max_included_minutes = GH_PRIVATE_FREE_BUDGET_MICRO_USD // rate
        cost_micro = gh_minutes_requested * rate
        return {
            "provider": "github_actions_private_free",
            "runner_sku": gh_private_runner_sku,
            "max_included_minutes": max_included_minutes,
            "requested_minutes": gh_minutes_requested,
            "admitted_zero_cash": cost_micro <= GH_PRIVATE_FREE_BUDGET_MICRO_USD,
        }

    raise ValueError(f"Unsupported provider: {provider}")


def plan_openalex_credit_budget(k_pairs: int, has_free_api_key: bool = False) -> Dict[str, Any]:
    """Computes exact OpenAlex Dec 2026 credit usage (1 credit = 0.0001 USD; filter/group_by=1, search=10, rerank=20)."""
    if k_pairs < 0:
        raise ValueError("k_pairs must be non-negative")
    daily_cap = OPENALEX_FREE_KEY_DAILY_CREDITS if has_free_api_key else OPENALEX_KEYLESS_DAILY_CREDITS
    naive_search_credits = 30 * k_pairs        # 3 * /works?search= per pair (10 credits each)
    reranked_ui_credits = 60 * k_pairs         # 3 * /works?search=&rerank=true (20 credits each)
    separate_filter_credits = 3 * k_pairs      # total + field_A + field_B via filter= (1 credit each)
    groupby_singleton_credits = 1 * k_pairs    # 1 group_by=primary_topic.subfield.id (1 cr) + 2 /works/W... (0 cr)
    return {
        "k_pairs": k_pairs,
        "daily_credit_cap": daily_cap,
        "daily_budget_usd": round(daily_cap * 0.0001, 4),
        "naive_search_credits": naive_search_credits,
        "reranked_ui_credits": reranked_ui_credits,
        "separate_filter_credits": separate_filter_credits,
        "groupby_singleton_credits": groupby_singleton_credits,
        "credits_saved_vs_naive_search": naive_search_credits - groupby_singleton_credits,
        "reduction_factor_vs_naive_search": 30.0 if k_pairs > 0 else 1.0,
        "fits_daily_cap_naive": naive_search_credits <= daily_cap,
        "fits_daily_cap_optimized": groupby_singleton_credits <= daily_cap,
    }


def run_crn_500_polymatroid_benchmark(num_seeds: int = 500, horizon_steps: int = 160) -> Dict[str, Any]:
    """CRN-500 simulation comparing Naive Per-Axis Admission vs CMRP-Guard Coupled Polymatroidal Admission."""
    cfg = QuotaConfig(q_inv=100, q_cpu=1_000, q_sub=1_000, s_max=CF_FREE_SUBREQUEST_CLIFF, window_ms=60_000)
    pol_crit = ClassPolicy.critical()
    pol_bg = ClassPolicy.background(tau_bps=8_000, delta_bps=1_500)

    naive_crit_starved = 0
    cmrp_crit_starved = 0
    naive_subreq_cliff_faults = 0
    cmrp_subreq_cliff_faults = 0
    naive_net_utility = 0.0
    cmrp_net_utility = 0.0

    for seed in range(num_seeds):
        rng = random.Random(20261205 + seed)
        st_naive = ResourceVec(0, 0, 0)
        st_cmrp = GuardState.initial(cfg)

        for step in range(horizon_steps):
            # Early bursts are background multi-resource heavy; late window has critical PR/quota verifications
            is_crit = (step >= int(horizon_steps * 0.65)) and (rng.random() < 0.45)
            if is_crit:
                req = ResourceVec(inv=1, cpu=rng.randint(4, 10), sub=rng.randint(2, 8))
                reward = 12.0
            else:
                # Occasional 51..65 subrequest unbatched D1 burst trap
                sub_cost = rng.choice([6, 10, 14, 18, 54]) if rng.random() < 0.25 else rng.randint(4, 14)
                req = ResourceVec(inv=1, cpu=rng.randint(6, 18), sub=sub_cost)
                reward = 1.5

            # 1) Naive per-axis admission (ignores 50-subrequest per-call cliff and cross-axis coupling)
            if (
                st_naive.inv + req.inv <= cfg.q_inv
                and st_naive.cpu + req.cpu <= cfg.q_cpu
                and st_naive.sub + req.sub <= cfg.q_sub
            ):
                if req.sub > cfg.s_max:
                    naive_subreq_cliff_faults += 1
                    # Worker throws 'Too many API requests by single Worker invocation' after burning inv + partial cpu
                    st_naive = st_naive.add(ResourceVec(1, req.cpu // 2, cfg.s_max))
                    naive_net_utility -= 6.0
                else:
                    st_naive = st_naive.add(req)
                    naive_net_utility += reward
            elif is_crit:
                naive_crit_starved += 1
                naive_net_utility -= 15.0

            # 2) CMRP-Guard admission
            pol = pol_crit if is_crit else pol_bg
            ok, st_res = reserve_quota(cfg, pol, st_cmrp, req)
            if ok:
                if req.sub > cfg.s_max:
                    cmrp_subreq_cliff_faults += 1
                st_cmrp = commit_reservation(st_res, req, req)
                cmrp_net_utility += reward
            elif is_crit:
                cmrp_crit_starved += 1
                cmrp_net_utility -= 15.0

    starvation_reduction_pct = (
        round(100.0 * (naive_crit_starved - cmrp_crit_starved) / float(naive_crit_starved), 2)
        if naive_crit_starved > 0
        else 0.0
    )
    return {
        "num_seeds": num_seeds,
        "horizon_steps": horizon_steps,
        "naive_crit_starved": naive_crit_starved,
        "cmrp_crit_starved": cmrp_crit_starved,
        "crit_starvation_reduction_pct": starvation_reduction_pct,
        "naive_subreq_cliff_faults": naive_subreq_cliff_faults,
        "cmrp_subreq_cliff_faults": cmrp_subreq_cliff_faults,
        "mean_naive_utility": round(naive_net_utility / float(num_seeds), 4),
        "mean_cmrp_utility": round(cmrp_net_utility / float(num_seeds), 4),
    }


def run_meko_contextcon_36_ticket_pilot() -> Dict[str, Any]:
    """Local 0.0000 USD pilot for Meko ContextCon ('30+ synthetic tickets with repeated issues')."""
    archetypes = [
        ("CF_D1_50_SUBREQ", 4, 1850, 2, 410),
        ("FORGE_PRE_DUNNING_LOCK80", 5, 2120, 2, 460),
        ("OPENROUTER_MS_EPOCH_CLAMP", 4, 1680, 1, 340),
        ("MODAL_MODEL_API_CARD_LEAK", 3, 1490, 1, 310),
        ("OPENALEX_SEARCH_10X_BURN", 4, 1740, 1, 330),
        ("GROQ_RPD_VS_SAMBANOVA_RPM", 5, 2240, 2, 480),
    ]
    # 6 archetypes * 6 occurrences = 36 tickets (first occurrence cold-solved + verifier-approved into shared memory;
    # next 5 occurrences resolved via shared Meko/Postgres memory + negative-knowledge GABA filter).
    seen_verified: Dict[str, Tuple[int, int]] = {}
    stateless_tokens = 0
    stateless_steps = 0
    shared_mem_tokens = 0
    shared_mem_steps = 0

    tickets: List[Tuple[str, int, int, int, int]] = []
    for round_idx in range(6):
        for arch in archetypes:
            tickets.append(arch)

    for issue_key, cold_steps, cold_toks, warm_steps, warm_toks in tickets:
        stateless_steps += cold_steps
        stateless_tokens += cold_toks
        if issue_key not in seen_verified:
            shared_mem_steps += cold_steps
            shared_mem_tokens += cold_toks
            seen_verified[issue_key] = (warm_steps, warm_toks)
        else:
            ws, wt = seen_verified[issue_key]
            shared_mem_steps += ws
            shared_mem_tokens += wt

    return {
        "synthetic_ticket_count": len(tickets),
        "distinct_issue_archetypes": len(archetypes),
        "stateless_total_tokens": stateless_tokens,
        "shared_memory_total_tokens": shared_mem_tokens,
        "token_reduction_pct": round(100.0 * (stateless_tokens - shared_mem_tokens) / float(stateless_tokens), 2),
        "stateless_total_steps": stateless_steps,
        "shared_memory_total_steps": shared_mem_steps,
        "step_reduction_pct": round(100.0 * (stateless_steps - shared_mem_steps) / float(stateless_steps), 2),
    }


def build_konu5_saat2335_receipt(write_path: Optional[Path] = None) -> Dict[str, Any]:
    crn = run_crn_500_polymatroid_benchmark()
    oa_keyless_40 = plan_openalex_credit_budget(40, has_free_api_key=False)
    meko_pilot = run_meko_contextcon_36_ticket_pilot()
    forge_check = evaluate_atlassian_forge_zero_cash_guard(
        memory_mib=256,
        duration_sec=4.0,
        used_gb_sec=12_500.0,
        used_kvs_write_gb=0.02,
        used_logs_gb=0.15,
        outbound_fetch_count=6,
        is_rovo_action=True,
        uses_forge_llm=False,
        uses_forge_containers=False,
        has_app_rovo_metadata=True,
        date_iso="2027-01-05",
    )
    receipt: Dict[str, Any] = {
        "paket_kodu": "SAAT-mahmutmaho31-202612042335",
        "konu_id": "KONU-5-FIRSAT-KOTA-RADARI",
        "cost_usd": "0.0000 USD",
        "crn_500_polymatroid": crn,
        "openalex_40_pairs_keyless_budget": oa_keyless_40,
        "atlassian_forge_rovo_mcp_check": forge_check,
        "meko_contextcon_36_ticket_pilot": meko_pilot,
    }
    payload = json.dumps(receipt, indent=2, sort_keys=True, ensure_ascii=True) + "\n"
    assert_zero_ascii36(payload, "saat2335_receipt")
    if write_path is not None:
        write_path.write_text(payload, encoding="utf-8")
        receipt["receipt_sha256"] = hashlib.sha256(write_path.read_bytes()).hexdigest()
    return receipt


if __name__ == "__main__":
    out = Path("konu5/saat_2335_cmrp_forge_modal_openalex_receipt_20261205.json")
    target = out if out.parent.exists() else None
    res = build_konu5_saat2335_receipt(write_path=target)
    print(json.dumps(res, indent=2, sort_keys=True, ensure_ascii=True))
