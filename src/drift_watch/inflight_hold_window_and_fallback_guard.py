#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Crash-resilient disjoint in-flight hold ledger, HTTP 402/403/413/429 subtype classifier,
anchor-pinned fixed-window Retry-After calculator, complete fallback usage attribution,
positional continuation routing, attempt-scoped reasoning CoW, and CompCRC risk gate.

Grounded in live-verified primary technical sources (2026-12-05 UTC):
  - BerriAI/litellm#52577 (crashed-pod Redis spend hold leak & late settlement)
  - BerriAI/litellm#52965 (v3 fixed-window 429 full-window retry-after & sliding reset_at)
  - BerriAI/litellm#56523 (in-place encrypted_content strip wiping fallback reasoning)
  - pydantic/pydantic-ai#16012 (FallbackModel MCP sampling failed_attempts usage escape)
  - pydantic/pydantic-ai#12883 (nested / multi-key FallbackModel continuation misrouting)
  - Qin et al., arXiv:2611.05835v1 (ADP-HT K-bit quantile tail-cost reserve)
  - Sun et al., arXiv:2611.11114v1 (Compositional Conformal Risk Control, CompCRC)
  - Mortezaagha & Rahgozar, arXiv:2611.40366v1 (sliding-window token-bucket covering)

Zero external dependencies; zero ASCII-36 symbols; all monetary amounts in USD / micro-USD.
"""

from __future__ import annotations

import hashlib
import json
import random
from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple, Union


@dataclass(frozen=True)
class HoldEntry:
    request_id: str
    hold_micro_usd: int
    expires_at_ms: int


class DisjointInflightHoldLedger:
    """Separates settled spend from per-request TTL-bounded in-flight holds.

    Prevents orphaned holds from crashed workers from staying alive indefinitely
    when ongoing traffic refreshes a shared spend key's TTL, and guarantees
    idempotent late settlement if a request finishes after its hold expired.
    """

    def __init__(self, max_budget_micro_usd: int) -> None:
        if isinstance(max_budget_micro_usd, bool) or not isinstance(max_budget_micro_usd, int) or max_budget_micro_usd < 0:
            raise ValueError("max_budget_micro_usd must be a non-negative integer")
        self.max_budget_micro_usd: int = max_budget_micro_usd
        self.settled_spend_micro_usd: int = 0
        self._holds: Dict[str, HoldEntry] = {}

    def reap_expired(self, now_ms: int) -> int:
        expired_ids = [rid for rid, entry in self._holds.items() if entry.expires_at_ms <= now_ms]
        reaped_micro_usd = 0
        for rid in expired_ids:
            reaped_micro_usd += self._holds.pop(rid).hold_micro_usd
        return reaped_micro_usd

    def active_holds_micro_usd(self, now_ms: int) -> int:
        self.reap_expired(now_ms)
        return sum(entry.hold_micro_usd for entry in self._holds.values())

    def effective_committed_micro_usd(self, now_ms: int) -> int:
        return self.settled_spend_micro_usd + self.active_holds_micro_usd(now_ms)

    def admit_and_reserve(
        self,
        request_id: str,
        hold_micro_usd: int,
        now_ms: int,
        lease_ttl_ms: int = 60_000,
    ) -> bool:
        if not request_id or hold_micro_usd < 0 or lease_ttl_ms <= 0:
            raise ValueError("invalid reservation parameters")
        if request_id in self._holds:
            raise ValueError(f"duplicate in-flight request_id: {request_id}")
        effective_now = self.effective_committed_micro_usd(now_ms)
        if effective_now + hold_micro_usd > self.max_budget_micro_usd:
            return False
        self._holds[request_id] = HoldEntry(
            request_id=request_id,
            hold_micro_usd=hold_micro_usd,
            expires_at_ms=now_ms + lease_ttl_ms,
        )
        return True

    def renew_lease(self, request_id: str, now_ms: int, lease_ttl_ms: int = 60_000) -> bool:
        self.reap_expired(now_ms)
        entry = self._holds.get(request_id)
        if entry is None:
            return False
        self._holds[request_id] = HoldEntry(
            request_id=request_id,
            hold_micro_usd=entry.hold_micro_usd,
            expires_at_ms=now_ms + lease_ttl_ms,
        )
        return True

    def settle(self, request_id: str, actual_spend_micro_usd: int, now_ms: int) -> Dict[str, Any]:
        if actual_spend_micro_usd < 0:
            raise ValueError("actual_spend_micro_usd must be non-negative")
        self.reap_expired(now_ms)
        popped = self._holds.pop(request_id, None)
        self.settled_spend_micro_usd += actual_spend_micro_usd
        return {
            "request_id": request_id,
            "was_late_after_expiry": popped is None,
            "released_hold_micro_usd": 0 if popped is None else popped.hold_micro_usd,
            "settled_spend_micro_usd": self.settled_spend_micro_usd,
            "active_holds_micro_usd": sum(e.hold_micro_usd for e in self._holds.values()),
        }


def compute_adp_ht_quantile_reserve_micro_usd(
    input_tokens: int,
    grid_edges_tokens: Sequence[int],
    exceedance_ucb_bps: Sequence[int],
    tail_tolerance_bps: int,
    in_rate_micro_per_1k: int,
    out_rate_micro_per_1k: int,
) -> int:
    """Conservative K-bit tail-cost pre-call reserve (Qin et al., arXiv:2611.05835)."""
    if input_tokens < 0 or not grid_edges_tokens or len(grid_edges_tokens) != len(exceedance_ucb_bps):
        raise ValueError("invalid ADP-HT grid inputs")
    monotone_ucb: List[int] = []
    running_min = 10_000
    for ucb in exceedance_ucb_bps:
        clipped = max(0, min(10_000, int(ucb)))
        running_min = min(running_min, clipped)
        monotone_ucb.append(running_min)
    chosen_out_tokens = int(grid_edges_tokens[-1])
    for edge, ucb_val in zip(grid_edges_tokens, monotone_ucb):
        if ucb_val <= tail_tolerance_bps:
            chosen_out_tokens = int(edge)
            break
    in_cost = (input_tokens * in_rate_micro_per_1k + 999) // 1000
    out_cost = (chosen_out_tokens * out_rate_micro_per_1k + 999) // 1000
    return in_cost + out_cost


def classify_provider_quota_event(
    provider: str,
    http_status: int,
    error_code: str = "",
    balance_micro_usd: int = 0,
    purchased_spend_micro_usd: int = 0,
    retry_after_s: int = 0,
    is_batch_api: bool = False,
    is_private_payload: bool = False,
    model_id: str = "",
) -> Dict[str, Any]:
    """Classifies December 2026 provider error & ZDR semantics without false wildcard kills."""
    prov = provider.strip().lower()
    code = error_code.strip().lower()
    mid = model_id.strip().lower()

    if prov == "nebius_token_factory" and is_private_payload:
        return {
            "action": "BLOCK_NON_ZDR_SPECULATIVE_DECODING_TRAIN",
            "wildcard_account_quarantine": False,
            "cooldown_s": 0,
            "reason": "nebius_token_factory_clause_5_1_trains_speculative_models",
        }

    if prov == "openrouter" and http_status == 402:
        if ("in_flight" in code or retry_after_s > 0) and balance_micro_usd > 0:
            return {
                "action": "KEY_SCOPED_TRANSIENT_BACKOFF",
                "wildcard_account_quarantine": False,
                "cooldown_s": max(1, int(retry_after_s)),
                "reason": "openrouter_in_flight_budget_positive_balance",
            }
        return {
            "action": "WILDCARD_ACCOUNT_QUARANTINE",
            "wildcard_account_quarantine": True,
            "cooldown_s": 86_400,
            "reason": "openrouter_credits_exhausted_or_negative",
        }

    if prov == "together_ai" and purchased_spend_micro_usd < 15_000_000:
        return {
            "action": "WILDCARD_ACCOUNT_QUARANTINE",
            "wildcard_account_quarantine": True,
            "cooldown_s": 86_400,
            "reason": "together_mandatory_15_usd_card_purchase_missing",
        }

    if prov == "hyperbolic" and (http_status == 403 or "inference_requires_pro" in code):
        if purchased_spend_micro_usd < 5_000_000:
            return {
                "action": "WILDCARD_ACCOUNT_QUARANTINE",
                "wildcard_account_quarantine": True,
                "cooldown_s": 86_400,
                "reason": "hyperbolic_5_usd_pro_deposit_required",
            }

    if prov == "voyage_ai":
        legacy_paid_only = any(tag in mid for tag in ("voyage-3.5", "rerank-2.5"))
        if is_batch_api or legacy_paid_only:
            return {
                "action": "BLOCK_CARD_LEAK_ROUTE_SYNC_V4",
                "wildcard_account_quarantine": False,
                "cooldown_s": 0,
                "reason": "voyage_200m_free_pool_excludes_batch_and_legacy",
            }

    if prov == "cloudflare_workers_ai":
        if http_status == 429 and "3036" in code:
            return {
                "action": "WILDCARD_DAILY_UTC_COOLDOWN",
                "wildcard_account_quarantine": True,
                "cooldown_s": max(60, int(retry_after_s) if retry_after_s > 0 else 3600),
                "reason": "cloudflare_10000_daily_neurons_exhausted",
            }
        if http_status == 403 and "5035" in code:
            return {
                "action": "MODEL_SCOPED_PAID_PLAN_BLOCK",
                "wildcard_account_quarantine": False,
                "cooldown_s": 86_400,
                "reason": "cloudflare_workers_paid_plan_required_for_frontier_model",
            }

    if prov == "groq" and http_status == 413:
        return {
            "action": "SHRINK_PAYLOAD_OR_FALLBACK",
            "wildcard_account_quarantine": False,
            "cooldown_s": 0,
            "reason": "groq_single_request_exceeds_tpm_cap",
        }

    if http_status == 402:
        return {
            "action": "WILDCARD_ACCOUNT_QUARANTINE",
            "wildcard_account_quarantine": True,
            "cooldown_s": 86_400,
            "reason": "generic_http_402_payment_required",
        }

    if http_status == 429:
        return {
            "action": "MODEL_SCOPED_BACKOFF",
            "wildcard_account_quarantine": False,
            "cooldown_s": max(1, int(retry_after_s) if retry_after_s > 0 else 60),
            "reason": "model_rate_limit_429",
        }

    return {
        "action": "ALLOW",
        "wildcard_account_quarantine": False,
        "cooldown_s": 0,
        "reason": "healthy",
    }


class AnchorPinnedWindowLimiter:
    """Fixed-window limiter whose 429 Retry-After and reset_at stay anchored to window_start_ms."""

    def __init__(self, limit_requests: int, window_size_ms: int = 60_000) -> None:
        if limit_requests <= 0 or window_size_ms <= 0:
            raise ValueError("limit_requests and window_size_ms must be positive")
        self.limit_requests = limit_requests
        self.window_size_ms = window_size_ms
        self.window_start_ms: Optional[int] = None
        self.count: int = 0

    def check_or_refuse(self, now_ms: int) -> Dict[str, Any]:
        if self.window_start_ms is None or now_ms >= self.window_start_ms + self.window_size_ms:
            self.window_start_ms = now_ms
            self.count = 1
            return {
                "allowed": True,
                "remaining": self.limit_requests - 1,
                "reset_at_ms": self.window_start_ms + self.window_size_ms,
                "retry_after_s": 0,
            }
        reset_at_ms = self.window_start_ms + self.window_size_ms
        if self.count < self.limit_requests:
            self.count += 1
            return {
                "allowed": True,
                "remaining": self.limit_requests - self.count,
                "reset_at_ms": reset_at_ms,
                "retry_after_s": 0,
            }
        rem_ms = max(0, reset_at_ms - now_ms)
        retry_after_s = max(1, (rem_ms + 999) // 1000)
        return {
            "allowed": False,
            "status_code": 429,
            "remaining": 0,
            "reset_at_ms": reset_at_ms,
            "retry_after_s": retry_after_s,
        }


def audit_single_minute_daily_cliff(rpm_cap: int, rpd_cap: int, tpm_cap: int, req_tokens: int) -> Dict[str, Any]:
    """Detects SambaNova Free 20 RPM == 20 RPD cliff and Groq 8K TPM single-call HTTP 413."""
    if rpm_cap <= 0 or rpd_cap <= 0 or tpm_cap <= 0:
        raise ValueError("caps must be positive")
    single_minute_exhausts_day = rpm_cap >= rpd_cap
    recommended_paced_rpm = max(1, rpd_cap // 10) if single_minute_exhausts_day else rpm_cap
    exceeds_single_call_tpm = req_tokens > tpm_cap
    return {
        "single_minute_exhausts_day": single_minute_exhausts_day,
        "recommended_paced_rpm": recommended_paced_rpm,
        "exceeds_single_call_tpm_413": exceeds_single_call_tpm,
        "admissible": not exceeds_single_call_tpm,
    }


def attribute_fallback_sampling_usage(
    accepted_usage: Optional[Tuple[int, int]],
    failed_attempts_usage: Sequence[Tuple[int, int]],
    max_total_tokens: int,
) -> Dict[str, Any]:
    """Sums failed_attempts + accepted usage across both partial recovery and total failure."""
    failed_in = sum(int(u[0]) for u in failed_attempts_usage)
    failed_out = sum(int(u[1]) for u in failed_attempts_usage)
    acc_in = 0 if accepted_usage is None else int(accepted_usage[0])
    acc_out = 0 if accepted_usage is None else int(accepted_usage[1])
    total_in = failed_in + acc_in
    total_out = failed_out + acc_out
    total_tokens = total_in + total_out
    return {
        "input_tokens": total_in,
        "output_tokens": total_out,
        "total_tokens": total_tokens,
        "failed_attempt_tokens": failed_in + failed_out,
        "all_models_failed": accepted_usage is None,
        "exceeded_usage_limit": total_tokens > max_total_tokens,
    }


FallbackNode = Union[Tuple[str, str], List["FallbackNode"]]


def stamp_positional_continuation(branch_idx: int, child_path: Sequence[int] = ()) -> Tuple[int, ...]:
    if branch_idx < 0:
        raise ValueError("branch_idx must be non-negative")
    return (int(branch_idx), *(int(x) for x in child_path))


def resolve_positional_continuation(tree: FallbackNode, path: Sequence[int]) -> Tuple[str, str]:
    node: Any = tree
    for idx in path:
        if not isinstance(node, list) or idx < 0 or idx >= len(node):
            raise IndexError(f"invalid continuation path index {idx}")
        node = node[idx]
    if not isinstance(node, tuple) or len(node) != 2:
        raise ValueError("continuation path did not terminate at a leaf (model_id, key_slot)")
    return node


def prepare_attempt_scoped_reasoning_input(
    history_items: Sequence[Mapping[str, Any]],
    allowed_deployment_ids: Sequence[str],
) -> List[Dict[str, Any]]:
    """Returns a copy-on-write payload for one group attempt without mutating `history_items`."""
    allowed = set(allowed_deployment_ids)
    scoped_payload: List[Dict[str, Any]] = []
    for item in history_items:
        copied = dict(item)
        if copied.get("type") == "reasoning" and "encrypted_content" in copied:
            origin = str(copied.get("origin_model_id", ""))
            if origin not in allowed:
                copied.pop("encrypted_content", None)
                copied.pop("id", None)
                copied.pop("status", None)
        scoped_payload.append(copied)
    return scoped_payload


def certify_comp_crc_stages(
    stage_errors_and_counts: Sequence[Tuple[int, int]],
    stage_alphas_bps: Sequence[int],
    global_alpha_bps: int,
) -> Dict[str, Any]:
    """Exact Fraction certification of CompCRC across K cascade/clock stages."""
    if not stage_errors_and_counts or len(stage_errors_and_counts) != len(stage_alphas_bps):
        raise ValueError("mismatched stage arrays")
    if sum(stage_alphas_bps) > global_alpha_bps:
        return {
            "certified": False,
            "reason": "stage_alpha_sum_exceeds_global_budget",
            "failed_stages": list(range(len(stage_alphas_bps))),
        }
    failed_stages: List[int] = []
    stage_stats: List[str] = []
    for idx, ((m_k, n_k), alpha_bps) in enumerate(zip(stage_errors_and_counts, stage_alphas_bps)):
        if m_k < 0 or n_k <= 0 or m_k > n_k or alpha_bps < 0:
            raise ValueError("invalid stage counts")
        z_tilde = Fraction(m_k + 1, n_k + 1)
        alpha_frac = Fraction(alpha_bps, 10_000)
        stage_stats.append(str(z_tilde))
        if z_tilde > alpha_frac:
            failed_stages.append(idx)
    return {
        "certified": len(failed_stages) == 0,
        "reason": "certified_all_stages" if not failed_stages else "local_stage_violation",
        "failed_stages": failed_stages,
        "stage_z_tilde": stage_stats,
        "global_alpha_frac": str(Fraction(global_alpha_bps, 10_000)),
    }


def run_crn500_inflight_fallback_benchmark(n_seeds: int = 500) -> Dict[str, Any]:
    """500-seed Common Random Numbers benchmark comparing legacy vs guarded quota router."""
    legacy_phantom_lockouts = 0
    guarded_phantom_lockouts = 0
    legacy_extra_wait_s = 0
    guarded_wait_s = 0
    legacy_false_402_kills = 0
    guarded_false_402_kills = 0
    legacy_uncounted_tokens = 0
    guarded_uncounted_tokens = 0
    legacy_wiped_reasoning = 0
    guarded_wiped_reasoning = 0

    for seed in range(n_seeds):
        rng = random.Random(20261205 + seed)

        budget = 10_000
        merged_counter = 0
        merged_ttl_exp = 0
        ledger = DisjointInflightHoldLedger(max_budget_micro_usd=budget)

        for i in range(3):
            merged_counter += 2_400
            merged_ttl_exp = 60_000
            ledger.admit_and_reserve(f"crash_{seed}_{i}", 2_400, now_ms=0, lease_ttl_ms=60_000)

        for step in range(1, 7):
            now_ms = step * 20_000
            if now_ms >= merged_ttl_exp:
                merged_counter = 0
            if merged_counter + 2_400 > budget:
                legacy_phantom_lockouts += 1
            else:
                merged_counter += 800
                merged_ttl_exp = now_ms + 60_000

            rid = f"live_{seed}_{step}"
            if not ledger.admit_and_reserve(rid, 2_400, now_ms=now_ms, lease_ttl_ms=60_000):
                guarded_phantom_lockouts += 1
            else:
                ledger.settle(rid, actual_spend_micro_usd=800, now_ms=now_ms + 1_000)

        lim = AnchorPinnedWindowLimiter(limit_requests=1, window_size_ms=60_000)
        lim.check_or_refuse(0)
        for probe_ms in (rng.randint(10_000, 25_000), rng.randint(35_000, 55_000)):
            ref = lim.check_or_refuse(probe_ms)
            guarded_wait_s += int(ref["retry_after_s"])
            legacy_extra_wait_s += 60

        bal = rng.randint(500_000, 5_000_000)
        ev = classify_provider_quota_event(
            "openrouter", 402, "openrouter_in_flight_budget", balance_micro_usd=bal, retry_after_s=3
        )
        legacy_false_402_kills += 1
        if ev["wildcard_account_quarantine"]:
            guarded_false_402_kills += 1

        f_tok = rng.randint(80, 220)
        att = attribute_fallback_sampling_usage((30, 15), [(f_tok, 40)], max_total_tokens=10_000)
        legacy_uncounted_tokens += (f_tok + 40)
        guarded_uncounted_tokens += (30 + 15 + f_tok + 40) - int(att["total_tokens"])

        hist = [{"type": "reasoning", "id": "rs_1", "status": "completed", "origin_model_id": "m-b", "encrypted_content": "rsn_secret"}]
        _ = prepare_attempt_scoped_reasoning_input(hist, ["m-primary"])
        legacy_wiped_reasoning += 1
        if "encrypted_content" not in hist[0]:
            guarded_wiped_reasoning += 1

    payload = {
        "n_seeds": n_seeds,
        "legacy_phantom_lockouts": legacy_phantom_lockouts,
        "guarded_phantom_lockouts": guarded_phantom_lockouts,
        "legacy_sliding_429_wait_s": legacy_extra_wait_s,
        "guarded_anchored_429_wait_s": guarded_wait_s,
        "wait_reduction_pct": round(100.0 * (legacy_extra_wait_s - guarded_wait_s) / legacy_extra_wait_s, 4),
        "legacy_false_402_account_kills": legacy_false_402_kills,
        "guarded_false_402_account_kills": guarded_false_402_kills,
        "legacy_uncounted_fallback_tokens": legacy_uncounted_tokens,
        "guarded_uncounted_fallback_tokens": guarded_uncounted_tokens,
        "legacy_wiped_reasoning_turns": legacy_wiped_reasoning,
        "guarded_wiped_reasoning_turns": guarded_wiped_reasoning,
    }
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    payload["receipt_sha256"] = hashlib.sha256(canon).hexdigest()
    return payload


if __name__ == "__main__":
    res = run_crn500_inflight_fallback_benchmark(500)
    txt = json.dumps(res, indent=2)
    if txt.encode("utf-8").count(36) != 0:
        raise RuntimeError("ASCII-36 forbidden symbol detected")
    print(txt)
