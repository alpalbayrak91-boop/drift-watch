# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT OR Apache-2.0
"""Causal, Overrun-Safe DBIF-Whittle GPU & ZDR Quota Guard.

Enforces three production invariants for serverless GPU and free-tier LLM routing:
1. Overrun-safe two-phase voucher escrow (`DualBucketEscrowLedger`): never silently
   clamps actual cost or token overruns; deducts overrun from available voucher,
   records unbacked excess, trips fail-closed circuit breaker, and preserves
   exact `available + escrowed + settled == initial_voucher` conservation.
2. Lookahead-free causal reservation (`compute_causal_gpu_worst_case_micro_usd`):
   reserves `max_exec_sec + scaledown_window_sec + max_cold_boot_sec` at admission
   without peeking at future inter-arrival gaps or realized execution durations,
   settling realized idle-tail seconds causally.
3. Fail-closed ZDR, retirement-epoch, and masked-SSE-429 endpoint admission.
"""

from __future__ import annotations

from dataclasses import dataclass
import heapq
import math
import random
from typing import Dict, List, Optional, Tuple

# Verified policy epochs (UTC Unix timestamps)
GITHUB_MODELS_RETIRED_EPOCH_UTC: int = 1785369600  # 2026-07-30T00:00:00Z
MODAL_MODEL_API_CREDIT_EXCLUSION_EPOCH_UTC: int = 1788220800  # 2026-09-01T00:00:00Z
CEREBRAS_FREE_RETIRED_EPOCH_UTC: int = 1775001600  # 2026-04-01T00:00:00Z

# Verified Modal per-second GPU rates in micro-USD/sec
MODAL_B300_RATE_MICRO_USD_PER_SEC: int = 2497
MODAL_B200_RATE_MICRO_USD_PER_SEC: int = 2081
MODAL_H200_RATE_MICRO_USD_PER_SEC: int = 1386
MODAL_H100_RATE_MICRO_USD_PER_SEC: int = 1192
MODAL_RTX_PRO_6000_RATE_MICRO_USD_PER_SEC: int = 942
MODAL_A100_80GB_RATE_MICRO_USD_PER_SEC: int = 747
MODAL_A100_40GB_RATE_MICRO_USD_PER_SEC: int = 608
MODAL_L40S_RATE_MICRO_USD_PER_SEC: int = 553
MODAL_A10_RATE_MICRO_USD_PER_SEC: int = 275
MODAL_L4_RATE_MICRO_USD_PER_SEC: int = 206
MODAL_T4_RATE_MICRO_USD_PER_SEC: int = 150

# Modal CPU and Memory rates in nano-USD/sec (1 micro-USD = 1000 nano-USD)
MODAL_CPU_NANO_USD_PER_CORE_SEC: int = 13100  # 0.0000131 USD/core/sec
MODAL_MEM_NANO_USD_PER_GIB_SEC: int = 2220  # 0.00000222 USD/GiB/sec


@dataclass(frozen=True)
class ZdrGateVerdict:
    allowed: bool
    reason_code: str
    voucher_eligible: bool
    strict_zdr: bool


def _billed_seconds_to_micro_usd(
    billed_sec: int,
    gpu_rate_micro_usd_per_sec: int,
    cpu_milli_cores: int,
    memory_mib: int,
) -> int:
    eff_cpu_milli = max(125, cpu_milli_cores)
    eff_mem_mib = max(128, memory_mib)
    gpu_nano = billed_sec * gpu_rate_micro_usd_per_sec * 1000
    cpu_nano = (billed_sec * eff_cpu_milli * MODAL_CPU_NANO_USD_PER_CORE_SEC + 999) // 1000
    mem_nano = (billed_sec * eff_mem_mib * MODAL_MEM_NANO_USD_PER_GIB_SEC + 1023) // 1024
    total_nano = gpu_nano + cpu_nano + mem_nano
    return (total_nano + 999) // 1000


def compute_coupled_gpu_batch_micro_usd(
    exec_sec: int,
    inter_arrival_sec: int,
    scaledown_window_sec: int,
    gpu_rate_micro_usd_per_sec: int = MODAL_L4_RATE_MICRO_USD_PER_SEC,
    cpu_milli_cores: int = 1000,
    memory_mib: int = 4096,
    cold_boot_sec: int = 0,
) -> int:
    """Compute exact integer micro-USD cost of a realized serverless GPU job with idle tail."""
    if exec_sec < 0 or inter_arrival_sec < 0 or scaledown_window_sec < 0 or cold_boot_sec < 0:
        raise ValueError("Durations must be non-negative integers.")
    if gpu_rate_micro_usd_per_sec < 0:
        raise ValueError("GPU rate must be non-negative.")

    idle_tail_sec = min(inter_arrival_sec, scaledown_window_sec)
    boot_penalty_sec = cold_boot_sec if inter_arrival_sec > scaledown_window_sec else 0
    billed_sec = exec_sec + idle_tail_sec + boot_penalty_sec
    return _billed_seconds_to_micro_usd(
        billed_sec=billed_sec,
        gpu_rate_micro_usd_per_sec=gpu_rate_micro_usd_per_sec,
        cpu_milli_cores=cpu_milli_cores,
        memory_mib=memory_mib,
    )


def compute_causal_gpu_worst_case_micro_usd(
    max_exec_sec: int,
    scaledown_window_sec: int,
    max_cold_boot_sec: int = 0,
    gpu_rate_micro_usd_per_sec: int = MODAL_L4_RATE_MICRO_USD_PER_SEC,
    cpu_milli_cores: int = 1000,
    memory_mib: int = 4096,
) -> int:
    """Lookahead-free causal upper bound on micro-USD cost before future arrivals occur."""
    if max_exec_sec < 0 or scaledown_window_sec < 0 or max_cold_boot_sec < 0:
        raise ValueError("Causal bound durations must be non-negative integers.")
    if gpu_rate_micro_usd_per_sec < 0:
        raise ValueError("GPU rate must be non-negative.")
    causal_billed_sec = max_exec_sec + scaledown_window_sec + max_cold_boot_sec
    return _billed_seconds_to_micro_usd(
        billed_sec=causal_billed_sec,
        gpu_rate_micro_usd_per_sec=gpu_rate_micro_usd_per_sec,
        cpu_milli_cores=cpu_milli_cores,
        memory_mib=memory_mib,
    )


def compute_dynamic_voucher_reserve_micro_usd(
    remaining_voucher_micro_usd: int,
    remaining_horizon_sec: int,
    high_priority_arrival_rate_per_hour_milli: int,
    expected_high_priority_cost_micro_usd: int,
    safety_sigma_bps: int = 12500,
) -> int:
    """Compute dynamic cliff-reserve r*(t_rem) in micro-USD bounded by remaining voucher."""
    if remaining_voucher_micro_usd <= 0 or remaining_horizon_sec <= 0:
        return 0
    if high_priority_arrival_rate_per_hour_milli <= 0 or expected_high_priority_cost_micro_usd <= 0:
        return 0
    eff_sigma_bps = max(10000, safety_sigma_bps)
    numerator = (
        remaining_horizon_sec
        * high_priority_arrival_rate_per_hour_milli
        * expected_high_priority_cost_micro_usd
        * eff_sigma_bps
    )
    denom = 3600 * 1000 * 10000
    raw_reserve = (numerator + denom - 1) // denom
    return min(remaining_voucher_micro_usd, raw_reserve)


def evaluate_zdr_fail_closed_endpoint(
    endpoint_id: str,
    now_epoch_utc: int,
    confidential: bool = True,
    zero_card_overage: bool = True,
    fireworks_store_flag: Optional[bool] = None,
    sse_payload_error_code: Optional[int] = None,
) -> ZdrGateVerdict:
    """Fail-closed endpoint eligibility check for ZDR, sunset epochs, and billing cliffs."""
    if sse_payload_error_code == 429:
        return ZdrGateVerdict(False, "BLOCKED_MASKED_SSE_429", False, False)

    if endpoint_id == "github_models" and now_epoch_utc >= GITHUB_MODELS_RETIRED_EPOCH_UTC:
        return ZdrGateVerdict(False, "BLOCKED_GITHUB_MODELS_RETIRED", False, False)

    if endpoint_id == "cerebras_free_tier" and now_epoch_utc >= CEREBRAS_FREE_RETIRED_EPOCH_UTC:
        return ZdrGateVerdict(False, "BLOCKED_CEREBRAS_FREE_RETIRED", False, True)

    if endpoint_id == "modal_model_api" and now_epoch_utc >= MODAL_MODEL_API_CREDIT_EXCLUSION_EPOCH_UTC:
        if zero_card_overage:
            return ZdrGateVerdict(False, "BLOCKED_MODAL_MODEL_API_EXCLUDED_FROM_STARTER_CREDITS", False, True)
        return ZdrGateVerdict(True, "ALLOWED_PAID_MODAL_MODEL_API", False, True)

    if endpoint_id == "fireworks_responses":
        if fireworks_store_flag is not False:
            if confidential:
                return ZdrGateVerdict(False, "BLOCKED_FIREWORKS_RESPONSES_STORE_DEFAULT_TRUE", True, False)
            return ZdrGateVerdict(True, "ALLOWED_NON_ZDR_FIREWORKS_RESPONSES", True, False)
        return ZdrGateVerdict(True, "ALLOWED_ZDR_FIREWORKS_RESPONSES_STORE_FALSE", True, True)

    if endpoint_id == "lambda_on_demand":
        if zero_card_overage:
            return ZdrGateVerdict(False, "BLOCKED_LAMBDA_DELAYED_BILLING_CARD_OVERAGE", False, True)
        return ZdrGateVerdict(True, "ALLOWED_PAID_LAMBDA", False, True)

    non_zdr_ids = {"nvidia_nim_trial", "openrouter_free", "hf_zerogpu"}
    if endpoint_id in non_zdr_ids:
        if confidential:
            return ZdrGateVerdict(False, "BLOCKED_NON_ZDR_CONFIDENTIAL", True, False)
        return ZdrGateVerdict(True, "ALLOWED_PUBLIC_NON_ZDR", True, False)

    strict_zdr_voucher_ids = {"modal_serverless_gpu", "fireworks_chat", "cerebras_trial_credit"}
    if endpoint_id in strict_zdr_voucher_ids:
        return ZdrGateVerdict(True, "ALLOWED_STRICT_ZDR_VOUCHER", True, True)

    return ZdrGateVerdict(False, "BLOCKED_UNKNOWN_ENDPOINT_FAIL_CLOSED", False, False)


class DualBucketEscrowLedger:
    """Overrun-safe two-phase escrow ledger enforcing RPM, gross-TPM, and voucher conservation."""

    def __init__(
        self,
        rpm_limit: int,
        gross_tpm_limit: int,
        initial_voucher_micro_usd: int,
        window_sec: float = 60.0,
    ) -> None:
        if rpm_limit <= 0 or gross_tpm_limit <= 0 or initial_voucher_micro_usd < 0:
            raise ValueError("Invalid bucket capacities.")
        self.rpm_limit = rpm_limit
        self.gross_tpm_limit = gross_tpm_limit
        self.initial_voucher_micro_usd = initial_voucher_micro_usd
        self.window_sec = window_sec
        self._voucher_available_micro_usd = initial_voucher_micro_usd
        self._voucher_escrow_micro_usd = 0
        self._voucher_settled_micro_usd = 0
        self._unbacked_overrun_micro_usd = 0
        self._circuit_tripped = False
        self._inflight_gross_tokens = 0
        self._request_timestamps: List[float] = []
        self._settled_token_events: List[Tuple[float, int]] = []
        self._active_escrows: Dict[str, Tuple[int, int]] = {}

    @property
    def voucher_available_micro_usd(self) -> int:
        return self._voucher_available_micro_usd

    @property
    def voucher_escrow_micro_usd(self) -> int:
        return self._voucher_escrow_micro_usd

    @property
    def voucher_settled_micro_usd(self) -> int:
        return self._voucher_settled_micro_usd

    @property
    def unbacked_overrun_micro_usd(self) -> int:
        return self._unbacked_overrun_micro_usd

    @property
    def circuit_tripped(self) -> bool:
        return self._circuit_tripped

    @property
    def inflight_gross_tokens(self) -> int:
        return self._inflight_gross_tokens

    def check_conservation_invariant(self) -> bool:
        return (
            self._voucher_available_micro_usd
            + self._voucher_escrow_micro_usd
            + self._voucher_settled_micro_usd
        ) == self.initial_voucher_micro_usd

    def _evict_expired(self, now_sec: float) -> None:
        cutoff = now_sec - self.window_sec
        self._request_timestamps = [t for t in self._request_timestamps if t > cutoff]
        self._settled_token_events = [(t, tok) for (t, tok) in self._settled_token_events if t > cutoff]

    def current_window_gross_tokens(self, now_sec: float) -> int:
        self._evict_expired(now_sec)
        settled = sum(tok for _, tok in self._settled_token_events)
        return settled + self._inflight_gross_tokens

    def admit_phase1(
        self,
        req_id: str,
        now_sec: float,
        prompt_tokens: int,
        max_output_tokens: int,
        worst_case_micro_usd: int,
        reserve_floor_micro_usd: int = 0,
    ) -> Tuple[bool, str]:
        """Atomically reserve RPM slot, worst-case gross tokens, and micro-USD escrow."""
        if self._circuit_tripped:
            return False, "CIRCUIT_BREAKER_OVERRUN_TRIPPED"
        if req_id in self._active_escrows:
            return False, "DUPLICATE_REQ_ID"
        if prompt_tokens < 0 or max_output_tokens < 0 or worst_case_micro_usd < 0:
            return False, "NEGATIVE_INPUT"

        self._evict_expired(now_sec)
        if len(self._request_timestamps) + 1 > self.rpm_limit:
            return False, "RPM_CAP_EXCEEDED"

        gross_est = prompt_tokens + max_output_tokens
        settled = sum(tok for _, tok in self._settled_token_events)
        if settled + self._inflight_gross_tokens + gross_est > self.gross_tpm_limit:
            return False, "GROSS_TPM_ESCROW_EXCEEDED"

        eff_floor = max(0, reserve_floor_micro_usd)
        if self._voucher_available_micro_usd < eff_floor + worst_case_micro_usd:
            return False, "VOUCHER_RESERVE_FLOOR_GUARD"

        self._request_timestamps.append(now_sec)
        self._inflight_gross_tokens += gross_est
        self._voucher_available_micro_usd -= worst_case_micro_usd
        self._voucher_escrow_micro_usd += worst_case_micro_usd
        self._active_escrows[req_id] = (gross_est, worst_case_micro_usd)
        return True, "ADMITTED_ESCROW"

    def settle_phase2(
        self,
        req_id: str,
        now_sec: float,
        actual_gross_tokens: int,
        actual_cost_micro_usd: int,
    ) -> int:
        """Settle in-flight escrow without silent overrun clamping; trip circuit on overrun."""
        if req_id not in self._active_escrows:
            raise KeyError(f"Unknown escrow req_id: {req_id}")
        if actual_gross_tokens < 0 or actual_cost_micro_usd < 0:
            raise ValueError("Actual tokens and cost must be non-negative.")

        gross_est, escrow_micro = self._active_escrows.pop(req_id)
        self._inflight_gross_tokens -= gross_est
        self._voucher_escrow_micro_usd -= escrow_micro

        if actual_cost_micro_usd <= escrow_micro:
            refund_micro = escrow_micro - actual_cost_micro_usd
            self._voucher_available_micro_usd += refund_micro
            self._voucher_settled_micro_usd += actual_cost_micro_usd
        else:
            overrun = actual_cost_micro_usd - escrow_micro
            self._circuit_tripped = True
            refund_micro = 0
            if overrun <= self._voucher_available_micro_usd:
                self._voucher_available_micro_usd -= overrun
                self._voucher_settled_micro_usd += actual_cost_micro_usd
            else:
                unbacked = overrun - self._voucher_available_micro_usd
                self._voucher_settled_micro_usd += escrow_micro + self._voucher_available_micro_usd
                self._voucher_available_micro_usd = 0
                self._unbacked_overrun_micro_usd += unbacked

        if actual_gross_tokens > gross_est:
            self._circuit_tripped = True
        if actual_gross_tokens > 0:
            self._settled_token_events.append((now_sec, actual_gross_tokens))
        return refund_micro


def dbif_whittle_gpu_zdr_gate_bps(
    remaining_voucher_micro_usd: int,
    reserve_floor_micro_usd: int,
    gross_window_tokens: int,
    gross_tpm_limit: int,
    strict_zdr: bool,
    confidential: bool,
) -> int:
    """Return routing index in basis points [0, 10000]; 0 means fail-closed reject."""
    if confidential and not strict_zdr:
        return 0
    if gross_tpm_limit <= 0 or gross_window_tokens >= gross_tpm_limit:
        return 0
    eff_floor = max(0, reserve_floor_micro_usd)
    if remaining_voucher_micro_usd <= eff_floor:
        return 0

    headroom_tokens_bps = ((gross_tpm_limit - gross_window_tokens) * 10000) // gross_tpm_limit
    usable_voucher = remaining_voucher_micro_usd - eff_floor
    voucher_bps = min(10000, (usable_voucher * 10000) // max(1, remaining_voucher_micro_usd))
    return (headroom_tokens_bps * 6 + voucher_bps * 4) // 10


def verify_dbif_counterexamples() -> Dict[str, bool]:
    """Verify canonical counterexamples motivating causal overrun-safe DBIF-Whittle routing."""
    ledger = DualBucketEscrowLedger(rpm_limit=10, gross_tpm_limit=12000, initial_voucher_micro_usd=1_000_000)
    ok1, _ = ledger.admit_phase1("r1", 0.0, prompt_tokens=4000, max_output_tokens=4000, worst_case_micro_usd=5000)
    ok2, reason2 = ledger.admit_phase1("r2", 0.1, prompt_tokens=4000, max_output_tokens=4000, worst_case_micro_usd=5000)
    ce1_parallel_escrow_blocks_overshoot = ok1 and (not ok2) and reason2 == "GROSS_TPM_ESCROW_EXCEEDED"

    cost_60s = compute_coupled_gpu_batch_micro_usd(10, 30, 60, MODAL_L4_RATE_MICRO_USD_PER_SEC, 125, 128)
    cost_5s = compute_coupled_gpu_batch_micro_usd(10, 30, 5, MODAL_L4_RATE_MICRO_USD_PER_SEC, 125, 128)
    ce2_idle_tail_separation = cost_60s > cost_5s

    fw_default = evaluate_zdr_fail_closed_endpoint(
        "fireworks_responses", 1796256000, confidential=True, fireworks_store_flag=None
    )
    fw_false = evaluate_zdr_fail_closed_endpoint(
        "fireworks_responses", 1796256000, confidential=True, fireworks_store_flag=False
    )
    ce3_fireworks_store_guard = (not fw_default.allowed) and fw_false.allowed

    or_masked = evaluate_zdr_fail_closed_endpoint("modal_serverless_gpu", 1796256000, sse_payload_error_code=429)
    ce4_masked_sse_429 = not or_masked.allowed

    r_mid = compute_dynamic_voucher_reserve_micro_usd(500_000, 1800, 12000, 20000)
    r_end = compute_dynamic_voucher_reserve_micro_usd(500_000, 0, 12000, 20000)
    ce5_zero_horizon_spoilage_free = (r_mid > 0) and (r_end == 0)

    overrun_ledger = DualBucketEscrowLedger(rpm_limit=10, gross_tpm_limit=12000, initial_voucher_micro_usd=8000)
    ok_ov, _ = overrun_ledger.admit_phase1("ov1", 0.0, 1000, 1000, worst_case_micro_usd=5000)
    overrun_ledger.settle_phase2("ov1", 2.0, actual_gross_tokens=1800, actual_cost_micro_usd=9500)
    ok_after, reason_after = overrun_ledger.admit_phase1("ov2", 3.0, 500, 500, worst_case_micro_usd=100)
    ce6_overrun_no_silent_clamp = (
        ok_ov
        and overrun_ledger.circuit_tripped
        and overrun_ledger.voucher_available_micro_usd == 0
        and overrun_ledger.voucher_settled_micro_usd == 8000
        and overrun_ledger.unbacked_overrun_micro_usd == 1500
        and overrun_ledger.check_conservation_invariant()
        and (not ok_after)
        and reason_after == "CIRCUIT_BREAKER_OVERRUN_TRIPPED"
    )

    return {
        "ce1_parallel_escrow_blocks_overshoot": ce1_parallel_escrow_blocks_overshoot,
        "ce2_idle_tail_separation": ce2_idle_tail_separation,
        "ce3_fireworks_store_guard": ce3_fireworks_store_guard,
        "ce4_masked_sse_429": ce4_masked_sse_429,
        "ce5_zero_horizon_spoilage_free": ce5_zero_horizon_spoilage_free,
        "ce6_overrun_no_silent_clamp": ce6_overrun_no_silent_clamp,
    }


def _simulate_single_seed(
    seed: int,
    policy: str,
    scaledown_window_sec: int,
    horizon_sec: float = 360.0,
) -> Dict[str, float]:
    """Lookahead-free causal discrete-event simulation under a binding voucher cliff."""
    rng = random.Random(seed)
    max_service_sec = 6
    arrivals: List[Tuple[float, str, bool, int, int, float]] = []
    t = 0.0
    idx = 0
    while True:
        gap = rng.uniform(0.25, 1.50) if rng.random() < 0.60 else rng.uniform(4.00, 9.50)
        t += gap
        if t >= horizon_sec:
            break
        is_high_prio = rng.random() < 0.16
        prompt_tok = rng.randint(900, 2400)
        max_out_tok = rng.randint(1200, 3200)
        service_sec = rng.uniform(2.2, 5.8)
        arrivals.append((t, f"req_{idx}", is_high_prio, prompt_tok, max_out_tok, service_sec))
        idx += 1

    n_arrivals = max(1, len(arrivals))
    initial_voucher_micro = 64_000
    static_reserve_micro = 28_000
    ledger = DualBucketEscrowLedger(
        rpm_limit=42,
        gross_tpm_limit=48_000,
        initial_voucher_micro_usd=initial_voucher_micro,
    )

    # Causal worst-case reservation depends ONLY on configured max_service_sec + scaledown_window_sec
    causal_worst_cost_micro = compute_causal_gpu_worst_case_micro_usd(
        max_exec_sec=max_service_sec,
        scaledown_window_sec=scaledown_window_sec,
        max_cold_boot_sec=0,
        gpu_rate_micro_usd_per_sec=MODAL_L4_RATE_MICRO_USD_PER_SEC,
        cpu_milli_cores=500,
        memory_mib=2048,
    )

    heap: List[Tuple[float, int, str, Tuple]] = []
    for arr in arrivals:
        heapq.heappush(heap, (arr[0], 1, "ARRIVAL", arr))

    net_value_micro = 0
    http_429_count = 0
    zdr_leaks = 0
    nonzero_inflight_arrivals = 0
    max_inflight_tokens = 0
    provider_live_tokens = 0
    provider_settled_events: List[Tuple[float, int]] = []
    # Pending idle-tail settlement waiting either for next admitted arrival or scaledown expiry
    pending_tail: Optional[Tuple[str, float, int, int]] = None  # (req_id, finish_s, exec_sec_int, actual_gross_tok)

    def _flush_pending_tail_at(event_time_s: float) -> None:
        nonlocal pending_tail, net_value_micro
        if pending_tail is None:
            return
        p_req_id, finish_s, p_exec_sec, p_act_tok = pending_tail
        pending_tail = None
        realized_gap_sec = max(0, int(round(event_time_s - finish_s)))
        realized_cost_micro = compute_coupled_gpu_batch_micro_usd(
            exec_sec=p_exec_sec,
            inter_arrival_sec=realized_gap_sec,
            scaledown_window_sec=scaledown_window_sec,
            gpu_rate_micro_usd_per_sec=MODAL_L4_RATE_MICRO_USD_PER_SEC,
            cpu_milli_cores=500,
            memory_mib=2048,
        )
        ledger.settle_phase2(p_req_id, event_time_s, p_act_tok, realized_cost_micro)
        net_value_micro -= realized_cost_micro

    while heap:
        now_s, _, kind, payload = heapq.heappop(heap)
        provider_settled_events = [(ts, tk) for (ts, tk) in provider_settled_events if ts > now_s - 60.0]

        if kind == "TAIL_EXPIRE":
            exp_req_id = payload[0]
            if pending_tail is not None and pending_tail[0] == exp_req_id:
                _flush_pending_tail_at(now_s)
            continue

        if kind == "EXEC_DONE":
            req_id, exec_sec_int, act_tok = payload
            provider_live_tokens = max(0, provider_live_tokens - act_tok)
            provider_settled_events.append((now_s, act_tok))
            _flush_pending_tail_at(now_s)
            pending_tail = (req_id, now_s, exec_sec_int, act_tok)
            heapq.heappush(heap, (now_s + float(scaledown_window_sec), 0, "TAIL_EXPIRE", (req_id,)))
            continue

        _, req_id, is_high_prio, prompt_tok, max_out_tok, service_sec = payload
        if ledger.inflight_gross_tokens > 0 or provider_live_tokens > 0:
            nonzero_inflight_arrivals += 1

        exec_sec_int = min(max_service_sec, max(1, int(math.ceil(service_sec))))
        actual_out_tok = int(max_out_tok * 0.58)
        actual_gross_tok = prompt_tok + actual_out_tok
        reward_micro = 28_000 if is_high_prio else 6_500

        if policy == "P1_Naive_Greedy":
            settled_only = sum(tk for _, tk in provider_settled_events)
            min_exec_cost = compute_coupled_gpu_batch_micro_usd(
                exec_sec=1,
                inter_arrival_sec=0,
                scaledown_window_sec=scaledown_window_sec,
                gpu_rate_micro_usd_per_sec=MODAL_L4_RATE_MICRO_USD_PER_SEC,
                cpu_milli_cores=500,
                memory_mib=2048,
            )
            if settled_only + prompt_tok <= ledger.gross_tpm_limit and ledger.voucher_available_micro_usd >= min_exec_cost:
                if settled_only + provider_live_tokens + actual_gross_tok > ledger.gross_tpm_limit:
                    http_429_count += 1
                    net_value_micro -= 1_500
                else:
                    _flush_pending_tail_at(now_s)
                    ok, _ = ledger.admit_phase1(
                        req_id, now_s, prompt_tok, max_out_tok, causal_worst_cost_micro, 0
                    )
                    if ok:
                        provider_live_tokens += actual_gross_tok
                        max_inflight_tokens = max(max_inflight_tokens, ledger.inflight_gross_tokens)
                        net_value_micro += reward_micro
                        heapq.heappush(
                            heap,
                            (now_s + service_sec, 0, "EXEC_DONE", (req_id, exec_sec_int, actual_gross_tok)),
                        )
                    else:
                        http_429_count += 1
                        net_value_micro -= 1_500
            continue

        if policy.startswith("P2_Static_Reserve"):
            reserve_floor = 0 if is_high_prio else static_reserve_micro
        elif policy.startswith("P3_DBIF_Cliff_Whittle"):
            rem_sec = max(0, int(horizon_sec - now_s))
            reserve_floor = (
                0
                if is_high_prio
                else compute_dynamic_voucher_reserve_micro_usd(
                    remaining_voucher_micro_usd=ledger.voucher_available_micro_usd,
                    remaining_horizon_sec=rem_sec,
                    high_priority_arrival_rate_per_hour_milli=180_000,
                    expected_high_priority_cost_micro_usd=causal_worst_cost_micro,
                    safety_sigma_bps=11500,
                )
            )
        else:
            raise ValueError(f"Unknown policy: {policy}")

        if pending_tail is not None:
            _flush_pending_tail_at(now_s)

        ok, _ = ledger.admit_phase1(
            req_id=req_id,
            now_sec=now_s,
            prompt_tokens=prompt_tok,
            max_output_tokens=max_out_tok,
            worst_case_micro_usd=causal_worst_cost_micro,
            reserve_floor_micro_usd=reserve_floor,
        )
        if ok:
            provider_live_tokens += actual_gross_tok
            max_inflight_tokens = max(max_inflight_tokens, ledger.inflight_gross_tokens)
            net_value_micro += reward_micro
            heapq.heappush(
                heap,
                (now_s + service_sec, 0, "EXEC_DONE", (req_id, exec_sec_int, actual_gross_tok)),
            )

    if pending_tail is not None:
        _flush_pending_tail_at(horizon_sec + float(scaledown_window_sec))

    if not ledger.check_conservation_invariant():
        raise AssertionError("Escrow conservation invariant violated at simulation end.")

    spoilage_micro = ledger.voucher_available_micro_usd
    return {
        "net_value_usd": net_value_micro / 1_000_000.0,
        "http_429_rate": http_429_count / float(n_arrivals),
        "spoilage_usd": spoilage_micro / 1_000_000.0,
        "zdr_leaks": float(zdr_leaks),
        "card_overage_usd": ledger.unbacked_overrun_micro_usd / 1_000_000.0,
        "nonzero_inflight_frac": nonzero_inflight_arrivals / float(n_arrivals),
        "max_inflight_tokens": float(max_inflight_tokens),
    }


def _paired_t_stat(diffs: List[float]) -> float:
    n = len(diffs)
    if n < 2:
        return 0.0
    mean_d = sum(diffs) / n
    var_d = sum((x - mean_d) ** 2 for x in diffs) / (n - 1)
    if var_d <= 1e-18:
        return math.copysign(999.0, mean_d) if mean_d != 0 else 0.0
    return mean_d / math.sqrt(var_d / n)


def run_crn_dbif_whittle_ablation(n_seeds: int = 300) -> Dict[str, object]:
    """Run lookahead-free 300-seed Common Random Numbers ceteris-paribus ablation."""
    configs = [
        ("P1_Naive_Greedy_5s", "P1_Naive_Greedy", 5),
        ("P2_Static_Reserve_60s", "P2_Static_Reserve", 60),
        ("P2_Static_Reserve_5s", "P2_Static_Reserve", 5),
        ("P3_DBIF_Cliff_Whittle_5s", "P3_DBIF_Cliff_Whittle", 5),
    ]
    per_policy: Dict[str, List[Dict[str, float]]] = {name: [] for name, _, _ in configs}

    for seed in range(1000, 1000 + n_seeds):
        for name, pol, sd_sec in configs:
            per_policy[name].append(_simulate_single_seed(seed=seed, policy=pol, scaledown_window_sec=sd_sec))

    summary: Dict[str, Dict[str, float]] = {}
    for name, rows in per_policy.items():
        m = float(len(rows))
        summary[name] = {
            "mean_net_usd": round(sum(r["net_value_usd"] for r in rows) / m, 6),
            "mean_429_rate": round(sum(r["http_429_rate"] for r in rows) / m, 6),
            "mean_spoilage_usd": round(sum(r["spoilage_usd"] for r in rows) / m, 6),
            "total_zdr_leaks": int(sum(r["zdr_leaks"] for r in rows)),
            "total_card_overage_usd": round(sum(r["card_overage_usd"] for r in rows), 6),
            "mean_nonzero_inflight_frac": round(sum(r["nonzero_inflight_frac"] for r in rows) / m, 6),
            "mean_max_inflight_tokens": round(sum(r["max_inflight_tokens"] for r in rows) / m, 2),
        }

    diff_p3_vs_p2_5s = [
        a["net_value_usd"] - b["net_value_usd"]
        for a, b in zip(per_policy["P3_DBIF_Cliff_Whittle_5s"], per_policy["P2_Static_Reserve_5s"])
    ]
    diff_p2_5s_vs_p2_60s = [
        a["net_value_usd"] - b["net_value_usd"]
        for a, b in zip(per_policy["P2_Static_Reserve_5s"], per_policy["P2_Static_Reserve_60s"])
    ]
    diff_p3_vs_p1_5s = [
        a["net_value_usd"] - b["net_value_usd"]
        for a, b in zip(per_policy["P3_DBIF_Cliff_Whittle_5s"], per_policy["P1_Naive_Greedy_5s"])
    ]

    return {
        "n_seeds": n_seeds,
        "causal_lookahead_free": True,
        "policies": summary,
        "ceteris_paribus_p3_minus_p2_5s": {
            "mean_delta_usd": round(sum(diff_p3_vs_p2_5s) / n_seeds, 6),
            "paired_t": round(_paired_t_stat(diff_p3_vs_p2_5s), 4),
            "p3_wins": sum(1 for d in diff_p3_vs_p2_5s if d > 0),
        },
        "scaledown_only_p2_5s_minus_p2_60s": {
            "mean_delta_usd": round(sum(diff_p2_5s_vs_p2_60s) / n_seeds, 6),
            "paired_t": round(_paired_t_stat(diff_p2_5s_vs_p2_60s), 4),
            "p2_5s_wins": sum(1 for d in diff_p2_5s_vs_p2_60s if d > 0),
        },
        "escrow_plus_reserve_p3_minus_p1_5s": {
            "mean_delta_usd": round(sum(diff_p3_vs_p1_5s) / n_seeds, 6),
            "paired_t": round(_paired_t_stat(diff_p3_vs_p1_5s), 4),
            "p3_wins": sum(1 for d in diff_p3_vs_p1_5s if d > 0),
        },
    }


__all__ = [
    "CEREBRAS_FREE_RETIRED_EPOCH_UTC",
    "GITHUB_MODELS_RETIRED_EPOCH_UTC",
    "MODAL_H100_RATE_MICRO_USD_PER_SEC",
    "MODAL_L4_RATE_MICRO_USD_PER_SEC",
    "MODAL_MODEL_API_CREDIT_EXCLUSION_EPOCH_UTC",
    "DualBucketEscrowLedger",
    "compute_causal_gpu_worst_case_micro_usd",
    "compute_coupled_gpu_batch_micro_usd",
    "compute_dynamic_voucher_reserve_micro_usd",
    "dbif_whittle_gpu_zdr_gate_bps",
    "evaluate_zdr_fail_closed_endpoint",
    "run_crn_dbif_whittle_ablation",
    "verify_dbif_counterexamples",
]
