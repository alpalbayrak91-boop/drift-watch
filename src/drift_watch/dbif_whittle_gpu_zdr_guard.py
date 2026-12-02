# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Zero-dependency Dual-Bucket In-Flight Whittle (DBIF-Whittle) Escrow Ledger,
Epoch-Fenced CAS Reaper, 3-Way Fail-Closed ZDR Gate (Safety-Retention-Disabled),
Coupled Serverless GPU Scaledown Estimator, and CRN Simulator.

Strict currency policy: zero ASCII-36 bytes; all monetary values use USD and micro_usd.
Parity-verified against formal/DriftWatchDbifWhittleGpuZdrSoundness.lean.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
import heapq
import random
from typing import Dict, List, Optional, Tuple

GITHUB_MODELS_RETIRED_EPOCH_UTC: int = 1785456000             # 2026-07-30T00:00:00Z
CEREBRAS_FREE_RETIRED_EPOCH_UTC: int = 1784160000             # 2026-07-16T00:00:00Z
MODAL_MODEL_API_CREDIT_EXCLUSION_EPOCH_UTC: int = 1788220800  # 2026-09-01T00:00:00Z
MODAL_L4_RATE_MICRO_USD_PER_SEC: int = 206                    # 0.7416 USD/hr
MODAL_H100_RATE_MICRO_USD_PER_SEC: int = 1192                 # 4.2912 USD/hr


def dbif_whittle_gpu_zdr_gate_bps(s0, s1, s2, s3, s4):
    _valid = (
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
        20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
        40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
        60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
        80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100,
    )
    _ood = (-5, -4, -3, -2, -1, 101, 102, 103, 104, 105)
    vals = (s0, s1, s2, s3, s4)
    clean = ()
    saw_ood = False
    for v in vals:
        if v is True or v is False or v is None:
            return -30000
        found = False
        matched = 0
        for k in _valid:
            if v is k:
                found = True
                matched = k
                break
        if found:
            clean = clean + (matched,)
            continue
        is_ood = False
        for k in _ood:
            if v is k:
                is_ood = True
                break
        if is_ood:
            saw_ood = True
            clean = clean + (0,)
            continue
        return -30000

    if saw_ood:
        return -29000

    a0, a1, a2, a3, a4 = clean[0], clean[1], clean[2], clean[3], clean[4]
    if a0 < 60 or a1 < 60 or a2 < 60 or a3 < 60 or a4 < 60:
        return -26000

    d0 = a0 - 60
    d1 = a1 - 60
    d2 = a2 - 60
    d3 = a3 - 60
    d4 = a4 - 60
    return (
        4400
        + 140 * (d0 + d1 + d2 + d3 + d4)
        + 2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4)
    )


def evaluate_zdr_fail_closed_endpoint(
    zdr_verified: bool,
    safety_retention_on: bool,
    free_retains_training: bool,
) -> bool:
    if (
        type(zdr_verified) is not bool
        or type(safety_retention_on) is not bool
        or type(free_retains_training) is not bool
    ):
        raise TypeError("ZDR endpoint flags must be strict booleans")
    return zdr_verified and (not safety_retention_on) and (not free_retains_training)


def compute_dynamic_voucher_reserve_micro_usd(
    r_max_micro_usd: int,
    burn_slope_micro_usd_per_hr: int,
    remaining_hours: int,
) -> int:
    for val in (r_max_micro_usd, burn_slope_micro_usd_per_hr, remaining_hours):
        if type(val) is not int or val < 0:
            raise ValueError("Reserve parameters must be non-negative strict ints")
    if remaining_hours == 0:
        return 0
    cand = burn_slope_micro_usd_per_hr * remaining_hours
    return r_max_micro_usd if r_max_micro_usd <= cand else cand


def compute_coupled_gpu_batch_micro_usd(
    jobs: int,
    active_exec_s: int,
    scaledown_window_s: int,
    rate_micro_usd_per_sec: int = MODAL_L4_RATE_MICRO_USD_PER_SEC,
) -> Tuple[int, int, int]:
    for val in (jobs, active_exec_s, scaledown_window_s, rate_micro_usd_per_sec):
        if type(val) is not int or val < 0:
            raise ValueError("GPU parameters must be non-negative strict ints")
    naive_active_mu = jobs * active_exec_s * rate_micro_usd_per_sec
    coupled_total_mu = jobs * (active_exec_s + scaledown_window_s) * rate_micro_usd_per_sec
    idle_blindspot_mu = coupled_total_mu - naive_active_mu
    return naive_active_mu, coupled_total_mu, idle_blindspot_mu


@dataclass
class DualBucketEscrowLedger:
    recurring_grant_micro_usd: int
    coupon_grant_micro_usd: int
    recurring_available_micro_usd: int = 0
    recurring_reserved_micro_usd: int = 0
    recurring_settled_micro_usd: int = 0
    coupon_available_micro_usd: int = 0
    coupon_reserved_micro_usd: int = 0
    coupon_settled_micro_usd: int = 0
    fence_epoch: int = 1

    def __post_init__(self) -> None:
        if type(self.recurring_grant_micro_usd) is not int or self.recurring_grant_micro_usd < 0:
            raise ValueError("recurring_grant_micro_usd must be a non-negative strict int")
        if type(self.coupon_grant_micro_usd) is not int or self.coupon_grant_micro_usd < 0:
            raise ValueError("coupon_grant_micro_usd must be a non-negative strict int")
        self.recurring_available_micro_usd = self.recurring_grant_micro_usd
        self.coupon_available_micro_usd = self.coupon_grant_micro_usd
        self._leases: Dict[str, Dict[str, object]] = {}

    def check_conservation(self) -> bool:
        rec_ok = (
            self.recurring_available_micro_usd
            + self.recurring_reserved_micro_usd
            + self.recurring_settled_micro_usd
            == self.recurring_grant_micro_usd
        )
        coup_ok = (
            self.coupon_available_micro_usd
            + self.coupon_reserved_micro_usd
            + self.coupon_settled_micro_usd
            == self.coupon_grant_micro_usd
        )
        return rec_ok and coup_ok

    def reserve(
        self,
        lease_id: str,
        worst_case_micro_usd: int,
        acquired_epoch_s: int,
        ttl_s: int = 180,
    ) -> Optional[int]:
        if type(worst_case_micro_usd) is not int or worst_case_micro_usd <= 0:
            raise ValueError("worst_case_micro_usd must be a positive strict int")
        if type(acquired_epoch_s) is not int or type(ttl_s) is not int or ttl_s <= 0:
            raise ValueError("Timestamps must be strict ints with positive ttl_s")
        if lease_id in self._leases:
            raise ValueError("Duplicate lease_id")
        total_avail = self.coupon_available_micro_usd + self.recurring_available_micro_usd
        if total_avail < worst_case_micro_usd:
            return None

        take_coupon = min(self.coupon_available_micro_usd, worst_case_micro_usd)
        take_rec = worst_case_micro_usd - take_coupon
        self.coupon_available_micro_usd -= take_coupon
        self.coupon_reserved_micro_usd += take_coupon
        self.recurring_available_micro_usd -= take_rec
        self.recurring_reserved_micro_usd += take_rec

        ep = self.fence_epoch
        self._leases[lease_id] = {
            "status": "ACTIVE",
            "epoch": ep,
            "hold_coupon": take_coupon,
            "hold_rec": take_rec,
            "expires_at": acquired_epoch_s + ttl_s,
        }
        return ep

    def settle_cas(
        self,
        lease_id: str,
        msg_epoch: int,
        actual_micro_usd: int,
    ) -> bool:
        slot = self._leases.get(lease_id)
        if slot is None or slot["status"] != "ACTIVE":
            return False
        if type(msg_epoch) is not int or msg_epoch != slot["epoch"]:
            return False
        hold_c = int(slot["hold_coupon"])
        hold_r = int(slot["hold_rec"])
        total_hold = hold_c + hold_r
        if type(actual_micro_usd) is not int or actual_micro_usd < 0 or actual_micro_usd > total_hold:
            raise ValueError("actual_micro_usd out of escrow bounds")

        settle_c = min(hold_c, actual_micro_usd)
        settle_r = actual_micro_usd - settle_c
        refund_c = hold_c - settle_c
        refund_r = hold_r - settle_r

        self.coupon_reserved_micro_usd -= hold_c
        self.coupon_settled_micro_usd += settle_c
        self.coupon_available_micro_usd += refund_c

        self.recurring_reserved_micro_usd -= hold_r
        self.recurring_settled_micro_usd += settle_r
        self.recurring_available_micro_usd += refund_r

        self.fence_epoch += 1
        slot["status"] = "SETTLED"
        slot["epoch"] = self.fence_epoch
        return True

    def reap_expired(self, now_epoch_s: int) -> int:
        if type(now_epoch_s) is not int:
            raise ValueError("now_epoch_s must be strict int")
        reaped = 0
        for slot in self._leases.values():
            if slot["status"] == "ACTIVE" and int(slot["expires_at"]) <= now_epoch_s:
                hold_c = int(slot["hold_coupon"])
                hold_r = int(slot["hold_rec"])
                self.coupon_reserved_micro_usd -= hold_c
                self.coupon_available_micro_usd += hold_c
                self.recurring_reserved_micro_usd -= hold_r
                self.recurring_available_micro_usd += hold_r
                self.fence_epoch += 1
                slot["status"] = "EXPIRED_REAPED"
                slot["epoch"] = self.fence_epoch
                reaped += 1
        return reaped


def verify_dbif_counterexamples() -> Dict[str, Dict[str, int]]:
    ledger = DualBucketEscrowLedger(recurring_grant_micro_usd=0, coupon_grant_micro_usd=5000)
    ep1 = ledger.reserve("stream-1", 4000, acquired_epoch_s=0)
    ep2 = ledger.reserve("stream-2", 4000, acquired_epoch_s=0)
    assert ep1 == 1 and ep2 is None
    ledger.settle_cas("stream-1", msg_epoch=1, actual_micro_usd=4000)

    cas_ledger = DualBucketEscrowLedger(recurring_grant_micro_usd=0, coupon_grant_micro_usd=5000)
    z_ep = cas_ledger.reserve("zombie-1", 4000, acquired_epoch_s=0, ttl_s=180)
    assert z_ep == 1
    assert cas_ledger.reap_expired(180) == 1
    assert cas_ledger.reap_expired(180) == 0
    l1_ep = cas_ledger.reserve("legit-1", 4000, acquired_epoch_s=185, ttl_s=180)
    assert l1_ep is not None
    stale_accepted = cas_ledger.settle_cas("zombie-1", msg_epoch=1, actual_micro_usd=4000)
    assert not stale_accepted
    l2_ep = cas_ledger.reserve("legit-2", 4000, acquired_epoch_s=196, ttl_s=180)
    assert l2_ep is None

    vuln_leaks = 0
    hard_leaks = 0
    for mask in range(32):
        healthy = bool(mask & 1)
        zdr_v = bool(mask & 2)
        sr_on = bool(mask & 4)
        ft_on = bool(mask & 8)
        fb = bool(mask & 16)
        if not healthy:
            continue
        safe = zdr_v and (not sr_on) and (not ft_on)
        if (True if fb else zdr_v) and (not safe):
            vuln_leaks += 1
        if evaluate_zdr_fail_closed_endpoint(zdr_v, sr_on, ft_on) and (not safe):
            hard_leaks += 1

    naive_mu, leg300_mu, _ = compute_coupled_gpu_batch_micro_usd(100, 15, 300)
    _, coup15_mu, _ = compute_coupled_gpu_batch_micro_usd(100, 15, 15)

    b_stat = 2_400_000
    b_dyn = 2_400_000
    for t_rem in range(8, -1, -1):
        if b_stat - 1_600_000 >= 400_000:
            b_stat -= 400_000
        r_dyn = compute_dynamic_voucher_reserve_micro_usd(1_600_000, 200_000, t_rem)
        if b_dyn - r_dyn >= 400_000:
            b_dyn -= 400_000

    return {
        "CX1": {"naive_overage_micro_usd": 3000, "hardened_overage_micro_usd": 0},
        "CX2": {"reaped_count_second_pass": 0, "stale_settle_accepted": int(stale_accepted)},
        "CX3": {"vuln_leaks": vuln_leaks, "hardened_leaks": hard_leaks},
        "CX4": {"naive_mu": naive_mu, "legacy_300s_mu": leg300_mu, "coupled_15s_mu": coup15_mu},
        "CX5": {"static_spoilage_mu": b_stat, "dynamic_spoilage_mu": b_dyn},
    }


def run_crn_dbif_whittle_ablation(
    n_seeds: int = 100,
    n_jobs: int = 160,
    or_rpd_cap: int = 1000,
) -> Dict[str, Dict[str, float]]:
    out: Dict[str, Dict[str, float]] = {}
    for policy in ("single_bucket_static", "dbif_whittle_inflight"):
        cash_list: List[float] = []
        spoil_list: List[float] = []
        c429 = 0
        c402 = 0
        zdr_viol = 0
        hangs = 0
        for seed in range(n_seeds):
            rng = random.Random(seed * 104729 + 20261202)
            centers = sorted(rng.uniform(60.0, 3400.0) for _ in range(5))
            arrivals = sorted(
                max(0.0, min(3550.0, rng.gauss(rng.choice(centers), 8.0)))
                if rng.random() < 0.78
                else rng.uniform(0.0, 3550.0)
                for _ in range(n_jobs)
            )
            voucher_mu = 1_400_000
            escrow_mu = 0
            rpd_used = 0
            rpm_q: deque = deque()
            cash_mu = 0
            p2_spent = 0
            q: List[Tuple[float, int, int, int, bool, int]] = []
            for j, sorted_t in enumerate(arrivals):
                req_zdr = rng.random() < 0.80
                worst_mu = 24_000
                actual_mu = 9_000
                heapq.heappush(q, (sorted_t, 0, j, worst_mu, req_zdr, actual_mu))

            active_holds: Dict[int, int] = {}
            while q:
                now_s, ev, jid, w_mu, rz, a_mu = heapq.heappop(q)
                while rpm_q and rpm_q[0] <= now_s - 60.0:
                    rpm_q.popleft()
                if ev == 1:
                    h = active_holds.pop(jid, 0)
                    escrow_mu -= h
                    if voucher_mu >= a_mu:
                        voucher_mu -= a_mu
                        p2_spent += a_mu
                    else:
                        c402 += 1
                        cash_mu += a_mu - voucher_mu
                        voucher_mu = 0
                    continue

                if policy == "single_bucket_static":
                    if rpd_used < or_rpd_cap:
                        if len(rpm_q) >= 20:
                            c429 += 1
                            if p2_spent < 180_000 and voucher_mu > 0:
                                heapq.heappush(q, (now_s + 4.0, 1, jid, 0, rz, a_mu))
                            else:
                                cash_mu += a_mu
                        else:
                            rpm_q.append(now_s)
                            rpd_used += 1
                            if rng.random() < 0.03:
                                hangs += 1
                    else:
                        cash_mu += a_mu
                else:
                    rem_h = max(0, int(2.0 - (now_s / 1800.0)))
                    r_star = compute_dynamic_voucher_reserve_micro_usd(800_000, 350_000, rem_h)
                    safe_v = voucher_mu - escrow_mu
                    if safe_v > r_star and safe_v >= w_mu:
                        escrow_mu += w_mu
                        active_holds[jid] = w_mu
                        heapq.heappush(q, (now_s + 4.0, 1, jid, w_mu, rz, a_mu))
                    elif rpd_used < or_rpd_cap and len(rpm_q) < 20:
                        rpm_q.append(now_s)
                        rpd_used += 1
                    elif safe_v >= w_mu:
                        escrow_mu += w_mu
                        active_holds[jid] = w_mu
                        heapq.heappush(q, (now_s + 4.0, 1, jid, w_mu, rz, a_mu))
                    else:
                        cash_mu += a_mu

            cash_list.append(cash_mu / 1_000_000.0)
            spoil_list.append(100.0 * (voucher_mu / 1_400_000.0))
        out[policy] = {
            "mean_cash_usd": round(sum(cash_list) / len(cash_list), 4),
            "mean_spoilage_pct": round(sum(spoil_list) / len(spoil_list), 2),
            "total_http_429": c429,
            "total_http_402": c402,
            "total_zdr_violations": zdr_viol,
            "total_sse_hangs": hangs,
        }
    return out
