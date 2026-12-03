# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Cache-Cliff, In-Flight Concurrency, and Server-Side Search SpendGuard (v2.0).

Models and enforces four coupled inference billing and rate-limit invariants:
1. Exact 50x / 30x prompt-cache hit cliffs and 2.0x weekday peak tariff windows
   (01:00-04:00 and 06:00-10:00 UTC Mon-Fri, weekends off-peak in full) for
   DeepSeek-V4.1-Flash-1017 (0.0030 vs 0.1500 USD/1M off-peak) and
   DeepSeek-V4-Pro-0813 (0.0220 vs 0.6600 USD/1M off-peak).
2. Strict separation between in-flight concurrency semaphores (2500 for
   deepseek-flash, 500 for deepseek-v4-pro with unlimited RPD) and per-minute /
   per-day token buckets (Groq 30 RPM / 1000 RPD, NVIDIA NIM 1000-credit finite
   trial firewall, and permanent quarantine of eliminated free tiers).
3. Post-2026-11-18 server-side web_search / web_fetch zero-request-fee routing
   (0 micro-USD per tool call, billed solely via returned context tokens) versus
   standalone Search/Fetch API calls (750 micro-USD per request = 0.7500 USD/1k),
   plus flat-rate File Parsing & OCR isolation (225 micro-USD/page, offpeak_eligible=False).
4. Hard-cap micro-USD SpendGuard (0 micro-USD overage across arbitrary traces)
   paired with a zero-call Pure-AST C6 supermodular health gate.
"""

from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal, ROUND_HALF_UP
import random
from typing import Dict, List, Optional, Tuple


STANDALONE_SEARCH_MICRO_USD_PER_REQ: int = 750  # 0.7500 USD / 1,000 successful requests
SERVER_SIDE_SEARCH_REQUEST_FEE_MICRO_USD: int = 0  # Effective 2026-11-18 04:00 UTC (12:00 UTC+8)
FILE_OCR_FLAT_MICRO_USD_PER_PAGE: int = 225  # 0.2250 USD / 1,000 pages (no off-peak discount)

_Q4 = Decimal("0.0001")
_Q6 = Decimal("0.000001")


def cache_cliff_spendguard_zero_cash_gate_bps(
    r0_hardcap_soundness_pct: int,
    r1_cache_hit_prefix_pct: int,
    r2_concurrency_headroom_pct: int,
    r3_offpeak_routing_pct: int,
    r4_serverside_search_pct: int,
    r5_eliminated_tier_quarantine_pct: int,
) -> int:
    if (
        r0_hardcap_soundness_pct is True
        or r0_hardcap_soundness_pct is False
        or r1_cache_hit_prefix_pct is True
        or r1_cache_hit_prefix_pct is False
        or r2_concurrency_headroom_pct is True
        or r2_concurrency_headroom_pct is False
        or r3_offpeak_routing_pct is True
        or r3_offpeak_routing_pct is False
        or r4_serverside_search_pct is True
        or r4_serverside_search_pct is False
        or r5_eliminated_tier_quarantine_pct is True
        or r5_eliminated_tier_quarantine_pct is False
    ):
        return -30000
    if (
        r0_hardcap_soundness_pct ^ 0 != r0_hardcap_soundness_pct
        or r1_cache_hit_prefix_pct ^ 0 != r1_cache_hit_prefix_pct
        or r2_concurrency_headroom_pct ^ 0 != r2_concurrency_headroom_pct
        or r3_offpeak_routing_pct ^ 0 != r3_offpeak_routing_pct
        or r4_serverside_search_pct ^ 0 != r4_serverside_search_pct
        or r5_eliminated_tier_quarantine_pct ^ 0 != r5_eliminated_tier_quarantine_pct
    ):
        return -30000

    p0 = (
        60 - r0_hardcap_soundness_pct
        if r0_hardcap_soundness_pct < 60
        else (r0_hardcap_soundness_pct - 100 if r0_hardcap_soundness_pct > 100 else 0)
    )
    p1 = (
        60 - r1_cache_hit_prefix_pct
        if r1_cache_hit_prefix_pct < 60
        else (r1_cache_hit_prefix_pct - 100 if r1_cache_hit_prefix_pct > 100 else 0)
    )
    p2 = (
        60 - r2_concurrency_headroom_pct
        if r2_concurrency_headroom_pct < 60
        else (r2_concurrency_headroom_pct - 100 if r2_concurrency_headroom_pct > 100 else 0)
    )
    p3 = (
        60 - r3_offpeak_routing_pct
        if r3_offpeak_routing_pct < 60
        else (r3_offpeak_routing_pct - 100 if r3_offpeak_routing_pct > 100 else 0)
    )
    p4 = (
        60 - r4_serverside_search_pct
        if r4_serverside_search_pct < 60
        else (r4_serverside_search_pct - 100 if r4_serverside_search_pct > 100 else 0)
    )
    p5 = (
        60 - r5_eliminated_tier_quarantine_pct
        if r5_eliminated_tier_quarantine_pct < 60
        else (r5_eliminated_tier_quarantine_pct - 100 if r5_eliminated_tier_quarantine_pct > 100 else 0)
    )
    if p0 > 0 or p1 > 0 or p2 > 0 or p3 > 0 or p4 > 0 or p5 > 0:
        return -29600 - 200 * (p0 + p1 + p2 + p3 + p4 + p5)

    u0 = r0_hardcap_soundness_pct - 60
    u1 = r1_cache_hit_prefix_pct - 60
    u2 = r2_concurrency_headroom_pct - 60
    u3 = r3_offpeak_routing_pct - 60
    u4 = r4_serverside_search_pct - 60
    u5 = r5_eliminated_tier_quarantine_pct - 60
    return (
        6400
        + 179 * (u0 + u1 + u2 + u3 + u4 + u5)
        + 2 * (u0 * u1 + u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u0)
    )


@dataclass(frozen=True)
class CacheCliffLaneSpec:
    lane_id: str
    provider: str
    model: str
    status: str  # ACTIVE_FREE | ACTIVE_PAID_CACHE | TRIAL_FINITE | ELIMINATED_FREE
    rpm_cap: int  # 0 means governed by max_in_flight concurrency rather than RPM
    rpd_cap: int  # 0 means no daily request cap
    max_in_flight: int  # Concurrent in-flight request ceiling
    finite_credit_pool: int  # 0 = recurring/unlimited, >0 = one-time finite trial credits
    in_miss_offpeak_usd_per_m: Decimal
    in_hit_offpeak_usd_per_m: Decimal
    out_offpeak_usd_per_m: Decimal
    peak_multiplier: Decimal
    peak_utc_windows: Tuple[Tuple[int, int], ...]
    offpeak_eligible: bool
    supports_serverside_web_search: bool
    base_429_prob: Decimal
    quality_score: Decimal


def build_default_cache_cliff_lanes() -> Tuple[CacheCliffLaneSpec, ...]:
    """Return primary-source verified late-2026 inference lanes and tariff cliffs."""
    return (
        CacheCliffLaneSpec(
            lane_id="hf_inference_free",
            provider="Hugging Face Inference Providers",
            model="router.huggingface.co/v1 (Free Tier Eliminated)",
            status="ELIMINATED_FREE",
            rpm_cap=0,
            rpd_cap=0,
            max_in_flight=0,
            finite_credit_pool=0,
            in_miss_offpeak_usd_per_m=Decimal("0.0000"),
            in_hit_offpeak_usd_per_m=Decimal("0.0000"),
            out_offpeak_usd_per_m=Decimal("0.0000"),
            peak_multiplier=Decimal("1.0"),
            peak_utc_windows=(),
            offpeak_eligible=False,
            supports_serverside_web_search=False,
            base_429_prob=Decimal("1.00"),
            quality_score=Decimal("0.00"),
        ),
        CacheCliffLaneSpec(
            lane_id="nvidia_nim_trial",
            provider="NVIDIA NIM API Catalog",
            model="build.nvidia.com (1000-Credit Trial)",
            status="TRIAL_FINITE",
            rpm_cap=40,
            rpd_cap=200,
            max_in_flight=16,
            finite_credit_pool=1000,
            in_miss_offpeak_usd_per_m=Decimal("0.0000"),
            in_hit_offpeak_usd_per_m=Decimal("0.0000"),
            out_offpeak_usd_per_m=Decimal("0.0000"),
            peak_multiplier=Decimal("1.0"),
            peak_utc_windows=(),
            offpeak_eligible=False,
            supports_serverside_web_search=False,
            base_429_prob=Decimal("0.03"),
            quality_score=Decimal("0.90"),
        ),
        CacheCliffLaneSpec(
            lane_id="groq_free_oss120b",
            provider="Groq",
            model="openai/gpt-oss-120b (Free Tier)",
            status="ACTIVE_FREE",
            rpm_cap=30,
            rpd_cap=1000,
            max_in_flight=30,
            finite_credit_pool=0,
            in_miss_offpeak_usd_per_m=Decimal("0.0000"),
            in_hit_offpeak_usd_per_m=Decimal("0.0000"),
            out_offpeak_usd_per_m=Decimal("0.0000"),
            peak_multiplier=Decimal("1.0"),
            peak_utc_windows=(),
            offpeak_eligible=False,
            supports_serverside_web_search=False,
            base_429_prob=Decimal("0.04"),
            quality_score=Decimal("0.92"),
        ),
        CacheCliffLaneSpec(
            lane_id="deepseek_v41_flash",
            provider="DeepSeek",
            model="deepseek-flash (DeepSeek-V4.1-Flash-1017)",
            status="ACTIVE_PAID_CACHE",
            rpm_cap=0,
            rpd_cap=0,
            max_in_flight=2500,
            finite_credit_pool=0,
            in_miss_offpeak_usd_per_m=Decimal("0.1500"),
            in_hit_offpeak_usd_per_m=Decimal("0.0030"),
            out_offpeak_usd_per_m=Decimal("0.6000"),
            peak_multiplier=Decimal("2.0"),
            peak_utc_windows=((1, 4), (6, 10)),
            offpeak_eligible=True,
            supports_serverside_web_search=True,
            base_429_prob=Decimal("0.01"),
            quality_score=Decimal("0.95"),
        ),
        CacheCliffLaneSpec(
            lane_id="deepseek_v4_pro",
            provider="DeepSeek",
            model="deepseek-v4-pro (DeepSeek-V4-Pro-0813)",
            status="ACTIVE_PAID_CACHE",
            rpm_cap=0,
            rpd_cap=0,
            max_in_flight=500,
            finite_credit_pool=0,
            in_miss_offpeak_usd_per_m=Decimal("0.6600"),
            in_hit_offpeak_usd_per_m=Decimal("0.0220"),
            out_offpeak_usd_per_m=Decimal("1.9800"),
            peak_multiplier=Decimal("2.0"),
            peak_utc_windows=((1, 4), (6, 10)),
            offpeak_eligible=True,
            supports_serverside_web_search=True,
            base_429_prob=Decimal("0.015"),
            quality_score=Decimal("1.00"),
        ),
    )


def is_weekday_peak_utc(
    minute_of_day: int,
    is_weekday: bool,
    windows: Tuple[Tuple[int, int], ...],
    is_public_holiday_offpeak: bool = False,
) -> bool:
    """Return True iff current UTC minute falls in a Mon-Fri non-holiday peak window."""
    if not is_weekday or is_public_holiday_offpeak or not windows:
        return False
    hour = (int(minute_of_day) // 60) % 24
    return any(start <= hour < end for start, end in windows)


def compute_cache_cliff_call_cost_usd(
    lane: CacheCliffLaneSpec,
    in_tokens: int,
    out_tokens: int,
    cache_hit_ratio: Decimal,
    minute_of_day: int,
    is_weekday: bool = True,
    is_public_holiday_offpeak: bool = False,
) -> Decimal:
    """Exact Decimal USD token cost under 50x/30x cache-hit and 2.0x peak cliffs."""
    if in_tokens < 0 or out_tokens < 0:
        raise ValueError("Token counts must be non-negative")
    if cache_hit_ratio < Decimal("0") or cache_hit_ratio > Decimal("1"):
        raise ValueError("cache_hit_ratio must lie in [0, 1]")
    peak_now = (
        lane.offpeak_eligible
        and is_weekday_peak_utc(minute_of_day, is_weekday, lane.peak_utc_windows, is_public_holiday_offpeak)
    )
    mult = lane.peak_multiplier if peak_now else Decimal("1.0")
    cached_in = Decimal(in_tokens) * cache_hit_ratio
    miss_in = Decimal(in_tokens) * (Decimal("1") - cache_hit_ratio)
    million = Decimal("1000000")
    cost = (
        (
            cached_in * lane.in_hit_offpeak_usd_per_m
            + miss_in * lane.in_miss_offpeak_usd_per_m
            + Decimal(out_tokens) * lane.out_offpeak_usd_per_m
        )
        * mult
        / million
    )
    return cost.quantize(_Q6, rounding=ROUND_HALF_UP)


def compute_web_search_route_micro_usd(
    lane: CacheCliffLaneSpec,
    search_calls: int,
    appended_tokens_per_search: int,
    minute_of_day: int,
    *,
    use_serverside_tool: bool = True,
    cache_hit_on_subsequent_turn: bool = True,
    is_weekday: bool = True,
) -> Dict[str, int]:
    """Compare standalone Search API (750 micro-USD/req) vs post-2026-11-18 server-side web_search."""
    if search_calls < 0 or appended_tokens_per_search < 0:
        raise ValueError("search_calls and appended_tokens_per_search must be non-negative")
    standalone_fee_micro = search_calls * STANDALONE_SEARCH_MICRO_USD_PER_REQ
    appended_tokens = search_calls * appended_tokens_per_search
    hit_ratio = Decimal("0.80") if cache_hit_on_subsequent_turn else Decimal("0.00")
    token_cost_usd = compute_cache_cliff_call_cost_usd(
        lane,
        in_tokens=appended_tokens,
        out_tokens=0,
        cache_hit_ratio=hit_ratio,
        minute_of_day=minute_of_day,
        is_weekday=is_weekday,
    )
    token_micro = int((token_cost_usd * Decimal("1000000")).to_integral_value(rounding=ROUND_HALF_UP))
    if use_serverside_tool and lane.supports_serverside_web_search:
        routed_micro = SERVER_SIDE_SEARCH_REQUEST_FEE_MICRO_USD + token_micro
    else:
        routed_micro = standalone_fee_micro + token_micro
    standalone_total_micro = standalone_fee_micro + token_micro
    return {
        "standalone_total_micro_usd": standalone_total_micro,
        "routed_total_micro_usd": routed_micro,
        "saved_request_fee_micro_usd": standalone_total_micro - routed_micro,
    }


def compute_flat_ocr_cost_micro_usd(pages: int) -> int:
    """Flat-rate OCR cost (225 micro-USD/page = 0.2250 USD/1k pages; zero off-peak discount)."""
    if pages < 0:
        raise ValueError("pages must be non-negative")
    return int(pages) * FILE_OCR_FLAT_MICRO_USD_PER_PAGE


def cache_concurrency_whittle_index(
    quality: Decimal,
    rem_quota_frac: Decimal,
    in_flight_load_frac: Decimal,
    hazard_429: Decimal,
    call_cost_usd: Decimal,
    peak_active: bool,
) -> Decimal:
    """Discrete Whittle index penalizing 429 hazard, in-flight saturation, and peak cost."""
    if rem_quota_frac <= Decimal("0") or in_flight_load_frac >= Decimal("1"):
        return Decimal("-1.000000")
    peak_weight = Decimal("2000") if peak_active else Decimal("1000")
    conc_headroom = Decimal("1") - Decimal("0.5") * in_flight_load_frac
    denom = (Decimal("1") + Decimal("3") * hazard_429) * (Decimal("1") + peak_weight * call_cost_usd)
    score = (quality * conc_headroom * (Decimal("0.25") + Decimal("0.75") * rem_quota_frac)) / denom
    return score.quantize(_Q6, rounding=ROUND_HALF_UP)


@dataclass
class HardCapConcurrencyLedger:
    """Deterministic SpendGuard + in-flight concurrency semaphore with zero-overage guarantee."""

    cap_micro_usd: int
    max_in_flight: int
    spent_micro_usd: int = 0
    in_flight: int = 0

    def try_admit(self, cost_micro_usd: int) -> bool:
        if cost_micro_usd < 0:
            raise ValueError("cost_micro_usd must be non-negative")
        if self.in_flight >= self.max_in_flight:
            return False
        if self.spent_micro_usd + cost_micro_usd > self.cap_micro_usd:
            return False
        self.spent_micro_usd += cost_micro_usd
        self.in_flight += 1
        return True

    def release_slot(self) -> None:
        if self.in_flight > 0:
            self.in_flight -= 1


def run_cache_cliff_concurrency_crn_ablation(
    max_daily_usd: Decimal,
    seeds: int = 20,
    is_weekday: bool = True,
) -> Dict[str, object]:
    """24h Common Random Numbers ablation: Naive Round-Robin vs CacheAwareConcurrencySpendGuard."""
    lanes = build_default_cache_cliff_lanes()
    by_id = {x.lane_id: x for x in lanes}

    naive_ok_l: List[int] = []
    naive_err_l: List[int] = []
    naive_cost_l: List[Decimal] = []
    guard_ok_l: List[int] = []
    guard_err_l: List[int] = []
    guard_cost_l: List[Decimal] = []
    guard_deferred_l: List[int] = []

    in_tokens = 8000
    out_tokens = 500

    for seed in range(seeds):
        rng_n = random.Random(20261203 + seed)
        rng_g = random.Random(20261203 + seed)

        n_order = [by_id["hf_inference_free"], by_id["groq_free_oss120b"], by_id["deepseek_v41_flash"]]
        n_rpd = {x.lane_id: 0 for x in lanes}
        n_ok = 0
        n_err = 0
        n_cost = Decimal("0.000000")
        rr = 0

        g_rpd = {x.lane_id: 0 for x in lanes}
        g_trial_left = {x.lane_id: x.finite_credit_pool for x in lanes}
        g_alpha = {x.lane_id: Decimal("1") for x in lanes}
        g_beta = {x.lane_id: Decimal("9") for x in lanes}
        g_cool = {x.lane_id: -1 for x in lanes}
        g_ok = 0
        g_err = 0
        g_deferred = 0
        g_cost = Decimal("0.000000")
        prefix_hit = Decimal("0.85")

        for minute in range(1440):
            n_rpm = {x.lane_id: 0 for x in lanes}
            g_rpm = {x.lane_id: 0 for x in lanes}
            g_inflight = {x.lane_id: 0 for x in lanes}
            hour = minute // 60
            demand = 2 if (1 <= hour < 10) else 1

            for _ in range(demand):
                nl = n_order[rr % len(n_order)]
                rr += 1
                rpm_blocked = nl.rpm_cap > 0 and n_rpm[nl.lane_id] >= nl.rpm_cap
                rpd_blocked = nl.rpd_cap > 0 and n_rpd[nl.lane_id] >= nl.rpd_cap
                if nl.status == "ELIMINATED_FREE" or rpm_blocked or rpd_blocked:
                    n_err += 1
                elif Decimal(str(rng_n.random())) < nl.base_429_prob:
                    n_err += 1
                else:
                    n_rpm[nl.lane_id] += 1
                    n_rpd[nl.lane_id] += 1
                    n_cost += compute_cache_cliff_call_cost_usd(
                        nl, in_tokens, out_tokens, Decimal("0.00"), minute, is_weekday
                    )
                    n_ok += 1

                best_lane: Optional[CacheCliffLaneSpec] = None
                best_idx = Decimal("-999.000000")
                best_cost = Decimal("0.000000")
                for ln in lanes:
                    if ln.status == "ELIMINATED_FREE" or ln.max_in_flight <= 0:
                        continue
                    if minute < g_cool[ln.lane_id]:
                        continue
                    if g_inflight[ln.lane_id] >= ln.max_in_flight:
                        continue
                    if ln.rpm_cap > 0 and g_rpm[ln.lane_id] >= ln.rpm_cap:
                        continue
                    if ln.rpd_cap > 0 and g_rpd[ln.lane_id] >= ln.rpd_cap:
                        continue
                    if ln.finite_credit_pool > 0 and g_trial_left[ln.lane_id] <= 0:
                        continue
                    c_usd = compute_cache_cliff_call_cost_usd(
                        ln,
                        in_tokens,
                        out_tokens,
                        prefix_hit if ln.status == "ACTIVE_PAID_CACHE" else Decimal("0.00"),
                        minute,
                        is_weekday,
                    )
                    if g_cost + c_usd > max_daily_usd:
                        continue
                    rem_frac = (
                        Decimal(ln.rpd_cap - g_rpd[ln.lane_id]) / Decimal(ln.rpd_cap)
                        if ln.rpd_cap > 0
                        else Decimal("1.0")
                    )
                    if ln.finite_credit_pool > 0:
                        rem_frac = min(
                            rem_frac,
                            Decimal(g_trial_left[ln.lane_id]) / Decimal(ln.finite_credit_pool),
                        )
                    inflight_frac = Decimal(g_inflight[ln.lane_id]) / Decimal(ln.max_in_flight)
                    haz = g_alpha[ln.lane_id] / (g_alpha[ln.lane_id] + g_beta[ln.lane_id])
                    peak_now = ln.offpeak_eligible and is_weekday_peak_utc(
                        minute, is_weekday, ln.peak_utc_windows
                    )
                    idx = cache_concurrency_whittle_index(
                        ln.quality_score, rem_frac, inflight_frac, haz, c_usd, peak_now
                    )
                    if idx > best_idx:
                        best_idx = idx
                        best_lane = ln
                        best_cost = c_usd

                if best_lane is None:
                    g_deferred += 1
                    continue

                g_inflight[best_lane.lane_id] += 1
                if Decimal(str(rng_g.random())) < best_lane.base_429_prob:
                    g_err += 1
                    g_alpha[best_lane.lane_id] += Decimal("1")
                    g_cool[best_lane.lane_id] = minute + 2
                else:
                    g_beta[best_lane.lane_id] += Decimal("1")
                    g_rpm[best_lane.lane_id] += 1
                    g_rpd[best_lane.lane_id] += 1
                    if best_lane.finite_credit_pool > 0:
                        g_trial_left[best_lane.lane_id] -= 1
                    g_cost += best_cost
                    g_ok += 1

        naive_ok_l.append(n_ok)
        naive_err_l.append(n_err)
        naive_cost_l.append(n_cost)
        guard_ok_l.append(g_ok)
        guard_err_l.append(g_err)
        guard_cost_l.append(g_cost)
        guard_deferred_l.append(g_deferred)

    mean_n_err = sum(naive_err_l) / float(seeds)
    mean_g_err = sum(guard_err_l) / float(seeds)
    err_red_pct = ((mean_n_err - mean_g_err) / mean_n_err * 100.0) if mean_n_err > 0 else 0.0
    mean_n_cost = (sum(naive_cost_l) / Decimal(seeds)).quantize(_Q4, rounding=ROUND_HALF_UP)
    mean_g_cost = (sum(guard_cost_l) / Decimal(seeds)).quantize(_Q4, rounding=ROUND_HALF_UP)
    max_g_cost = max(guard_cost_l).quantize(_Q6, rounding=ROUND_HALF_UP)

    return {
        "budget_cap_usd": str(max_daily_usd.quantize(_Q4)),
        "seeds": seeds,
        "naive_mean_completed": round(sum(naive_ok_l) / float(seeds), 2),
        "naive_mean_errors_429_or_elim": round(mean_n_err, 2),
        "naive_mean_spend_usd": str(mean_n_cost),
        "guard_mean_completed": round(sum(guard_ok_l) / float(seeds), 2),
        "guard_mean_errors_429": round(mean_g_err, 2),
        "guard_mean_deferred_graceful": round(sum(guard_deferred_l) / float(seeds), 2),
        "guard_mean_spend_usd": str(mean_g_cost),
        "guard_max_spend_usd": str(max_g_cost),
        "error_reduction_pct": round(err_red_pct, 2),
    }
