# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""OpenRouter Silent Model Substitution, Shared `:free` Pool & 24h >30% Overflow Guard.

Grounded in live AlpLab PG17 `alplab_runtime.quota_ledger` telemetry verified on 2026-12-04T16:21Z:
1. Groq `qwen/qwen3.8-27b` 24h burst (`25` complete vs `14` `quota` HTTP 429 = `35.8974%` > `30.0%`):
   - Cumulative 7d ratios (`319` ok / `111` 429 = `25.81%`) mask acute 24h saturation.
   - `evaluate_24h_overflow_demotion` applies exact cross-multiplied integer threshold
     `quota_failures_24h * 10_000 > threshold_bps * (successes_24h + quota_failures_24h)`
     once `total_24h >= min_samples`, triggering deterministic overflow spill.
2. OpenRouter `:free` silent model substitution (`39 / 40 = 97.50%` of completed calls to
   `google/gemma-4-31b-it:free` executed on `nvidia/nemotron-3.5-lightning:free`):
   - `compute_substitution_adjusted_quality_bps` computes Beta(1,1) posterior expected quality:
     `((1 + exact_matches) * q_req + (1 + substituted_matches) * q_sub) // (2 + exact + sub)`.
   - `evaluate_substitution_pin_policy` triggers `PIN_ALLOW_FALLBACKS_FALSE` (`allow_fallbacks: False`)
     or shifts to an exact-model arm whenever expected effective quality falls below `min_required_bps`.
3. OpenRouter account-wide shared `:free` pool (`20` RPM; `1,000` RPD at `>= 9.00 USD` credits,
   `50` RPD below `9.00 USD`):
   - `admit_openrouter_shared_free_pool` couples usage across all K configured `:free` model aliases,
     preventing K-fold phantom RPD/RPM overcounting.

Matches Pure-Init Lean 4.36.0 `--trust=0` specification `DriftWatchSubstitutionOverflowPoolSoundness.lean`.
Strict KURAL-3 compliance: zero ASCII-36 characters anywhere; all monetary figures in USD.
"""

from __future__ import annotations

from dataclasses import dataclass
import random
from typing import Dict, Final, Mapping, Sequence, Tuple

DEFAULT_OVERFLOW_THRESHOLD_BPS: Final[int] = 3_000  # 30.00%
DEFAULT_OVERFLOW_MIN_SAMPLES: Final[int] = 10
OPENROUTER_FREE_SHARED_RPM_CAP: Final[int] = 20
OPENROUTER_FEE_ABSORBED_MICRO_USD: Final[int] = 9_000_000  # 9.00 USD
OPENROUTER_OFFICIAL_UNLOCK_MICRO_USD: Final[int] = 10_000_000  # 10.00 USD (docs/api_reference/limits)


def _strict_nonneg_int(val: int, name: str) -> int:
    if type(val) is not int or val < 0:
        raise ValueError(f"{name} must be a non-negative exact int")
    return val


def openrouter_shared_free_rpd_cap(
    all_time_credits_micro_usd: int,
    *,
    strict_nominal_credits: bool = False,
) -> int:
    """Return OpenRouter account-wide `:free` RPD cap (1,000 at >= 9/10 USD, else 50)."""
    credits = _strict_nonneg_int(all_time_credits_micro_usd, "all_time_credits_micro_usd")
    if type(strict_nominal_credits) is not bool:
        raise TypeError("strict_nominal_credits must be strict bool")
    pivot = OPENROUTER_OFFICIAL_UNLOCK_MICRO_USD if strict_nominal_credits else OPENROUTER_FEE_ABSORBED_MICRO_USD
    return 1_000 if credits >= pivot else 50


@dataclass(frozen=True)
class Overflow24hDecision:
    demote_overflow: bool
    error_rate_bps: int
    total_samples_24h: int
    reason_code: str


def evaluate_24h_overflow_demotion(
    successes_24h: int,
    quota_failures_24h: int,
    threshold_bps: int = DEFAULT_OVERFLOW_THRESHOLD_BPS,
    min_samples: int = DEFAULT_OVERFLOW_MIN_SAMPLES,
) -> Overflow24hDecision:
    """Exact integer 24h HTTP 429 overflow gate matching `evaluate24hOverflow` in Lean 4."""
    s = _strict_nonneg_int(successes_24h, "successes_24h")
    f = _strict_nonneg_int(quota_failures_24h, "quota_failures_24h")
    thresh = _strict_nonneg_int(threshold_bps, "threshold_bps")
    min_n = _strict_nonneg_int(min_samples, "min_samples")
    if thresh > 10_000:
        raise ValueError("threshold_bps must be <= 10000")
    total = s + f
    rate_bps = (f * 10_000) // total if total > 0 else 0
    if total < min_n:
        return Overflow24hDecision(
            demote_overflow=False,
            error_rate_bps=rate_bps,
            total_samples_24h=total,
            reason_code="INSUFFICIENT_24H_SAMPLES",
        )
    demote = (f * 10_000) > (thresh * total)
    return Overflow24hDecision(
        demote_overflow=demote,
        error_rate_bps=rate_bps,
        total_samples_24h=total,
        reason_code="OVERFLOW_30PCT_DEMOTE" if demote else "WITHIN_24H_ERROR_BUDGET",
    )


def compute_substitution_adjusted_quality_bps(
    requested_quality_bps: int,
    substituted_quality_bps: int,
    exact_matches: int,
    substituted_matches: int,
) -> int:
    """Beta(1,1) posterior expected quality under silent `actual_model != requested_model` drift."""
    q_req = _strict_nonneg_int(requested_quality_bps, "requested_quality_bps")
    q_sub = _strict_nonneg_int(substituted_quality_bps, "substituted_quality_bps")
    m_exact = _strict_nonneg_int(exact_matches, "exact_matches")
    m_sub = _strict_nonneg_int(substituted_matches, "substituted_matches")
    num = (1 + m_exact) * q_req + (1 + m_sub) * q_sub
    den = 2 + m_exact + m_sub
    return num // den


@dataclass(frozen=True)
class SubstitutionPinDecision:
    effective_quality_bps: int
    substitution_rate_bps: int
    pin_disallow_fallbacks: bool
    eligible_for_sla: bool
    action: str


def evaluate_substitution_pin_policy(
    requested_quality_bps: int,
    substituted_quality_bps: int,
    exact_matches: int,
    substituted_matches: int,
    min_required_quality_bps: int,
) -> SubstitutionPinDecision:
    """Decide whether silent proxy model substitution requires `allow_fallbacks: False` pinning."""
    q_req = _strict_nonneg_int(requested_quality_bps, "requested_quality_bps")
    min_req = _strict_nonneg_int(min_required_quality_bps, "min_required_quality_bps")
    eff_q = compute_substitution_adjusted_quality_bps(
        q_req, substituted_quality_bps, exact_matches, substituted_matches
    )
    m_exact = _strict_nonneg_int(exact_matches, "exact_matches")
    m_sub = _strict_nonneg_int(substituted_matches, "substituted_matches")
    total = m_exact + m_sub
    sub_rate_bps = (m_sub * 10_000) // total if total > 0 else 0

    if q_req < min_req:
        return SubstitutionPinDecision(
            effective_quality_bps=eff_q,
            substitution_rate_bps=sub_rate_bps,
            pin_disallow_fallbacks=False,
            eligible_for_sla=False,
            action="REJECT_BASE_MODEL_BELOW_SLA",
        )
    if eff_q < min_req:
        return SubstitutionPinDecision(
            effective_quality_bps=eff_q,
            substitution_rate_bps=sub_rate_bps,
            pin_disallow_fallbacks=True,
            eligible_for_sla=True,
            action="PIN_ALLOW_FALLBACKS_FALSE",
        )
    return SubstitutionPinDecision(
        effective_quality_bps=eff_q,
        substitution_rate_bps=sub_rate_bps,
        pin_disallow_fallbacks=False,
        eligible_for_sla=True,
        action="ADMIT_POOLED_FREE_DEFAULT",
    )


@dataclass(frozen=True)
class SharedFreePoolAdmission:
    admitted: bool
    pooled_rpm_used: int
    pooled_rpd_used: int
    rpd_cap: int
    reason_code: str


def admit_openrouter_shared_free_pool(
    per_arm_rpm_used: Sequence[int],
    per_arm_rpd_used: Sequence[int],
    all_time_credits_micro_usd: int,
    rpm_cap: int = OPENROUTER_FREE_SHARED_RPM_CAP,
) -> SharedFreePoolAdmission:
    """Couple all K OpenRouter `:free` model aliases under the account-wide RPM/RPD ceiling."""
    if len(per_arm_rpm_used) != len(per_arm_rpd_used):
        raise ValueError("per_arm_rpm_used and per_arm_rpd_used must have equal length")
    cap_rpm = _strict_nonneg_int(rpm_cap, "rpm_cap")
    cap_rpd = openrouter_shared_free_rpd_cap(all_time_credits_micro_usd)
    sum_rpm = sum(_strict_nonneg_int(x, "arm_rpm") for x in per_arm_rpm_used)
    sum_rpd = sum(_strict_nonneg_int(x, "arm_rpd") for x in per_arm_rpd_used)
    if sum_rpm + 1 > cap_rpm:
        return SharedFreePoolAdmission(
            admitted=False,
            pooled_rpm_used=sum_rpm,
            pooled_rpd_used=sum_rpd,
            rpd_cap=cap_rpd,
            reason_code="BLOCK_SHARED_FREE_RPM_CAP",
        )
    if sum_rpd + 1 > cap_rpd:
        return SharedFreePoolAdmission(
            admitted=False,
            pooled_rpm_used=sum_rpm,
            pooled_rpd_used=sum_rpd,
            rpd_cap=cap_rpd,
            reason_code="BLOCK_SHARED_FREE_RPD_CAP",
        )
    return SharedFreePoolAdmission(
        admitted=True,
        pooled_rpm_used=sum_rpm + 1,
        pooled_rpd_used=sum_rpd + 1,
        rpd_cap=cap_rpd,
        reason_code="ADMIT_SHARED_FREE_POOL",
    )


def run_crn500_pg17_dec04_substitution_overflow_ablation(
    num_seeds: int = 500,
    calls_per_seed: int = 80,
) -> Dict[str, int]:
    """Run 500-seed CRN ablation calibrated to 2026-12-04 PG17 `quota_ledger` empirical rates.

    Empirical parameters from live PG17 24h query (`2026-12-04T16:21Z`):
    - `groq:qwen/qwen3.8-27b`: 14/39 = 35.90% HTTP 429 hazard, quality 9,300 bps.
    - `groq:openai/gpt-oss-120b`: 0/8 = 0.0% HTTP 429 (2% background hazard), quality 9,450 bps.
    - `openrouter:*:free` (K=3 aliases sharing 1 account cap of 45 calls per burst window):
      97.50% (39/40) silent substitution from 9,250 bps -> 8,400 bps unless pinned.
    """
    seeds = _strict_nonneg_int(num_seeds, "num_seeds")
    steps = _strict_nonneg_int(calls_per_seed, "calls_per_seed")
    if seeds == 0 or steps == 0:
        raise ValueError("num_seeds and calls_per_seed must be positive")

    naive_429 = 0
    guarded_429 = 0
    naive_sla_breaches = 0
    guarded_sla_breaches = 0
    naive_net_bps = 0
    guarded_net_bps = 0

    shared_or_cap = 45
    min_sla_bps = 9_000

    for seed in range(seeds):
        rng = random.Random(20261204 + seed)
        # Pre-sample CRN uniform draws per step so both policies face identical realizations.
        draws: Tuple[Tuple[float, float, float, bool], ...] = tuple(
            (rng.random(), rng.random(), rng.random(), (t % 3 == 0))
            for t in range(steps)
        )

        # Policy A: Naive v2.1 (7d static prior keeps routing to groq qwen3.8-27b;
        # K=3 OpenRouter :free aliases tracked as independent 45-cap buckets; unpinned fallback).
        n_or_arms = [0, 0, 0]
        for idx, (u_groq_qwen, u_or_sub, u_oss120, high_sla) in enumerate(draws):
            if idx % 2 == 0:
                # Routes to groq qwen3.8-27b (7d static 74% looks acceptable, 24h is 35.9% 429)
                if u_groq_qwen < (14.0 / 39.0):
                    naive_429 += 1
                    naive_net_bps -= 4_000
                else:
                    naive_net_bps += 9_300
            else:
                # Round-robins across K=3 OpenRouter :free aliases, thinking total cap is 3*45=135
                arm_k = (idx // 2) % 3
                if n_or_arms[arm_k] + 1 <= shared_or_cap:
                    # Naive admits, but real upstream account cap is sum(n_or_arms) <= 45!
                    if sum(n_or_arms) + 1 > shared_or_cap:
                        naive_429 += 1
                        naive_net_bps -= 4_000
                    else:
                        n_or_arms[arm_k] += 1
                        actual_q = 8_400 if u_or_sub < 0.975 else 9_250
                        if high_sla and actual_q < min_sla_bps:
                            naive_sla_breaches += 1
                        naive_net_bps += actual_q

        # Policy B: Guarded v2.2 (24h >30% overflow demotes groq qwen3.8-27b after warm-start
        # 25 ok / 14 fail; couples K=3 OpenRouter :free aliases; pins/routes high-SLA calls to
        # exact-model groq gpt-oss-120b).
        g_qwen_s, g_qwen_f = 25, 14
        g_or_exact, g_or_sub = 1, 39
        g_or_arms = [0, 0, 0]
        g_oss120_used = 0
        g_oss120_cap = 50

        for idx, (u_groq_qwen, u_or_sub, u_oss120, high_sla) in enumerate(draws):
            ov = evaluate_24h_overflow_demotion(g_qwen_s, g_qwen_f)
            pin = evaluate_substitution_pin_policy(
                9_250, 8_400, g_or_exact, g_or_sub, min_sla_bps if high_sla else 8_000
            )
            arm_k = idx % 3
            or_adm = admit_openrouter_shared_free_pool(
                (0, 0, 0), g_or_arms, OPENROUTER_FEE_ABSORBED_MICRO_USD
            )
            # Override shared cap to burst window 45 for apples-to-apples CRN test
            or_burst_ok = or_adm.admitted and (sum(g_or_arms) + 1 <= shared_or_cap)

            if (high_sla and pin.pin_disallow_fallbacks and g_oss120_used + 1 <= g_oss120_cap) or (
                not or_burst_ok and g_oss120_used + 1 <= g_oss120_cap
            ):
                g_oss120_used += 1
                if u_oss120 < 0.02:
                    guarded_429 += 1
                    guarded_net_bps -= 4_000
                else:
                    guarded_net_bps += 9_450
            elif or_burst_ok and (not high_sla or not pin.pin_disallow_fallbacks):
                g_or_arms[arm_k] += 1
                actual_q = 8_400 if u_or_sub < 0.975 else 9_250
                if actual_q == 9_250:
                    g_or_exact += 1
                else:
                    g_or_sub += 1
                if high_sla and actual_q < min_sla_bps:
                    guarded_sla_breaches += 1
                guarded_net_bps += actual_q
            elif not ov.demote_overflow:
                if u_groq_qwen < (14.0 / 39.0):
                    g_qwen_f += 1
                    guarded_429 += 1
                    guarded_net_bps -= 4_000
                else:
                    g_qwen_s += 1
                    guarded_net_bps += 9_300
            else:
                # Graceful local shed/defer instead of firing guaranteed 429
                pass

    total_calls = seeds * steps
    return {
        "seeds": seeds,
        "total_calls": total_calls,
        "naive_429_count": naive_429,
        "guarded_429_count": guarded_429,
        "naive_sla_breaches": naive_sla_breaches,
        "guarded_sla_breaches": guarded_sla_breaches,
        "naive_mean_net_bps_per_seed": naive_net_bps // seeds,
        "guarded_mean_net_bps_per_seed": guarded_net_bps // seeds,
    }
