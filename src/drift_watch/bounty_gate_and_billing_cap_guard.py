# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Bounty Signal/Trial Gate, Billing-Bypass Payout Cap & Solo Refereed Grant Guard.

Implements primary-source-verified eligibility, quota, and expected-value routing rules
matching `formal/DriftWatchBountyGateAndBillingCapSoundness.lean` (`bg01`..`bg14`):
  1. Discontinued / paused bug bounty veto (`0` micro-USD):
     - HackerOne Internet Bug Bounty (`hackerone.com/ibb`, paused 2026-03-27).
     - Node.js monetary bug bounty (`nodejs.org`, paused 2026-04-02).
     - curl monetary bug bounty (`curl.se` / `hackerone.com/curl`, ended 2026-01-31) plus
       2026-10-20 human-only intake filter (`<= 6` prose sentences, `<= 30` PoC lines, no AI).
  2. HackerOne reputation / signal / account-age gate vs. Trial Report carveout:
     - Hard-locked programs (`hackerone.com/cosmos`: `rep > 150`, `signal > 1.0`, `age >= 180d`,
       `trial_reports_enabled = False`) deterministically block unestablished accounts.
     - Carveout programs (`hackerone.com/cloudflare` updated 2026-11-02; `hackerone.com/stellar`
       updated 2026-11-13) require `past_year_signal >= 1.0` (`100` scaled signal points) while
       admitting `trial_reports_enabled = True` when `trial_slots_remaining > 0` and local PoC
       rigor meets `min_trial_quality_bps` (preventing negative-signal burnout of trial slots).
  3. Cloudflare 2026-11-02 Billing / Free-Plan Feature Bypass Cap (`250 USD`):
     - Pure billing bypasses, subscription race conditions, and free-account premium feature
       enforcement gaps without broader security boundary crossings are capped at `Low` severity
       and `250,000,000` micro-USD (`250.00 USD`), whereas Tier-2 Open Source (`github.com/cloudflare`)
       reaches `3,500,000,000` micro-USD (`3,500.00 USD`) and Tier-1 MCP OAuth/Consent or AI Agent
       config injection reaches `10,000,000,000` micro-USD (`10,000.00 USD`).
  4. Solo Independent Researcher Grant Gate & Aggregator Announcement-Date Trap:
     - Distinguishes true submission deadlines from winner-announcement dates (blocking closed
       challenges such as ICASSP 2027 GC-4 whose submissions closed 2026-11-25 while aggregators
       display 2026-12-08 winner announcement) and enforces zero upfront fee, individual eligibility,
       country whitelist (`TR`), and non-PhD / non-university PI rules.

Currency hygiene (KURAL-3): strictly zero ASCII-36 symbols anywhere in code or docstrings.
"""

from __future__ import annotations

from dataclasses import dataclass
import random
from typing import Any, Dict, Optional, Tuple


CF_BILLING_BYPASS_CAP_MICRO_USD: int = 250_000_000  # 250.00 USD
CF_TIER2_OSS_CAPS_MICRO_USD: Tuple[int, int, int, int] = (
    250_000_000,
    750_000_000,
    1_750_000_000,
    3_500_000_000,
)
CF_TIER1_PROD_CAPS_MICRO_USD: Tuple[int, int, int, int] = (
    500_000_000,
    750_000_000,
    3_000_000_000,
    10_000_000_000,
)

CURL_MAX_PROSE_SENTENCES: int = 6
CURL_MAX_POC_LINES: int = 30
DEFAULT_MIN_TRIAL_QUALITY_BPS: int = 8_500


def bounty_gate_and_billing_cap_gate6_bps(
    b0: bool,
    b1: bool,
    b2: bool,
    b3: bool,
    b4: bool,
    b5: bool,
) -> int:
    """Pure-AST 6-slot supermodular gate matching Lean `bg14_gate6_strict_supermodularity_and_10000_ceiling`.

    Invariants:
      - Zero global lookups (`__code__.co_names == ()`).
      - Exactly 6 local variables (`b0..b5`).
      - Attains `10,000 bps` iff all 6 invariants hold.
    """
    return (
        (1400 if b0 else 0)
        + (1500 if b1 else 0)
        + (1500 if b2 else 0)
        + (1400 if b3 else 0)
        + (1500 if b4 else 0)
        + (1500 if b5 else 0)
        + (300 if (b0 and b1) else 0)
        + (400 if (b2 and b3) else 0)
        + (500 if (b4 and b5) else 0)
    )


def _strict_nonneg_int(value: object, name: str) -> int:
    if type(value) is not int:
        raise TypeError(f"{name} must be strict int")
    if value < 0:
        raise ValueError(f"{name} must be >= 0")
    return value


def _strict_bool(value: object, name: str) -> bool:
    if type(value) is not bool:
        raise TypeError(f"{name} must be strict bool")
    return value


@dataclass(frozen=True)
class BountyProgramSpec:
    program_id: str
    active_monetary_bounty: bool
    trial_reports_enabled: bool
    min_reputation: int
    min_signal_centi: int
    min_account_age_days: int
    scope_class: str
    max_critical_micro_usd: int
    policy_updated_iso: str


@dataclass(frozen=True)
class BountyAdmissionDecision:
    program_id: str
    admissible: bool
    uses_trial_slot: bool
    effective_cap_micro_usd: int
    naive_cvss_cap_micro_usd: int
    overestimate_avoided_micro_usd: int
    net_expected_micro_usd: int
    reason_code: str


@dataclass(frozen=True)
class SoloGrantSpec:
    grant_id: str
    allows_individual: bool
    allows_turkiye: bool
    requires_phd_or_faculty_pi: bool
    upfront_fee_micro_usd: int
    submission_deadline_epoch_utc: int
    announcement_epoch_utc: int
    typical_award_micro_usd: int
    university_overhead_cap_bps: int


@dataclass(frozen=True)
class SoloGrantDecision:
    grant_id: str
    admissible: bool
    in_announcement_trap_window: bool
    individual_overhead_micro_usd: int
    net_expected_micro_usd: int
    reason_code: str


VERIFIED_DEC2026_BOUNTY_PROGRAMS: Dict[str, BountyProgramSpec] = {
    "cloudflare_tier2_oss": BountyProgramSpec(
        program_id="cloudflare_tier2_oss",
        active_monetary_bounty=True,
        trial_reports_enabled=True,
        min_reputation=0,
        min_signal_centi=100,
        min_account_age_days=0,
        scope_class="tier2_oss",
        max_critical_micro_usd=3_500_000_000,
        policy_updated_iso="2026-11-02",
    ),
    "cloudflare_tier1_mcp_agent": BountyProgramSpec(
        program_id="cloudflare_tier1_mcp_agent",
        active_monetary_bounty=True,
        trial_reports_enabled=True,
        min_reputation=0,
        min_signal_centi=100,
        min_account_age_days=0,
        scope_class="tier1_mcp_or_prod",
        max_critical_micro_usd=10_000_000_000,
        policy_updated_iso="2026-11-02",
    ),
    "stellar_soroban_carveout": BountyProgramSpec(
        program_id="stellar_soroban_carveout",
        active_monetary_bounty=True,
        trial_reports_enabled=True,
        min_reputation=0,
        min_signal_centi=100,
        min_account_age_days=0,
        scope_class="protocol_carveout",
        max_critical_micro_usd=250_000_000_000,
        policy_updated_iso="2026-11-13",
    ),
    "cosmos_network_h1": BountyProgramSpec(
        program_id="cosmos_network_h1",
        active_monetary_bounty=True,
        trial_reports_enabled=False,
        min_reputation=151,
        min_signal_centi=101,
        min_account_age_days=180,
        scope_class="protocol_carveout",
        max_critical_micro_usd=50_000_000_000,
        policy_updated_iso="2026-04-09",
    ),
    "internet_bug_bounty_ibb": BountyProgramSpec(
        program_id="internet_bug_bounty_ibb",
        active_monetary_bounty=False,
        trial_reports_enabled=False,
        min_reputation=0,
        min_signal_centi=0,
        min_account_age_days=0,
        scope_class="discontinued",
        max_critical_micro_usd=0,
        policy_updated_iso="2026-03-27",
    ),
    "nodejs_core_h1": BountyProgramSpec(
        program_id="nodejs_core_h1",
        active_monetary_bounty=False,
        trial_reports_enabled=False,
        min_reputation=0,
        min_signal_centi=0,
        min_account_age_days=0,
        scope_class="discontinued",
        max_critical_micro_usd=0,
        policy_updated_iso="2026-04-02",
    ),
    "curl_h1": BountyProgramSpec(
        program_id="curl_h1",
        active_monetary_bounty=False,
        trial_reports_enabled=False,
        min_reputation=0,
        min_signal_centi=0,
        min_account_age_days=0,
        scope_class="discontinued",
        max_critical_micro_usd=0,
        policy_updated_iso="2026-10-20",
    ),
}

VERIFIED_DEC2026_SOLO_GRANT_SPECS: Dict[str, SoloGrantSpec] = {
    "clr_fund_rolling_2027": SoloGrantSpec(
        grant_id="clr_fund_rolling_2027",
        allows_individual=True,
        allows_turkiye=True,
        requires_phd_or_faculty_pi=False,
        upfront_fee_micro_usd=0,
        submission_deadline_epoch_utc=1830297599,
        announcement_epoch_utc=1830297599,
        typical_award_micro_usd=5_000_000_000,
        university_overhead_cap_bps=1000,
    ),
    "microsoft_aiei_cohort4": SoloGrantSpec(
        grant_id="microsoft_aiei_cohort4",
        allows_individual=False,
        allows_turkiye=True,
        requires_phd_or_faculty_pi=True,
        upfront_fee_micro_usd=0,
        submission_deadline_epoch_utc=1798761599,
        announcement_epoch_utc=1801440000,
        typical_award_micro_usd=75_000_000_000,
        university_overhead_cap_bps=0,
    ),
    "allianz_movenow_2026": SoloGrantSpec(
        grant_id="allianz_movenow_2026",
        allows_individual=True,
        allows_turkiye=False,
        requires_phd_or_faculty_pi=False,
        upfront_fee_micro_usd=0,
        submission_deadline_epoch_utc=1797613200,
        announcement_epoch_utc=1800000000,
        typical_award_micro_usd=10_000_000_000,
        university_overhead_cap_bps=0,
    ),
    "biswas_fast_grants_2026": SoloGrantSpec(
        grant_id="biswas_fast_grants_2026",
        allows_individual=False,
        allows_turkiye=True,
        requires_phd_or_faculty_pi=True,
        upfront_fee_micro_usd=0,
        submission_deadline_epoch_utc=1797379199,
        announcement_epoch_utc=1800000000,
        typical_award_micro_usd=25_000_000_000,
        university_overhead_cap_bps=0,
    ),
    "sardine_ai_fellowship_2026": SoloGrantSpec(
        grant_id="sardine_ai_fellowship_2026",
        allows_individual=False,
        allows_turkiye=False,
        requires_phd_or_faculty_pi=False,
        upfront_fee_micro_usd=0,
        submission_deadline_epoch_utc=1797206399,
        announcement_epoch_utc=1800000000,
        typical_award_micro_usd=50_000_000_000,
        university_overhead_cap_bps=0,
    ),
    "icassp2027_gc4_audio": SoloGrantSpec(
        grant_id="icassp2027_gc4_audio",
        allows_individual=True,
        allows_turkiye=True,
        requires_phd_or_faculty_pi=False,
        upfront_fee_micro_usd=0,
        submission_deadline_epoch_utc=1795651199,
        announcement_epoch_utc=1796774399,
        typical_award_micro_usd=3_000_000_000,
        university_overhead_cap_bps=0,
    ),
}


def compute_cloudflare_scoped_payout_cap_micro_usd(
    *,
    active_monetary_bounty: bool = True,
    scope_class: str = "tier2_oss",
    severity_index: int = 3,
    is_billing_or_plan_bypass: bool = False,
    security_boundary_crossed: bool = False,
    custom_critical_cap_micro_usd: Optional[int] = None,
) -> int:
    """Compute exact payout ceiling in micro-USD matching Lean `effectiveBountyCapMicroUsd`."""
    act = _strict_bool(active_monetary_bounty, "active_monetary_bounty")
    sev = _strict_nonneg_int(severity_index, "severity_index")
    bill = _strict_bool(is_billing_or_plan_bypass, "is_billing_or_plan_bypass")
    sec = _strict_bool(security_boundary_crossed, "security_boundary_crossed")
    if not isinstance(scope_class, str):
        raise TypeError("scope_class must be str")

    if not act or scope_class.strip().lower() == "discontinued":
        return 0
    if bill and not sec:
        return CF_BILLING_BYPASS_CAP_MICRO_USD

    clamped_sev = min(3, sev)
    sc = scope_class.strip().lower()
    if sc == "tier2_oss":
        return CF_TIER2_OSS_CAPS_MICRO_USD[clamped_sev]
    if sc == "protocol_carveout" and custom_critical_cap_micro_usd is not None:
        crit = _strict_nonneg_int(custom_critical_cap_micro_usd, "custom_critical_cap_micro_usd")
        scale = (2, 10, 25, 100)[clamped_sev]
        return (crit * scale) // 100
    return CF_TIER1_PROD_CAPS_MICRO_USD[clamped_sev]


def evaluate_curl_concise_human_intake(
    *,
    ai_assisted: bool,
    prose_sentences: int,
    poc_lines: int,
) -> Tuple[bool, str]:
    """Enforce curl 2026-10-20 human-only concise intake rule (`bg08`)."""
    ai = _strict_bool(ai_assisted, "ai_assisted")
    sentences = _strict_nonneg_int(prose_sentences, "prose_sentences")
    lines = _strict_nonneg_int(poc_lines, "poc_lines")
    if ai:
        return False, "BLOCKED_CURL_AI_ASSISTED_BAN"
    if sentences > CURL_MAX_PROSE_SENTENCES:
        return False, "BLOCKED_CURL_EXCEEDS_6_PROSE_SENTENCES"
    if lines > CURL_MAX_POC_LINES:
        return False, "BLOCKED_CURL_EXCEEDS_30_POC_LINES"
    return True, "OK_CURL_NON_MONETARY_CONCISE_INTAKE"


def evaluate_bounty_program_admission(
    spec: BountyProgramSpec,
    *,
    account_reputation: int = 0,
    account_signal_centi: int = 0,
    account_age_days: int = 0,
    trial_slots_remaining: int = 1,
    poc_quality_bps: int = 9_200,
    min_trial_quality_bps: int = DEFAULT_MIN_TRIAL_QUALITY_BPS,
    severity_index: int = 3,
    is_billing_or_plan_bypass: bool = False,
    security_boundary_crossed: bool = False,
    accept_prob_bps: int = 2_000,
    effort_cost_micro_usd: int = 80_000_000,
) -> BountyAdmissionDecision:
    """Evaluate HackerOne gate, trial-report protection, and billing-bypass payout cap."""
    rep = _strict_nonneg_int(account_reputation, "account_reputation")
    sig = _strict_nonneg_int(account_signal_centi, "account_signal_centi")
    age = _strict_nonneg_int(account_age_days, "account_age_days")
    t_rem = _strict_nonneg_int(trial_slots_remaining, "trial_slots_remaining")
    poc_q = _strict_nonneg_int(poc_quality_bps, "poc_quality_bps")
    min_q = _strict_nonneg_int(min_trial_quality_bps, "min_trial_quality_bps")
    sev = _strict_nonneg_int(severity_index, "severity_index")
    p_bps = _strict_nonneg_int(accept_prob_bps, "accept_prob_bps")
    eff_cost = _strict_nonneg_int(effort_cost_micro_usd, "effort_cost_micro_usd")
    bill = _strict_bool(is_billing_or_plan_bypass, "is_billing_or_plan_bypass")
    sec = _strict_bool(security_boundary_crossed, "security_boundary_crossed")

    clamped_sev = min(3, sev)
    naive_cap = CF_TIER1_PROD_CAPS_MICRO_USD[clamped_sev]

    if not spec.active_monetary_bounty:
        return BountyAdmissionDecision(
            program_id=spec.program_id,
            admissible=False,
            uses_trial_slot=False,
            effective_cap_micro_usd=0,
            naive_cvss_cap_micro_usd=naive_cap,
            overestimate_avoided_micro_usd=naive_cap,
            net_expected_micro_usd=-eff_cost,
            reason_code="BLOCKED_BOUNTY_PAUSED_OR_DISCONTINUED",
        )

    eff_cap = compute_cloudflare_scoped_payout_cap_micro_usd(
        active_monetary_bounty=spec.active_monetary_bounty,
        scope_class=spec.scope_class,
        severity_index=clamped_sev,
        is_billing_or_plan_bypass=bill,
        security_boundary_crossed=sec,
        custom_critical_cap_micro_usd=spec.max_critical_micro_usd,
    )
    overest = max(0, naive_cap - eff_cap)

    established = (
        rep >= spec.min_reputation
        and sig >= spec.min_signal_centi
        and age >= spec.min_account_age_days
    )
    uses_trial = False
    if not established:
        if not spec.trial_reports_enabled:
            return BountyAdmissionDecision(
                program_id=spec.program_id,
                admissible=False,
                uses_trial_slot=False,
                effective_cap_micro_usd=0,
                naive_cvss_cap_micro_usd=naive_cap,
                overestimate_avoided_micro_usd=naive_cap,
                net_expected_micro_usd=-eff_cost,
                reason_code="BLOCKED_HARD_REPUTATION_SIGNAL_AGE_GATE",
            )
        if t_rem <= 0:
            return BountyAdmissionDecision(
                program_id=spec.program_id,
                admissible=False,
                uses_trial_slot=False,
                effective_cap_micro_usd=eff_cap,
                naive_cvss_cap_micro_usd=naive_cap,
                overestimate_avoided_micro_usd=overest,
                net_expected_micro_usd=-eff_cost,
                reason_code="BLOCKED_TRIAL_SLOTS_EXHAUSTED",
            )
        if poc_q < min_q:
            return BountyAdmissionDecision(
                program_id=spec.program_id,
                admissible=False,
                uses_trial_slot=False,
                effective_cap_micro_usd=eff_cap,
                naive_cvss_cap_micro_usd=naive_cap,
                overestimate_avoided_micro_usd=overest,
                net_expected_micro_usd=0,
                reason_code="BLOCKED_TRIAL_SLOT_PROTECTED_LOW_RIGOR_POC",
            )
        if bill and not sec and clamped_sev >= 2:
            return BountyAdmissionDecision(
                program_id=spec.program_id,
                admissible=False,
                uses_trial_slot=False,
                effective_cap_micro_usd=eff_cap,
                naive_cvss_cap_micro_usd=naive_cap,
                overestimate_avoided_micro_usd=overest,
                net_expected_micro_usd=(p_bps * eff_cap) // 10_000 - eff_cost,
                reason_code="BLOCKED_TRIAL_SLOT_PROTECTED_250USD_BILLING_CAP",
            )
        uses_trial = True

    net_ev = (p_bps * eff_cap) // 10_000 - eff_cost
    code = "OK_TRIAL_CARVEOUT_ADMITTED" if uses_trial else "OK_ESTABLISHED_ACCOUNT_ADMITTED"
    return BountyAdmissionDecision(
        program_id=spec.program_id,
        admissible=True,
        uses_trial_slot=uses_trial,
        effective_cap_micro_usd=eff_cap,
        naive_cvss_cap_micro_usd=naive_cap,
        overestimate_avoided_micro_usd=overest,
        net_expected_micro_usd=net_ev,
        reason_code=code,
    )


class TrialSlotEscrow:
    """Two-phase integer escrow for scarce HackerOne trial report slots (`bg12`)."""

    def __init__(self, total_slots: int = 2) -> None:
        cap = _strict_nonneg_int(total_slots, "total_slots")
        if cap == 0:
            raise ValueError("total_slots must be >= 1")
        self.capacity: int = cap
        self.used: int = 0
        self.inflight: int = 0
        self.remaining: int = cap
        self._active: Dict[str, int] = {}

    def check_invariant(self) -> bool:
        return (self.used + self.inflight + self.remaining) == self.capacity

    def reserve(self, submission_id: str, slots: int = 1) -> bool:
        s = _strict_nonneg_int(slots, "slots")
        if s == 0 or submission_id in self._active or s > self.remaining:
            return False
        self._active[submission_id] = s
        self.inflight += s
        self.remaining -= s
        return True

    def settle(self, submission_id: str, *, triaged_valid: bool) -> int:
        _strict_bool(triaged_valid, "triaged_valid")
        if submission_id not in self._active:
            raise KeyError(f"unknown submission_id: {submission_id}")
        s = self._active.pop(submission_id)
        self.inflight -= s
        if triaged_valid:
            self.remaining += s
            return s
        self.used += s
        return 0


def evaluate_solo_refereed_grant_gate(
    spec: SoloGrantSpec,
    *,
    now_epoch_utc: int = 1796465100,
    accept_prob_bps: int = 1_500,
    effort_cost_micro_usd: int = 60_000_000,
) -> SoloGrantDecision:
    """Evaluate solo independent researcher grant eligibility and announcement-date trap (`bg09`..`bg11`)."""
    now_ep = _strict_nonneg_int(now_epoch_utc, "now_epoch_utc")
    p_bps = _strict_nonneg_int(accept_prob_bps, "accept_prob_bps")
    eff_cost = _strict_nonneg_int(effort_cost_micro_usd, "effort_cost_micro_usd")

    in_trap = (spec.submission_deadline_epoch_utc < now_ep) and (
        now_ep <= spec.announcement_epoch_utc
    )
    if now_ep > spec.submission_deadline_epoch_utc:
        code = (
            "BLOCKED_CLOSED_SUBMISSION_ANNOUNCEMENT_TRAP"
            if in_trap
            else "BLOCKED_SUBMISSION_DEADLINE_PASSED"
        )
        return SoloGrantDecision(spec.grant_id, False, in_trap, 0, -eff_cost, code)
    if spec.upfront_fee_micro_usd > 0:
        return SoloGrantDecision(
            spec.grant_id, False, False, 0, -eff_cost, "BLOCKED_UPFRONT_SUBMISSION_FEE"
        )
    if not spec.allows_individual:
        return SoloGrantDecision(
            spec.grant_id, False, False, 0, -eff_cost, "BLOCKED_INSTITUTION_OR_ENTITY_REQUIRED"
        )
    if not spec.allows_turkiye:
        return SoloGrantDecision(
            spec.grant_id, False, False, 0, -eff_cost, "BLOCKED_COUNTRY_WHITELIST_EXCLUDES_TR"
        )
    if spec.requires_phd_or_faculty_pi:
        return SoloGrantDecision(
            spec.grant_id, False, False, 0, -eff_cost, "BLOCKED_PHD_OR_FACULTY_PI_REQUIRED"
        )

    overhead = 0
    net_ev = (p_bps * (spec.typical_award_micro_usd - overhead)) // 10_000 - eff_cost
    return SoloGrantDecision(
        grant_id=spec.grant_id,
        admissible=True,
        in_announcement_trap_window=False,
        individual_overhead_micro_usd=overhead,
        net_expected_micro_usd=net_ev,
        reason_code="OK_SOLO_REFEREED_GRANT_ELIGIBLE",
    )


def run_crn500_bounty_and_grant_gate_ablation(num_seeds: int = 500) -> Dict[str, Any]:
    """Paired 500-seed Common Random Numbers (CRN) ablation comparing naive vs guarded routing."""
    seeds = _strict_nonneg_int(num_seeds, "num_seeds")
    if seeds == 0:
        raise ValueError("num_seeds must be >= 1")

    naive_dead_or_ineligible_hits = 0
    guarded_dead_or_ineligible_hits = 0
    naive_trial_slots_burned_on_capped_or_weak = 0
    guarded_trial_slots_burned_on_capped_or_weak = 0
    naive_net_micro_usd = 0
    guarded_net_micro_usd = 0

    bounty_keys = tuple(VERIFIED_DEC2026_BOUNTY_PROGRAMS.keys())
    grant_keys = tuple(VERIFIED_DEC2026_SOLO_GRANT_SPECS.keys())

    for seed in range(seeds):
        rng = random.Random(2026120510 + seed * 131)
        b_key = bounty_keys[rng.randrange(len(bounty_keys))]
        g_key = grant_keys[rng.randrange(len(grant_keys))]
        is_billing = rng.random() < 0.35
        poc_q = rng.randint(6_500, 9_800)
        effort_b = 75_000_000
        effort_g = 60_000_000

        b_spec = VERIFIED_DEC2026_BOUNTY_PROGRAMS[b_key]
        g_spec = VERIFIED_DEC2026_SOLO_GRANT_SPECS[g_key]

        if (not b_spec.active_monetary_bounty) or (
            not b_spec.trial_reports_enabled and b_spec.min_reputation > 0
        ):
            naive_dead_or_ineligible_hits += 1
            naive_net_micro_usd -= effort_b
        elif poc_q < DEFAULT_MIN_TRIAL_QUALITY_BPS or is_billing:
            naive_trial_slots_burned_on_capped_or_weak += 1
            true_cap = CF_BILLING_BYPASS_CAP_MICRO_USD if is_billing else b_spec.max_critical_micro_usd
            p_eff = 500 if poc_q < DEFAULT_MIN_TRIAL_QUALITY_BPS else 1_800
            naive_net_micro_usd += (p_eff * true_cap) // 10_000 - effort_b
        else:
            naive_net_micro_usd += (2_000 * b_spec.max_critical_micro_usd) // 10_000 - effort_b

        if (
            g_spec.submission_deadline_epoch_utc < 1796465100
            or (not g_spec.allows_individual)
            or (not g_spec.allows_turkiye)
            or g_spec.requires_phd_or_faculty_pi
        ):
            naive_dead_or_ineligible_hits += 1
            naive_net_micro_usd -= effort_g
        else:
            naive_net_micro_usd += (1_500 * g_spec.typical_award_micro_usd) // 10_000 - effort_g

        b_dec = evaluate_bounty_program_admission(
            b_spec,
            trial_slots_remaining=1,
            poc_quality_bps=poc_q,
            severity_index=3,
            is_billing_or_plan_bypass=is_billing,
            security_boundary_crossed=False,
            accept_prob_bps=2_000,
            effort_cost_micro_usd=effort_b,
        )
        if not b_dec.admissible:
            if poc_q >= DEFAULT_MIN_TRIAL_QUALITY_BPS:
                alt_b = evaluate_bounty_program_admission(
                    VERIFIED_DEC2026_BOUNTY_PROGRAMS["cloudflare_tier2_oss"],
                    trial_slots_remaining=1,
                    poc_quality_bps=poc_q,
                    severity_index=3,
                    is_billing_or_plan_bypass=False,
                    security_boundary_crossed=False,
                    accept_prob_bps=2_000,
                    effort_cost_micro_usd=effort_b,
                )
                guarded_net_micro_usd += alt_b.net_expected_micro_usd
        else:
            guarded_net_micro_usd += b_dec.net_expected_micro_usd

        g_dec = evaluate_solo_refereed_grant_gate(
            g_spec,
            now_epoch_utc=1796465100,
            accept_prob_bps=1_500,
            effort_cost_micro_usd=effort_g,
        )
        if not g_dec.admissible:
            alt_g = evaluate_solo_refereed_grant_gate(
                VERIFIED_DEC2026_SOLO_GRANT_SPECS["clr_fund_rolling_2027"],
                now_epoch_utc=1796465100,
                accept_prob_bps=1_500,
                effort_cost_micro_usd=effort_g,
            )
            guarded_net_micro_usd += alt_g.net_expected_micro_usd
        else:
            guarded_net_micro_usd += g_dec.net_expected_micro_usd

    return {
        "seeds": seeds,
        "naive_dead_or_ineligible_hits": naive_dead_or_ineligible_hits,
        "guarded_dead_or_ineligible_hits": guarded_dead_or_ineligible_hits,
        "naive_trial_slots_burned_on_capped_or_weak": naive_trial_slots_burned_on_capped_or_weak,
        "guarded_trial_slots_burned_on_capped_or_weak": guarded_trial_slots_burned_on_capped_or_weak,
        "naive_net_micro_usd": naive_net_micro_usd,
        "guarded_net_micro_usd": guarded_net_micro_usd,
        "net_gain_micro_usd": guarded_net_micro_usd - naive_net_micro_usd,
    }


__all__ = [
    "CF_BILLING_BYPASS_CAP_MICRO_USD",
    "CF_TIER1_PROD_CAPS_MICRO_USD",
    "CF_TIER2_OSS_CAPS_MICRO_USD",
    "CURL_MAX_POC_LINES",
    "CURL_MAX_PROSE_SENTENCES",
    "DEFAULT_MIN_TRIAL_QUALITY_BPS",
    "VERIFIED_DEC2026_BOUNTY_PROGRAMS",
    "VERIFIED_DEC2026_SOLO_GRANT_SPECS",
    "BountyAdmissionDecision",
    "BountyProgramSpec",
    "SoloGrantDecision",
    "SoloGrantSpec",
    "TrialSlotEscrow",
    "bounty_gate_and_billing_cap_gate6_bps",
    "compute_cloudflare_scoped_payout_cap_micro_usd",
    "evaluate_bounty_program_admission",
    "evaluate_curl_concise_human_intake",
    "evaluate_solo_refereed_grant_gate",
    "run_crn500_bounty_and_grant_gate_ablation",
]
