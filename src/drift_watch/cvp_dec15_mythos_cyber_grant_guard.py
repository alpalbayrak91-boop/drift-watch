# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Anthropic CVP Dec 15 WIF Cutoff, Mythos/Fable 50% Coupled Trunk Reservation,
Renewal-Reward ETag-less / Telemetry TTL Guard, and Cyber/AI-Safety Grant CSV Gate.

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID: 0009-0008-9737-4477)
Package: SAAT-mahmutmaho31-202612051835 (IS-GUNDEM-08 / KONU-5-FIRSAT-KOTA-RADARI)
Currency Policy: USD only (zero ASCII-36 bytes).

Implements 5 live-verified OpenAlex method-transfer operators across 10 disjoint subfields:
  1. YT-K5-05DEC-2050-01: Costly State Verification (2002 -> 1710, 275:1 = 275.00x)
  2. YT-K5-05DEC-2050-02: Renewal-Reward Process (2613 -> 1404, 194:1 = 194.00x)
  3. YT-K5-05DEC-2050-03: Shiryaev-Roberts Change-Point (1804 -> 2213, 126:1 = 126.00x)
  4. YT-K5-05DEC-2050-04: Trunk Reservation (1705 -> 1702, 207:2 = 103.50x)
  5. YT-K5-05DEC-2050-05: Scoring Auction (1803 -> 2614, 164:2 = 82.00x)
"""

from __future__ import annotations

import ast
import hashlib
import inspect
import math
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

# ---------------------------------------------------------------------------
# Canonical Constants (Verified 2026-12-05 UTC; zero ASCII-36 characters)
# ---------------------------------------------------------------------------
ANTHROPIC_CVP_DEC15_WIF_CUTOFF_EPOCH_UTC: int = 1_797_292_800  # 2026-12-15T00:00:00Z
CVP_MAX_SHORT_KEY_TTL_SEC: int = 604_800                      # 7 days (7 * 86,400s)
CVP_RED_TEAM_SEAT_CAP: int = 75
CVP_SPECIALIZED_SEAT_CAP: int = 25
AO_MAX_STIPEND_BPS: int = 5_000                               # 50.00% maintainer stipend ceiling
AO_MIN_CO_MAINTAINERS: int = 2
AO_MIN_DOWNSTREAM_DEPENDENTS: int = 10
RENEWAL_REWARD_DEFAULT_CAP_SEC: int = 3_600

CVP_PAID_PLANS: Tuple[str, ...] = ("PRO", "MAX", "ULTRA", "TEAM", "ENTERPRISE", "CONSOLE_BILLED")
CVP_TIERS: Tuple[str, ...] = ("DEFENSE_ACCESS", "RED_TEAM", "SPECIALIZED")
MYTHOS_MODEL_PREFIXES: Tuple[str, ...] = ("claude-mythos-5.2", "claude-mythos-5.1", "claude-mythos")
FABLE_MODEL_PREFIXES: Tuple[str, ...] = ("claude-opus-5.5", "claude-sonnet-5.5", "claude-fable")

DAYBREAK_BEDROCK_US_EAST_2_MODELS: Tuple[str, ...] = (
    "openai.gpt-daybreak-blue-5.6-sol",
    "openai.gpt-5.6-cyber",
)
DAYBREAK_UNSUPPORTED_BEDROCK_ALIASES: Tuple[str, ...] = (
    "gpt-daybreak-blue-latest",
    "gpt-daybreak-red-latest",
    "openai.gpt-daybreak-blue-latest",
    "openai.gpt-daybreak-red-latest",
)

LIVE_TELEMETRY_PATH_PREFIXES: Tuple[str, ...] = (
    "/rate-limit",
    "/api/v1/auth/key",
    "/api/v1/key",
    "/v1/dashboard/billing",
    "/v1/organization/costs",
    "/usage",
    "/credits",
)

SCHOLARLY_ETAGLESS_SOURCES: Tuple[str, ...] = (
    "openalex",
    "crossref",
    "arxiv",
    "europepmc",
    "pubchem",
    "uniprot",
    "lmfdb",
    "zbmath",
    "openlibrary",
    "wikidata_api",
    "zenodo",
)


@dataclass(frozen=True)
class OpenAlexTransferPair:
    pair_id: str
    query_phrase: str
    total_works: int
    field_a_code: str
    field_a_name: str
    field_a_works: int
    field_a_anchor_id: str
    field_a_anchor_doi: str
    field_a_citations: int
    field_b_code: str
    field_b_name: str
    field_b_works: int
    field_b_anchor_id: str
    field_b_anchor_doi: Optional[str]
    field_b_citations: int

    @property
    def ratio_x100(self) -> int:
        return (self.field_a_works * 100) // self.field_b_works


OPENALEX_IS_GUNDEM_08_5_PAIRS_20261205: Tuple[OpenAlexTransferPair, ...] = (
    OpenAlexTransferPair(
        pair_id="YT-K5-05DEC-2050-01",
        query_phrase="costly state verification",
        total_works=330,
        field_a_code="2002",
        field_a_name="Economics and Econometrics",
        field_a_works=275,
        field_a_anchor_id="https://openalex.org/W2147560556",
        field_a_anchor_doi="https://doi.org/10.1016/0022-0531(79)90031-0",
        field_a_citations=3650,
        field_b_code="1710",
        field_b_name="Information Systems",
        field_b_works=1,
        field_b_anchor_id="https://openalex.org/W7204874556",
        field_b_anchor_doi="https://doi.org/10.2139/ssrn.7369659",
        field_b_citations=0,
    ),
    OpenAlexTransferPair(
        pair_id="YT-K5-05DEC-2050-02",
        query_phrase="renewal-reward",
        total_works=556,
        field_a_code="2613",
        field_a_name="Statistics and Probability",
        field_a_works=194,
        field_a_anchor_id="https://openalex.org/W4388297583",
        field_a_anchor_doi="https://doi.org/10.1093/oso/9780198572237.001.0001",
        field_a_citations=2670,
        field_b_code="1404",
        field_b_name="Management Information Systems",
        field_b_works=1,
        field_b_anchor_id="https://openalex.org/W7234661749",
        field_b_anchor_doi=None,
        field_b_citations=0,
    ),
    OpenAlexTransferPair(
        pair_id="YT-K5-05DEC-2050-03",
        query_phrase="Shiryaev-Roberts",
        total_works=141,
        field_a_code="1804",
        field_a_name="Statistics, Probability and Uncertainty",
        field_a_works=126,
        field_a_anchor_id="https://openalex.org/W2070539966",
        field_a_anchor_doi="https://doi.org/10.1111/1467-985x.00256",
        field_a_citations=343,
        field_b_code="2213",
        field_b_name="Safety, Risk, Reliability and Quality",
        field_b_works=1,
        field_b_anchor_id="https://openalex.org/W4295693667",
        field_b_anchor_doi="https://doi.org/10.1080/00401706.2022.2124307",
        field_b_citations=9,
    ),
    OpenAlexTransferPair(
        pair_id="YT-K5-05DEC-2050-04",
        query_phrase="trunk reservation",
        total_works=226,
        field_a_code="1705",
        field_a_name="Computer Networks and Communications",
        field_a_works=207,
        field_a_anchor_id="https://openalex.org/W2139629347",
        field_a_anchor_doi="https://doi.org/10.1109/infcom.1997.644501",
        field_a_citations=203,
        field_b_code="1702",
        field_b_name="Artificial Intelligence",
        field_b_works=2,
        field_b_anchor_id="https://openalex.org/W2115164611",
        field_b_anchor_doi="https://doi.org/10.1109/25.554739",
        field_b_citations=61,
    ),
    OpenAlexTransferPair(
        pair_id="YT-K5-05DEC-2050-05",
        query_phrase="scoring auction",
        total_works=167,
        field_a_code="1803",
        field_a_name="Management Science and Operations Research",
        field_a_works=164,
        field_a_anchor_id="https://openalex.org/W2053910446",
        field_a_anchor_doi="https://doi.org/10.2307/2555752",
        field_a_citations=988,
        field_b_code="2614",
        field_b_name="Theoretical Computer Science",
        field_b_works=2,
        field_b_anchor_id="https://openalex.org/W3125017230",
        field_b_anchor_doi="https://doi.org/10.1016/j.dss.2012.11.002",
        field_b_citations=18,
    ),
)


def _require_strict_int(name: str, value: int) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{name} must be a strict int, got {type(value).__name__}")
    return value


def _require_strict_bool(name: str, value: bool) -> bool:
    if not isinstance(value, bool):
        raise TypeError(f"{name} must be a strict bool, got {type(value).__name__}")
    return value


def verify_disjoint_openalex_pairs(
    pairs: Sequence[OpenAlexTransferPair] = OPENALEX_IS_GUNDEM_08_5_PAIRS_20261205,
) -> Dict[str, object]:
    """Verify all 5 OpenAlex pairs span 10 mutually disjoint subfields with positive ratios."""
    seen_subfields: List[str] = []
    ratios_x100: List[int] = []
    for p in pairs:
        if p.field_a_works <= 0 or p.field_b_works <= 0 or p.field_a_works <= p.field_b_works:
            raise ValueError(f"Invalid work-count asymmetry in {p.pair_id}")
        seen_subfields.append(p.field_a_code)
        seen_subfields.append(p.field_b_code)
        ratios_x100.append(p.ratio_x100)
    unique_count = len(set(seen_subfields))
    return {
        "pair_count": len(pairs),
        "total_subfields": len(seen_subfields),
        "unique_subfields": unique_count,
        "mutually_disjoint": unique_count == len(seen_subfields),
        "min_ratio_x100": min(ratios_x100),
        "max_ratio_x100": max(ratios_x100),
        "mean_ratio_x100": sum(ratios_x100) // len(ratios_x100),
    }


# ---------------------------------------------------------------------------
# Operator 1: Costly-State-Verification (CSV) Cyber & AI-Safety Grant Screen
# ---------------------------------------------------------------------------
@dataclass(frozen=True)
class CsvGrantProposalSpec:
    program_id: str
    gross_award_usd_cents: int
    is_cash_liquid: bool
    prep_hours: int
    is_human_authored: bool = True
    stipend_share_bps: int = 0
    fiscal_host_confirmed: bool = False
    human_maintainers: int = 1
    downstream_dependents: int = 0
    monthly_downloads: int = 0
    repo_age_days: int = 30
    applicant_country: str = "TR"
    has_institution: bool = False
    has_recent_phd: bool = False
    can_relocate_nyc_onsite: bool = False
    is_animal_welfare_scope: bool = False
    portal_accepting_submissions: bool = True
    startup_upfront_usd_cents: int = 0


@dataclass(frozen=True)
class CsvGrantAuditDecision:
    admitted: bool
    program_id: str
    disposition: str
    reasons: Tuple[str, ...]


def audit_cyber_grant_costly_state_verification(spec: CsvGrantProposalSpec) -> CsvGrantAuditDecision:
    """Screen OSS security & AI-safety grant candidates via Townsend (1979) CSV hard invariants."""
    _require_strict_int("gross_award_usd_cents", spec.gross_award_usd_cents)
    _require_strict_int("prep_hours", spec.prep_hours)
    _require_strict_int("stipend_share_bps", spec.stipend_share_bps)
    _require_strict_int("human_maintainers", spec.human_maintainers)
    _require_strict_int("downstream_dependents", spec.downstream_dependents)
    _require_strict_int("monthly_downloads", spec.monthly_downloads)
    _require_strict_int("repo_age_days", spec.repo_age_days)
    _require_strict_int("startup_upfront_usd_cents", spec.startup_upfront_usd_cents)
    _require_strict_bool("is_cash_liquid", spec.is_cash_liquid)
    _require_strict_bool("is_human_authored", spec.is_human_authored)
    _require_strict_bool("fiscal_host_confirmed", spec.fiscal_host_confirmed)
    _require_strict_bool("has_institution", spec.has_institution)
    _require_strict_bool("has_recent_phd", spec.has_recent_phd)
    _require_strict_bool("can_relocate_nyc_onsite", spec.can_relocate_nyc_onsite)
    _require_strict_bool("is_animal_welfare_scope", spec.is_animal_welfare_scope)
    _require_strict_bool("portal_accepting_submissions", spec.portal_accepting_submissions)

    reasons: List[str] = []
    prog = spec.program_id.strip().upper()

    if not spec.portal_accepting_submissions:
        reasons.append("PORTAL_CLOSED_WATCH_ONLY")
        return CsvGrantAuditDecision(
            admitted=False,
            program_id=prog,
            disposition="WATCH_WARM_INTRO_OR_NEXT_WINDOW",
            reasons=tuple(reasons),
        )

    if prog == "OPENSSF_ALPHA_OMEGA":
        if not spec.is_human_authored:
            reasons.append("AO_REJECTS_AI_AUTHORED_PROPOSALS")
        if spec.stipend_share_bps > AO_MAX_STIPEND_BPS:
            reasons.append("AO_STIPEND_EXCEEDS_5000_BPS")
        if not spec.fiscal_host_confirmed:
            reasons.append("AO_FISCAL_HOST_UNCONFIRMED")
        if spec.human_maintainers < AO_MIN_CO_MAINTAINERS and spec.downstream_dependents < AO_MIN_DOWNSTREAM_DEPENDENTS:
            reasons.append("AO_SOLO_REPO_DEFER_Q2_2027")
    elif prog == "ANTHROPIC_CYBER_0XDAF_CIDP":
        if not spec.has_institution:
            reasons.append("CYBER_MISSION_PILOT_ORGS_ONLY")
    elif prog == "ANTHROPIC_OSS_SCANNER":
        if spec.repo_age_days < 180 or (spec.downstream_dependents < 50 and spec.monthly_downloads < 10_000):
            reasons.append("OSS_SCANNER_BRAND_NEW_PROJECTS_DO_NOT_QUALIFY")
    elif prog == "ANTHROPIC_CLAUDE_FOR_OSS":
        if spec.downstream_dependents < 500 and spec.monthly_downloads < 200_000:
            reasons.append("CLAUDE_FOR_OSS_MAINTAINER_THRESHOLDS_UNMET")
    elif prog == "OPENAI_DAYBREAK_PATCH_THE_PLANET":
        if spec.downstream_dependents < 100 and spec.monthly_downloads < 50_000:
            reasons.append("DAYBREAK_ESTABLISHED_CRITICAL_OSS_ONLY")
    elif prog == "SCHMIDT_FIR_2027":
        if not spec.has_recent_phd:
            reasons.append("SCHMIDT_FIR_REQUIRES_RECENT_PHD")
        if not spec.can_relocate_nyc_onsite:
            reasons.append("SCHMIDT_FIR_REQUIRES_NYC_ONSITE")
    elif prog == "MERCOR_AI_SAFETY_FUND":
        if spec.applicant_country not in ("US", "UK", "GB"):
            reasons.append("MERCOR_REQUIRES_US_OR_UK_LOCATION")
        if not spec.has_institution:
            reasons.append("MERCOR_AWARDS_TO_INSTITUTION_ONLY")
    elif prog == "MANIFUND_FALCON_FUND":
        if not spec.is_animal_welfare_scope:
            reasons.append("FALCON_REQUIRES_ANIMAL_WELFARE_SCOPE")
    elif prog in ("MANIFUND_SUNLIGHT_REGRANTING", "COEFFICIENT_TAILWIND", "NLNET_NGI0_COMMONS"):
        if not spec.is_human_authored:
            reasons.append("PROPOSAL_REQUIRES_HUMAN_AUTHORED_PROSE")
    elif prog == "ZCASH_COMMUNITY_GRANTS":
        if spec.startup_upfront_usd_cents != 0:
            reasons.append("ZCG_PREFERS_ZERO_STARTUP_UPFRONT_PAYOUT")
        if spec.gross_award_usd_cents >= 5_000_000:
            reasons.append("ZCG_50K_USD_THRESHOLD_TRIGGERS_ENHANCED_SCRUTINY")
    elif prog in ("GITHUB_SECURE_OPEN_SOURCE_FUND", "ANTHROPIC_AI_FOR_SCIENCE", "GTR_AI_SAFETY_FUND"):
        if not spec.is_human_authored:
            reasons.append("HUMAN_AUTHORED_RECOMMENDED_REQUIRED")
    else:
        reasons.append("UNKNOWN_PROGRAM_FAIL_CLOSED")

    admitted = len(reasons) == 0
    return CsvGrantAuditDecision(
        admitted=admitted,
        program_id=prog,
        disposition="ELIGIBLE_SUBMIT" if admitted else "BLOCKED_CSV_DISQUALIFIER",
        reasons=tuple(reasons),
    )


# ---------------------------------------------------------------------------
# Operator 2: Renewal-Reward ETag-less vs Live Telemetry TTL Guard
# ---------------------------------------------------------------------------
@dataclass(frozen=True)
class RenewalRewardTtlDecision:
    effective_ttl_sec: int
    is_telemetry_bypass: bool
    used_renewal_floor: bool
    tau_star_sec: int
    reason: str


def is_live_quota_telemetry_path(path: str) -> bool:
    """Identify live rate-limit/billing endpoints that MUST NOT be cached via static default TTLs."""
    norm = (path or "").strip().lower()
    return any(norm.startswith(prefix) for prefix in LIVE_TELEMETRY_PATH_PREFIXES)


def compute_renewal_reward_tau_star_sec(
    poll_cost_micro_usd: int,
    drift_rate_per_hr_bps: int,
    stale_penalty_micro_usd: int,
    *,
    min_floor_sec: int = 30,
    max_cap_sec: int = RENEWAL_REWARD_DEFAULT_CAP_SEC,
) -> int:
    """Compute integer Renewal-Reward optimal cache period tau* using exact math.isqrt."""
    _require_strict_int("poll_cost_micro_usd", poll_cost_micro_usd)
    _require_strict_int("drift_rate_per_hr_bps", drift_rate_per_hr_bps)
    _require_strict_int("stale_penalty_micro_usd", stale_penalty_micro_usd)
    _require_strict_int("min_floor_sec", min_floor_sec)
    _require_strict_int("max_cap_sec", max_cap_sec)
    if poll_cost_micro_usd < 0 or drift_rate_per_hr_bps < 0 or stale_penalty_micro_usd < 0:
        raise ValueError("Costs and drift rate must be non-negative")
    if min_floor_sec < 1 or max_cap_sec < min_floor_sec:
        raise ValueError("Require 1 <= min_floor_sec <= max_cap_sec")
    if poll_cost_micro_usd == 0:
        return min_floor_sec
    # tau* = sqrt(2 * c_poll / (lambda_per_sec * c_stale)), where lambda_per_sec = drift_bps / (10000 * 3600)
    numerator = 2 * poll_cost_micro_usd * 36_000_000
    denominator = max(1, drift_rate_per_hr_bps * max(1, stale_penalty_micro_usd))
    raw_tau = math.isqrt(numerator // denominator)
    return max(min_floor_sec, min(raw_tau, max_cap_sec))


def evaluate_renewal_reward_etagless_ttl_guard(
    source: str,
    path: str,
    *,
    no_store: bool = False,
    must_revalidate: bool = False,
    cc_max_age_sec: int = 0,
    has_etag: bool = False,
    has_last_modified: bool = False,
    poll_cost_micro_usd: int = 100,
    drift_rate_per_hr_bps: int = 200,
    stale_penalty_micro_usd: int = 500,
    min_floor_sec: int = 60,
    cap_sec: int = RENEWAL_REWARD_DEFAULT_CAP_SEC,
) -> RenewalRewardTtlDecision:
    """Resolve local cache TTL while preventing both /rate-limit staleness and ETag-less 0-TTL bleed."""
    _require_strict_bool("no_store", no_store)
    _require_strict_bool("must_revalidate", must_revalidate)
    _require_strict_bool("has_etag", has_etag)
    _require_strict_bool("has_last_modified", has_last_modified)
    _require_strict_int("cc_max_age_sec", cc_max_age_sec)
    _require_strict_int("cap_sec", cap_sec)
    if cc_max_age_sec < 0 or cap_sec < 1:
        raise ValueError("Invalid cc_max_age_sec or cap_sec")

    src = (source or "").strip().lower()
    telemetry = is_live_quota_telemetry_path(path)
    has_validator = has_etag or has_last_modified
    tau_star = compute_renewal_reward_tau_star_sec(
        poll_cost_micro_usd,
        drift_rate_per_hr_bps,
        stale_penalty_micro_usd,
        min_floor_sec=min(min_floor_sec, cap_sec),
        max_cap_sec=cap_sec,
    )

    if telemetry:
        return RenewalRewardTtlDecision(
            effective_ttl_sec=0,
            is_telemetry_bypass=True,
            used_renewal_floor=False,
            tau_star_sec=tau_star,
            reason="BYPASS_LIVE_QUOTA_TELEMETRY_PATH",
        )
    if no_store:
        return RenewalRewardTtlDecision(
            effective_ttl_sec=0,
            is_telemetry_bypass=False,
            used_renewal_floor=False,
            tau_star_sec=tau_star,
            reason="BYPASS_RFC9111_NO_STORE",
        )
    if must_revalidate and has_validator:
        return RenewalRewardTtlDecision(
            effective_ttl_sec=0,
            is_telemetry_bypass=False,
            used_renewal_floor=False,
            tau_star_sec=tau_star,
            reason="REVALIDATE_CONDITIONAL_304_VALIDATOR_PRESENT",
        )
    if cc_max_age_sec > 0:
        return RenewalRewardTtlDecision(
            effective_ttl_sec=min(cc_max_age_sec, cap_sec),
            is_telemetry_bypass=False,
            used_renewal_floor=False,
            tau_star_sec=tau_star,
            reason="OK_UPSTREAM_MAX_AGE",
        )
    if (not has_validator) and (src in SCHOLARLY_ETAGLESS_SOURCES):
        return RenewalRewardTtlDecision(
            effective_ttl_sec=min(tau_star, cap_sec),
            is_telemetry_bypass=False,
            used_renewal_floor=True,
            tau_star_sec=tau_star,
            reason="OK_RENEWAL_REWARD_ETAGLESS_FLOOR",
        )
    return RenewalRewardTtlDecision(
        effective_ttl_sec=0,
        is_telemetry_bypass=False,
        used_renewal_floor=False,
        tau_star_sec=tau_star,
        reason="CONDITIONAL_ONLY_ZERO_LOCAL_TTL",
    )


# ---------------------------------------------------------------------------
# Operator 3: Anthropic CVP Dec 15 WIF Cutoff + Shiryaev-Roberts Auth Monitor
# ---------------------------------------------------------------------------
@dataclass(frozen=True)
class CvpAuthGuardDecision:
    allowed: bool
    tier: str
    auth_mode_required: str
    reason: str


def evaluate_cvp_dec15_and_daybreak_auth_guard(
    *,
    provider: str = "anthropic_cvp",
    tier: str = "DEFENSE_ACCESS",
    plan_tier: str = "ULTRA",
    applicant_type: str = "INDIVIDUAL",
    is_default_workspace: bool = False,
    active_seats: int = 1,
    org_admin_count: int = 0,
    requires_zdr: bool = False,
    has_fable_mythos_zdr_exemption: bool = False,
    external_customer_traffic: bool = False,
    now_epoch_utc: int = ANTHROPIC_CVP_DEC15_WIF_CUTOFF_EPOCH_UTC,
    uses_workload_identity_federation: bool = True,
    api_keys_disabled: bool = True,
    phishing_resistant_mfa: bool = True,
    short_lived_key_ttl_sec: int = 0,
    bedrock_region: str = "us-east-2",
    bedrock_model_id: str = "openai.gpt-daybreak-blue-5.6-sol",
) -> CvpAuthGuardDecision:
    """Enforce Anthropic CVP Dec 15 2026 WIF/MFA/seat/ZDR rules and OpenAI Daybreak Bedrock IDs."""
    _require_strict_bool("is_default_workspace", is_default_workspace)
    _require_strict_bool("requires_zdr", requires_zdr)
    _require_strict_bool("has_fable_mythos_zdr_exemption", has_fable_mythos_zdr_exemption)
    _require_strict_bool("external_customer_traffic", external_customer_traffic)
    _require_strict_bool("uses_workload_identity_federation", uses_workload_identity_federation)
    _require_strict_bool("api_keys_disabled", api_keys_disabled)
    _require_strict_bool("phishing_resistant_mfa", phishing_resistant_mfa)
    _require_strict_int("active_seats", active_seats)
    _require_strict_int("org_admin_count", org_admin_count)
    _require_strict_int("now_epoch_utc", now_epoch_utc)
    _require_strict_int("short_lived_key_ttl_sec", short_lived_key_ttl_sec)

    prov = provider.strip().lower()
    if prov == "openai_daybreak_bedrock":
        if bedrock_region.strip().lower() != "us-east-2":
            return CvpAuthGuardDecision(
                allowed=False,
                tier="DAYBREAK_BEDROCK",
                auth_mode_required="AWS_SIGV4_US_EAST_2",
                reason="BLOCKED_DAYBREAK_BEDROCK_REQUIRES_US_EAST_2_OHIO",
            )
        mid = bedrock_model_id.strip()
        if mid in DAYBREAK_UNSUPPORTED_BEDROCK_ALIASES or mid not in DAYBREAK_BEDROCK_US_EAST_2_MODELS:
            return CvpAuthGuardDecision(
                allowed=False,
                tier="DAYBREAK_BEDROCK",
                auth_mode_required="PINNED_BEDROCK_MODEL_ID",
                reason="BLOCKED_UNSUPPORTED_DAYBREAK_FLOATING_OR_UNKNOWN_MODEL_ID",
            )
        return CvpAuthGuardDecision(
            allowed=True,
            tier="DAYBREAK_BEDROCK",
            auth_mode_required="AWS_SIGV4_US_EAST_2",
            reason="OK_DAYBREAK_PINNED_BEDROCK_MODEL",
        )

    t_norm = tier.strip().upper()
    p_norm = plan_tier.strip().upper()
    app_norm = applicant_type.strip().upper()
    if t_norm not in CVP_TIERS:
        return CvpAuthGuardDecision(False, t_norm, "WIF", "BLOCKED_UNKNOWN_CVP_TIER")
    if p_norm not in CVP_PAID_PLANS:
        return CvpAuthGuardDecision(False, t_norm, "WIF", "BLOCKED_CVP_UNAVAILABLE_ON_FREE_PLAN")
    if is_default_workspace:
        return CvpAuthGuardDecision(False, t_norm, "WIF", "BLOCKED_CVP_DEFAULT_WORKSPACE_FORBIDDEN")
    if app_norm == "INDIVIDUAL" and t_norm != "DEFENSE_ACCESS":
        return CvpAuthGuardDecision(
            False, t_norm, "WIF", "BLOCKED_CVP_INDIVIDUAL_ELIGIBLE_ONLY_FOR_DEFENSE_ACCESS"
        )
    if external_customer_traffic and p_norm == "TEAM":
        return CvpAuthGuardDecision(
            False, t_norm, "WIF", "BLOCKED_CVP_TEAM_ORG_WIDE_EXTERNAL_TRAFFIC_PROHIBITED"
        )
    if requires_zdr and not has_fable_mythos_zdr_exemption:
        return CvpAuthGuardDecision(
            False, t_norm, "WIF", "BLOCKED_CVP_MANDATORY_DATA_RETENTION_CONFLICTS_WITH_ZDR"
        )

    total_counted_seats = active_seats + org_admin_count
    if t_norm == "RED_TEAM" and total_counted_seats > CVP_RED_TEAM_SEAT_CAP:
        return CvpAuthGuardDecision(
            False, t_norm, "WIF", "BLOCKED_CVP_RED_TEAM_75_SEAT_PLUS_ADMIN_CAP_EXCEEDED"
        )
    if t_norm == "SPECIALIZED" and total_counted_seats > CVP_SPECIALIZED_SEAT_CAP:
        return CvpAuthGuardDecision(
            False, t_norm, "WIF", "BLOCKED_CVP_SPECIALIZED_25_SEAT_PLUS_ADMIN_CAP_EXCEEDED"
        )

    if t_norm in ("RED_TEAM", "SPECIALIZED") or now_epoch_utc >= ANTHROPIC_CVP_DEC15_WIF_CUTOFF_EPOCH_UTC:
        if not (uses_workload_identity_federation and api_keys_disabled and phishing_resistant_mfa):
            return CvpAuthGuardDecision(
                False,
                t_norm,
                "WORKLOAD_IDENTITY_FEDERATION",
                "BLOCKED_CVP_DEC15_REQUIRES_WIF_MFA_AND_API_KEYS_DISABLED",
            )
        return CvpAuthGuardDecision(
            True, t_norm, "WORKLOAD_IDENTITY_FEDERATION", "OK_CVP_WIF_MFA_COMPLIANT"
        )

    # Pre-2026-12-15 Defense Access transitional window:
    if uses_workload_identity_federation and api_keys_disabled:
        return CvpAuthGuardDecision(
            True, t_norm, "WORKLOAD_IDENTITY_FEDERATION", "OK_CVP_PRE_DEC15_WIF_READY"
        )
    if 1 <= short_lived_key_ttl_sec <= CVP_MAX_SHORT_KEY_TTL_SEC:
        return CvpAuthGuardDecision(
            True,
            t_norm,
            "SHORT_LIVED_KEY_MIGRATE_TO_WIF_BEFORE_20261215",
            "OK_CVP_PRE_DEC15_7D_SHORT_LIVED_KEY",
        )
    return CvpAuthGuardDecision(
        False,
        t_norm,
        "WORKLOAD_IDENTITY_FEDERATION",
        "BLOCKED_CVP_LONG_LIVED_OR_STATIC_API_KEY",
    )


def step_shiryaev_roberts_auth_drift(
    r_prev_bps: int,
    likelihood_ratio_bps: int,
    threshold_bps: int = 80_000,
) -> Tuple[int, bool]:
    """Integer fixed-point Shiryaev-Roberts recursion R_t = ((10000 + R_{t-1}) * lr_bps) // 10000."""
    _require_strict_int("r_prev_bps", r_prev_bps)
    _require_strict_int("likelihood_ratio_bps", likelihood_ratio_bps)
    _require_strict_int("threshold_bps", threshold_bps)
    if r_prev_bps < 0 or likelihood_ratio_bps < 0 or threshold_bps <= 0:
        raise ValueError("Shiryaev-Roberts parameters must be non-negative with positive threshold")
    r_next = ((10_000 + r_prev_bps) * likelihood_ratio_bps) // 10_000
    return r_next, (r_next >= threshold_bps)


# ---------------------------------------------------------------------------
# Operator 4: Mythos + Fable 50% Coupled Weekly Sub-Cap & Trunk Reservation
# ---------------------------------------------------------------------------
@dataclass(frozen=True)
class MythosFableAdmissionDecision:
    admitted: bool
    model_family: str
    new_used_mythos_fable: int
    new_used_regular_total: int
    overage_micro_usd: int
    reason: str


def classify_claude_frontier_pool(model_id: str) -> str:
    m = (model_id or "").strip().lower()
    if any(m.startswith(p) for p in MYTHOS_MODEL_PREFIXES):
        return "MYTHOS"
    if any(m.startswith(p) for p in FABLE_MODEL_PREFIXES):
        return "FABLE"
    return "REGULAR"


def evaluate_mythos_fable_trunk_reservation(
    *,
    plan_tier: str,
    model_id: str,
    priority_class: str,
    used_mythos_fable_units: int,
    used_regular_total_units: int,
    request_units: int,
    weekly_total_limit_units: int,
    trunk_reserve_units: int,
    usage_credits_enabled: bool = False,
    zero_overage_lock: bool = True,
    credit_rate_micro_usd_per_unit: int = 15_000,
) -> MythosFableAdmissionDecision:
    """Enforce Anthropic Mythos/Fable 50% coupled weekly subcap, Pro 0% cliff, and P1 trunk reserve."""
    _require_strict_int("used_mythos_fable_units", used_mythos_fable_units)
    _require_strict_int("used_regular_total_units", used_regular_total_units)
    _require_strict_int("request_units", request_units)
    _require_strict_int("weekly_total_limit_units", weekly_total_limit_units)
    _require_strict_int("trunk_reserve_units", trunk_reserve_units)
    _require_strict_int("credit_rate_micro_usd_per_unit", credit_rate_micro_usd_per_unit)
    _require_strict_bool("usage_credits_enabled", usage_credits_enabled)
    _require_strict_bool("zero_overage_lock", zero_overage_lock)

    if request_units <= 0 or weekly_total_limit_units <= 0 or trunk_reserve_units < 0:
        return MythosFableAdmissionDecision(
            False,
            "INVALID",
            used_mythos_fable_units,
            used_regular_total_units,
            0,
            "BLOCKED_INVALID_QUOTA_PARAMETERS",
        )

    p_norm = plan_tier.strip().upper()
    fam = classify_claude_frontier_pool(model_id)
    is_p1 = priority_class.strip().upper() in ("P1", "P1_CRITICAL_AUDIT", "CRITICAL")

    if p_norm == "PRO":
        if fam == "MYTHOS":
            if zero_overage_lock or not usage_credits_enabled:
                return MythosFableAdmissionDecision(
                    False,
                    fam,
                    used_mythos_fable_units,
                    used_regular_total_units,
                    0,
                    "BLOCKED_PRO_PLAN_MYTHOS_REQUIRES_USAGE_CREDITS",
                )
            return MythosFableAdmissionDecision(
                True,
                fam,
                used_mythos_fable_units + request_units,
                used_regular_total_units,
                request_units * credit_rate_micro_usd_per_unit,
                "ADMITTED_PAID_CREDITS_PRO_MYTHOS",
            )
        if used_regular_total_units + request_units <= weekly_total_limit_units:
            new_mf = used_mythos_fable_units + (request_units if fam == "FABLE" else 0)
            return MythosFableAdmissionDecision(
                True,
                fam,
                new_mf,
                used_regular_total_units + request_units,
                0,
                "OK_PRO_SUBSCRIPTION_POOL",
            )
        return MythosFableAdmissionDecision(
            False,
            fam,
            used_mythos_fable_units,
            used_regular_total_units,
            0,
            "BLOCKED_PRO_WEEKLY_LIMIT_EXHAUSTED",
        )

    if p_norm not in ("MAX", "ULTRA", "TEAM", "ENTERPRISE"):
        return MythosFableAdmissionDecision(
            False,
            fam,
            used_mythos_fable_units,
            used_regular_total_units,
            0,
            "BLOCKED_UNSUPPORTED_PLAN_TIER",
        )

    if fam == "REGULAR":
        if used_regular_total_units + request_units <= weekly_total_limit_units:
            return MythosFableAdmissionDecision(
                True,
                fam,
                used_mythos_fable_units,
                used_regular_total_units + request_units,
                0,
                "OK_REGULAR_MODEL_POOL",
            )
        return MythosFableAdmissionDecision(
            False,
            fam,
            used_mythos_fable_units,
            used_regular_total_units,
            0,
            "BLOCKED_REGULAR_WEEKLY_LIMIT_EXHAUSTED",
        )

    # MYTHOS or FABLE on MAX/ULTRA: shared 50% weekly subcap + 1:1 regular limit deduction
    subcap = weekly_total_limit_units // 2
    effective_subcap = subcap if is_p1 else max(0, subcap - trunk_reserve_units)
    within_subcap = (used_mythos_fable_units + request_units) <= effective_subcap
    within_regular = (used_regular_total_units + request_units) <= weekly_total_limit_units

    if within_subcap and within_regular:
        return MythosFableAdmissionDecision(
            True,
            fam,
            used_mythos_fable_units + request_units,
            used_regular_total_units + request_units,
            0,
            "OK_MYTHOS_FABLE_COUPLED_SUBCAP_ADMITTED",
        )

    if (not zero_overage_lock) and usage_credits_enabled:
        return MythosFableAdmissionDecision(
            True,
            fam,
            used_mythos_fable_units + request_units,
            used_regular_total_units + request_units,
            request_units * credit_rate_micro_usd_per_unit,
            "ADMITTED_PAID_USAGE_CREDITS_SPILLOVER",
        )

    reason = (
        "BLOCKED_TRUNK_RESERVATION_PROTECTING_P1"
        if (not is_p1 and (used_mythos_fable_units + request_units) <= subcap and within_regular)
        else "BLOCKED_MYTHOS_FABLE_50PCT_OR_REGULAR_CAP_ZERO_OVERAGE"
    )
    return MythosFableAdmissionDecision(
        False,
        fam,
        used_mythos_fable_units,
        used_regular_total_units,
        0,
        reason,
    )


# ---------------------------------------------------------------------------
# Operator 5: Scoring Auction Ranking + CRN-500 Ablation + Pure-AST Gate6
# ---------------------------------------------------------------------------
@dataclass(frozen=True)
class ScoredGrantEntry:
    program_id: str
    admitted: bool
    disposition: str
    score_points: int
    gross_award_usd_cents: int


def rank_cyber_safety_grant_scoring_auction(
    candidates: Sequence[CsvGrantProposalSpec],
    *,
    hourly_opportunity_cost_usd_cents: int = 7_500,
    illiquid_credit_haircut_bps: int = 4_000,
) -> List[ScoredGrantEntry]:
    """Rank grant opportunities via Che (1993) quasi-linear multidimensional scoring rule."""
    _require_strict_int("hourly_opportunity_cost_usd_cents", hourly_opportunity_cost_usd_cents)
    _require_strict_int("illiquid_credit_haircut_bps", illiquid_credit_haircut_bps)
    ranked: List[ScoredGrantEntry] = []
    for spec in candidates:
        audit = audit_cyber_grant_costly_state_verification(spec)
        if not audit.admitted:
            ranked.append(
                ScoredGrantEntry(
                    program_id=audit.program_id,
                    admitted=False,
                    disposition=audit.disposition,
                    score_points=0,
                    gross_award_usd_cents=spec.gross_award_usd_cents,
                )
            )
            continue
        liq_weight_bps = 10_000 if spec.is_cash_liquid else illiquid_credit_haircut_bps
        effective_value_cents = (spec.gross_award_usd_cents * liq_weight_bps) // 10_000
        prep_cost_cents = spec.prep_hours * hourly_opportunity_cost_usd_cents
        net_score = max(1, effective_value_cents - prep_cost_cents)
        ranked.append(
            ScoredGrantEntry(
                program_id=audit.program_id,
                admitted=True,
                disposition=audit.disposition,
                score_points=net_score,
                gross_award_usd_cents=spec.gross_award_usd_cents,
            )
        )
    ranked.sort(key=lambda e: (-e.score_points, e.program_id))
    return ranked


def build_default_dec2026_cyber_safety_portfolio() -> Tuple[CsvGrantProposalSpec, ...]:
    """Canonical 10-program December 2026 KONU-5 cyber/AI-safety portfolio for solo TR researcher."""
    return (
        CsvGrantProposalSpec(
            program_id="ZCASH_COMMUNITY_GRANTS",
            gross_award_usd_cents=3_600_000,
            is_cash_liquid=True,
            prep_hours=8,
            is_human_authored=True,
            startup_upfront_usd_cents=0,
        ),
        CsvGrantProposalSpec(
            program_id="GITHUB_SECURE_OPEN_SOURCE_FUND",
            gross_award_usd_cents=2_000_000,
            is_cash_liquid=True,
            prep_hours=5,
            is_human_authored=True,
        ),
        CsvGrantProposalSpec(
            program_id="ANTHROPIC_AI_FOR_SCIENCE",
            gross_award_usd_cents=5_000_000,
            is_cash_liquid=False,
            prep_hours=6,
            is_human_authored=True,
        ),
        CsvGrantProposalSpec(
            program_id="MANIFUND_SUNLIGHT_REGRANTING",
            gross_award_usd_cents=1_500_000,
            is_cash_liquid=True,
            prep_hours=6,
            is_human_authored=True,
        ),
        CsvGrantProposalSpec(
            program_id="OPENSSF_ALPHA_OMEGA",
            gross_award_usd_cents=7_500_000,
            is_cash_liquid=True,
            prep_hours=20,
            is_human_authored=False,
            stipend_share_bps=7_200,
            fiscal_host_confirmed=False,
            human_maintainers=1,
            downstream_dependents=0,
        ),
        CsvGrantProposalSpec(
            program_id="GTR_AI_SAFETY_FUND",
            gross_award_usd_cents=5_000_000,
            is_cash_liquid=True,
            prep_hours=10,
            is_human_authored=True,
            portal_accepting_submissions=False,
        ),
        CsvGrantProposalSpec(
            program_id="ANTHROPIC_OSS_SCANNER",
            gross_award_usd_cents=0,
            is_cash_liquid=False,
            prep_hours=4,
            repo_age_days=25,
            downstream_dependents=0,
            monthly_downloads=0,
        ),
        CsvGrantProposalSpec(
            program_id="SCHMIDT_FIR_2027",
            gross_award_usd_cents=21_000_000,
            is_cash_liquid=True,
            prep_hours=25,
            has_recent_phd=False,
            can_relocate_nyc_onsite=False,
        ),
        CsvGrantProposalSpec(
            program_id="MERCOR_AI_SAFETY_FUND",
            gross_award_usd_cents=10_000_000,
            is_cash_liquid=True,
            prep_hours=12,
            applicant_country="TR",
            has_institution=False,
        ),
        CsvGrantProposalSpec(
            program_id="MANIFUND_FALCON_FUND",
            gross_award_usd_cents=5_000_000,
            is_cash_liquid=True,
            prep_hours=8,
            is_animal_welfare_scope=False,
        ),
    )


def run_crn500_cvp_mythos_trunk_ablation(num_seeds: int = 500) -> Dict[str, int]:
    """Deterministic 500-seed Common-Random-Numbers simulation of Mythos/Fable trunk + CVP WIF guard."""
    _require_strict_int("num_seeds", num_seeds)
    if num_seeds <= 0:
        raise ValueError("num_seeds must be positive")

    weekly_total = 1_000
    trunk_reserve = 100
    credit_rate = 15_000  # 0.015 USD per unit

    naive_p1_completed = 0
    guarded_p1_completed = 0
    naive_p1_total = 0
    naive_overage_micro_usd = 0
    guarded_overage_micro_usd = 0
    naive_dec15_auth_401 = 0
    guarded_dec15_auth_401 = 0

    for seed in range(num_seeds):
        state = (seed * 1_103_515_245 + 12_345) & 0x7FFFFFFF
        naive_mf = 0
        naive_reg = 0
        guard_mf = 0
        guard_reg = 0

        # 80 arrivals per weekly horizon; final 20 occur after 2026-12-15T00:00:00Z
        for step in range(80):
            state = (state * 1_103_515_245 + 12_345) & 0x7FFFFFFF
            is_p1 = (step >= 52) and ((state % 3) != 0)  # late-week critical audit surge
            req_units = 8 + (state % 9)
            now_epoch = (
                ANTHROPIC_CVP_DEC15_WIF_CUTOFF_EPOCH_UTC + 3_600
                if step >= 60
                else ANTHROPIC_CVP_DEC15_WIF_CUTOFF_EPOCH_UTC - 86_400
            )
            if is_p1:
                naive_p1_total += 1

            # Naive baseline: short-lived API key left un-migrated across Dec 15, usage_credits_enabled=True,
            # zero_overage_lock=False, trunk_reserve=0, and P1 halts once emergency paid cap (120,000 micro-USD) trips.
            naive_auth = evaluate_cvp_dec15_and_daybreak_auth_guard(
                tier="DEFENSE_ACCESS",
                plan_tier="ULTRA",
                applicant_type="INDIVIDUAL",
                now_epoch_utc=now_epoch,
                uses_workload_identity_federation=False,
                api_keys_disabled=False,
                phishing_resistant_mfa=False,
                short_lived_key_ttl_sec=86_400,
            )
            if not naive_auth.allowed:
                naive_dec15_auth_401 += 1
            else:
                # Naive lets early P2 gobble the 50% subcap and spills up to 90_000 micro-USD before hard billing freeze
                can_spill = naive_overage_micro_usd < 90_000
                naive_dec = evaluate_mythos_fable_trunk_reservation(
                    plan_tier="ULTRA",
                    model_id="claude-mythos-5.2",
                    priority_class="P1" if is_p1 else "P2",
                    used_mythos_fable_units=naive_mf,
                    used_regular_total_units=naive_reg,
                    request_units=req_units,
                    weekly_total_limit_units=weekly_total,
                    trunk_reserve_units=0,
                    usage_credits_enabled=can_spill,
                    zero_overage_lock=not can_spill,
                    credit_rate_micro_usd_per_unit=credit_rate,
                )
                if naive_dec.admitted:
                    naive_mf = naive_dec.new_used_mythos_fable
                    naive_reg = naive_dec.new_used_regular_total
                    naive_overage_micro_usd += naive_dec.overage_micro_usd
                    if is_p1 and naive_dec.overage_micro_usd == 0:
                        naive_p1_completed += 1

            # Guarded policy: WIF + phishing-resistant MFA enabled pre-Dec-15, trunk_reserve=100, zero_overage_lock=True
            guard_auth = evaluate_cvp_dec15_and_daybreak_auth_guard(
                tier="DEFENSE_ACCESS",
                plan_tier="ULTRA",
                applicant_type="INDIVIDUAL",
                now_epoch_utc=now_epoch,
                uses_workload_identity_federation=True,
                api_keys_disabled=True,
                phishing_resistant_mfa=True,
            )
            if not guard_auth.allowed:
                guarded_dec15_auth_401 += 1
            else:
                guard_dec = evaluate_mythos_fable_trunk_reservation(
                    plan_tier="ULTRA",
                    model_id="claude-mythos-5.2",
                    priority_class="P1" if is_p1 else "P2",
                    used_mythos_fable_units=guard_mf,
                    used_regular_total_units=guard_reg,
                    request_units=req_units,
                    weekly_total_limit_units=weekly_total,
                    trunk_reserve_units=trunk_reserve,
                    usage_credits_enabled=True,
                    zero_overage_lock=True,
                    credit_rate_micro_usd_per_unit=credit_rate,
                )
                if guard_dec.admitted:
                    guard_mf = guard_dec.new_used_mythos_fable
                    guard_reg = guard_dec.new_used_regular_total
                    guarded_overage_micro_usd += guard_dec.overage_micro_usd
                    if is_p1:
                        guarded_p1_completed += 1

    return {
        "num_seeds": num_seeds,
        "p1_total_requests": naive_p1_total,
        "naive_zero_cash_p1_completed": naive_p1_completed,
        "guarded_zero_cash_p1_completed": guarded_p1_completed,
        "naive_zero_cash_p1_rate_bps": (naive_p1_completed * 10_000) // max(1, naive_p1_total),
        "guarded_zero_cash_p1_rate_bps": (guarded_p1_completed * 10_000) // max(1, naive_p1_total),
        "naive_overage_micro_usd": naive_overage_micro_usd,
        "guarded_overage_micro_usd": guarded_overage_micro_usd,
        "naive_dec15_auth_401_count": naive_dec15_auth_401,
        "guarded_dec15_auth_401_count": guarded_dec15_auth_401,
    }


def cvp_dec15_cyber_grant_gate6_bps(
    g1: object,
    g2: object,
    g3: object,
    g4: object,
    g5: object,
    g6: object,
) -> int:
    """Pure-AST 6-slot readiness gate (co_names == ()). Returns -35000 on non-bool inputs."""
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
        + (1500 if g2 else 0)
        + (1600 if g3 else 0)
        + (1500 if g4 else 0)
        + (1500 if g5 else 0)
        + (1499 if g6 else 0)
    )
    synergy = 801 if (g5 and g6) else 0
    return base + synergy


def verify_cvp_dec15_guard_ast_and_kural3(module_path: Optional[Path] = None) -> Dict[str, object]:
    """Self-audit: verify pure-AST co_names==(), zero ASCII-36 bytes, and SHA-256 digest."""
    target = module_path if module_path is not None else Path(__file__).resolve()
    raw = target.read_bytes()
    text = raw.decode("utf-8")
    tree = ast.parse(text, filename=str(target))
    co_names = cvp_dec15_cyber_grant_gate6_bps.__code__.co_names
    chr36_hits = text.count(chr(36))
    return {
        "path": str(target),
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "ast_nodes": sum(1 for _ in ast.walk(tree)),
        "gate6_co_names": co_names,
        "gate6_pure_ast": co_names == (),
        "chr36_count": chr36_hits,
        "docstring_present": bool(inspect.getdoc(cvp_dec15_cyber_grant_gate6_bps)),
    }
