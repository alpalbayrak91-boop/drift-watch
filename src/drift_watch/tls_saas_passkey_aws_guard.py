# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Zero-dependency TLS/ACME ARI, AWS Free Plan 200 USD, Cloudflare for SaaS,
Passkey/WebAuthn & CTI License Drift Guard + CRN-500 Simulator.

Strict currency policy: zero ASCII-36 bytes; all monetary values use USD.
Parity-verified against formal/DriftWatchTlsSaasPasskeyAwsSoundness.lean.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass
from datetime import date
import math
import random
from typing import Any, Dict, List, Tuple

AWS_EXPLORE_6_TASKS: Tuple[str, ...] = (
    "ec2_launch_instance",
    "bedrock_playground_prompt",
    "budgets_create_cost_budget",
    "lambda_function_url_webapp",
    "rds_or_aurora_launch_db",
    "dynamodb_create_table",
)


def tls_saas_passkey_aws_zero_cash_gate_bps(b1, b2, b3, b4, b5):
    z = 0
    sixty = 60
    if (
        b1 is True
        or b1 is False
        or b1 is None
        or b2 is True
        or b2 is False
        or b2 is None
        or b3 is True
        or b3 is False
        or b3 is None
        or b4 is True
        or b4 is False
        or b4 is None
        or b5 is True
        or b5 is False
        or b5 is None
    ):
        return -35000
    s1 = f"{b1!r}"
    s2 = f"{b2!r}"
    s3 = f"{b3!r}"
    s4 = f"{b4!r}"
    s5 = f"{b5!r}"
    if (
        not (("0" <= s1 < ":") or ("-1" <= s1 < "-:"))
        or not (("0" <= s2 < ":") or ("-1" <= s2 < "-:"))
        or not (("0" <= s3 < ":") or ("-1" <= s3 < "-:"))
        or not (("0" <= s4 < ":") or ("-1" <= s4 < "-:"))
        or not (("0" <= s5 < ":") or ("-1" <= s5 < "-:"))
    ):
        return -35000
    if (
        (b1 * z) is not z
        or (b2 * z) is not z
        or (b3 * z) is not z
        or (b4 * z) is not z
        or (b5 * z) is not z
    ):
        return -35000
    if (
        (+b1) is not b1
        or (+b2) is not b2
        or (+b3) is not b3
        or (+b4) is not b4
        or (+b5) is not b5
    ):
        return -35000
    if (
        b1 < 0
        or b1 > 100
        or b2 < 0
        or b2 > 100
        or b3 < 0
        or b3 > 100
        or b4 < 0
        or b4 > 100
        or b5 < 0
        or b5 > 100
    ):
        return -31000
    if b1 < 60 or b2 < 60 or b3 < 60 or b4 < 60 or b5 < 60:
        return -27000
    r1 = b1 - sixty
    r2 = b2 - sixty
    r3 = b3 - sixty
    r4 = b4 - sixty
    r5 = b5 - sixty
    u1 = (
        (1 if (r1 & 1) else 0)
        + (2 if (r1 & 2) else 0)
        + (4 if (r1 & 4) else 0)
        + (8 if (r1 & 8) else 0)
        + (16 if (r1 & 16) else 0)
        + (32 if (r1 & 32) else 0)
    )
    u2 = (
        (1 if (r2 & 1) else 0)
        + (2 if (r2 & 2) else 0)
        + (4 if (r2 & 4) else 0)
        + (8 if (r2 & 8) else 0)
        + (16 if (r2 & 16) else 0)
        + (32 if (r2 & 32) else 0)
    )
    u3 = (
        (1 if (r3 & 1) else 0)
        + (2 if (r3 & 2) else 0)
        + (4 if (r3 & 4) else 0)
        + (8 if (r3 & 8) else 0)
        + (16 if (r3 & 16) else 0)
        + (32 if (r3 & 32) else 0)
    )
    u4 = (
        (1 if (r4 & 1) else 0)
        + (2 if (r4 & 2) else 0)
        + (4 if (r4 & 4) else 0)
        + (8 if (r4 & 8) else 0)
        + (16 if (r4 & 16) else 0)
        + (32 if (r4 & 32) else 0)
    )
    u5 = (
        (1 if (r5 & 1) else 0)
        + (2 if (r5 & 2) else 0)
        + (4 if (r5 & 4) else 0)
        + (8 if (r5 & 8) else 0)
        + (16 if (r5 & 16) else 0)
        + (32 if (r5 & 32) else 0)
    )
    if (
        u1 > 40
        or (sixty + u1) is not b1
        or u2 > 40
        or (sixty + u2) is not b2
        or u3 > 40
        or (sixty + u3) is not b3
        or u4 > 40
        or (sixty + u4) is not b4
        or u5 > 40
        or (sixty + u5) is not b5
    ):
        return -35000
    linear_bps = 6 * u1 + 5 * u2 + 4 * u3 + 3 * u4 + 2 * u5
    cross_bps = (
        2 * u1 * u2
        + u1 * u3
        + 2 * u1 * u4
        + u1 * u5
        + u2 * u3
        + u2 * u4
        + u2 * u5
        + u3 * u4
        + u3 * u5
        + u4 * u5
    )
    return 61000 + linear_bps + cross_bps


def _require_exact_int(value: Any, name: str) -> int:
    if type(value) is not int:
        raise TypeError(f"{name} must be an exact int, got {type(value).__name__}")
    return value


def _require_exact_bool(value: Any, name: str) -> bool:
    if type(value) is not bool:
        raise TypeError(f"{name} must be a bool, got {type(value).__name__}")
    return value


def _require_nonneg_finite_number(value: Any, name: str) -> float:
    if type(value) not in (int, float):
        raise TypeError(f"{name} must be int or float (not bool), got {type(value).__name__}")
    fval = float(value)
    if not math.isfinite(fval) or fval < 0.0:
        raise ValueError(f"{name} must be finite and >= 0.0, got {value!r}")
    return fval


@dataclass(frozen=True)
class TlsAriScheduleReport:
    epoch_date_iso: str
    profile: str
    sc081v3_max_validity_days: int
    sc081v3_should_max_days: int
    sc081v3_dcv_reuse_days: int
    sc081v3_non_san_reuse_days: int
    le_cert_lifetime_days: int
    le_cert_lifetime_hours: int
    le_authz_reuse_hours: int
    uses_rfc9773_ari: bool
    prior_ari_replaces_count: int
    ari_replace_http_status: int
    exempt_duplicate_5_per_7d: bool
    exempt_domain_50_per_7d: bool
    configured_cron_days: int
    ari_target_renewal_day: int
    effective_renewal_day: int
    recovery_margin_days: int
    ari_recovery_margin_days: int
    outage_days_per_cycle: int
    cert_expired_before_renewal: bool
    cron_cliff_hazard: bool
    status: str
    gate_bin_score: int

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


def evaluate_tls_ari_schedule(
    epoch_date_iso: str,
    cron_days: int,
    uses_rfc9773_ari: bool = True,
    prior_ari_replaces_count: int = 0,
    profile: str = "classic",
) -> TlsAriScheduleReport:
    """Evaluate CA/B SC-081v3 + Let's Encrypt 64d/45d/shortlived + RFC 9773 ARI."""
    if type(epoch_date_iso) is not str:
        raise TypeError("epoch_date_iso must be an ISO-8601 YYYY-MM-DD str")
    epoch = date.fromisoformat(epoch_date_iso)
    cron_d = _require_exact_int(cron_days, "cron_days")
    if cron_d < 1 or cron_d > 398:
        raise ValueError(f"cron_days must be in [1..398], got {cron_d}")
    ari_on = _require_exact_bool(uses_rfc9773_ari, "uses_rfc9773_ari")
    prior_rep = _require_exact_int(prior_ari_replaces_count, "prior_ari_replaces_count")
    if prior_rep < 0:
        raise ValueError("prior_ari_replaces_count must be >= 0")
    if type(profile) is not str or profile not in ("classic", "tlsserver", "shortlived"):
        raise ValueError("profile must be 'classic', 'tlsserver', or 'shortlived'")

    if epoch < date(2026, 3, 15):
        sc_max, sc_dcv, sc_non_san = 398, 398, 825
    elif epoch < date(2027, 3, 15):
        sc_max, sc_dcv, sc_non_san = 200, 200, 398
    elif epoch < date(2029, 3, 15):
        sc_max, sc_dcv, sc_non_san = 100, 100, 398
    else:
        sc_max, sc_dcv, sc_non_san = 47, 10, 398

    if profile == "shortlived":
        le_days, le_hours, le_authz_h = 6, 160, 7
    elif profile == "tlsserver":
        le_days, le_hours, le_authz_h = 45, 1080, 7
    else:
        if epoch < date(2027, 2, 10):
            le_days, le_hours, le_authz_h = 90, 2160, 720
        elif epoch < date(2028, 2, 16):
            le_days, le_hours, le_authz_h = 64, 1536, 240
        else:
            le_days, le_hours, le_authz_h = 45, 1080, 7

    ari_target = (2 * le_days) // 3
    ari_margin = le_days - ari_target

    if ari_on and prior_rep >= 1:
        ari_http = 409  # RFC 9773 Section 5 alreadyReplaced conflict
        exempt_dup = False
    elif ari_on:
        ari_http = 200
        exempt_dup = True
    else:
        ari_http = 200
        exempt_dup = False  # Non-ARI exact-set renewals still hit 5/7d duplicate cap

    effective_day = ari_target if (ari_on and prior_rep == 0) else cron_d
    margin_days = le_days - effective_day
    cert_expired = margin_days <= 0 or ari_http == 409
    outage_days = max(0, -margin_days) if ari_http != 409 else max(1, -margin_days)
    min_buf = 2 if profile == "shortlived" else 14
    cliff_hazard = cert_expired or (margin_days < min_buf)

    if ari_http == 409:
        status = "ARI_HTTP_409_ALREADY_REPLACED"
        score = 0
    elif margin_days <= 0:
        status = "BROKEN_CERT_EXPIRED"
        score = 0
    elif cliff_hazard:
        status = f"CLIFF_DANGER_{margin_days}D_MARGIN"
        score = 35
    elif ari_on:
        status = "ARI_PROTECTED"
        score = 94 if le_days >= 64 else 90
    else:
        status = "NON_ARI_EXACT_SET_ONLY"
        score = 72

    return TlsAriScheduleReport(
        epoch_date_iso=epoch.isoformat(),
        profile=profile,
        sc081v3_max_validity_days=sc_max,
        sc081v3_should_max_days=sc_max - 1,
        sc081v3_dcv_reuse_days=sc_dcv,
        sc081v3_non_san_reuse_days=sc_non_san,
        le_cert_lifetime_days=le_days,
        le_cert_lifetime_hours=le_hours,
        le_authz_reuse_hours=le_authz_h,
        uses_rfc9773_ari=ari_on,
        prior_ari_replaces_count=prior_rep,
        ari_replace_http_status=ari_http,
        exempt_duplicate_5_per_7d=exempt_dup,
        exempt_domain_50_per_7d=True,
        configured_cron_days=cron_d,
        ari_target_renewal_day=ari_target,
        effective_renewal_day=effective_day,
        recovery_margin_days=margin_days,
        ari_recovery_margin_days=ari_margin,
        outage_days_per_cycle=outage_days,
        cert_expired_before_renewal=cert_expired,
        cron_cliff_hazard=cliff_hazard,
        status=status,
        gate_bin_score=score,
    )


@dataclass(frozen=True)
class AwsFreePlanShieldReport:
    plan_mode: str
    effective_plan_mode: str
    in_aws_organizations: bool
    signup_credit_usd: float
    tasks_completed: int
    task_bonus_usd: float
    total_credit_cap_usd: float
    days_elapsed: float
    credit_window_expired: bool
    usage_usd: float
    credits_applied_usd: float
    remaining_credit_usd: float
    cash_overage_usd: float
    effective_spend_limit_active: bool
    activate_founders_eligible: bool
    zero_cash_guaranteed: bool
    lock80_budget_usd: float
    status: str
    gate_bin_score: int

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


def evaluate_aws_free_plan_shield(
    plan_mode: str,
    signup_credit_usd: float,
    tasks_completed: int,
    usage_usd: float,
    days_elapsed: float,
    in_aws_organizations: bool = False,
    has_spend_limit: bool = False,
    advanced_features_enabled: bool = False,
    has_company_website_and_domain_email: bool = False,
) -> AwsFreePlanShieldReport:
    """Evaluate AWS New Free Plan (100 + 5*20 = 200.0000 USD, 184d) vs Paid Plan."""
    if type(plan_mode) is not str:
        raise TypeError("plan_mode must be 'free' or 'paid'")
    mode = plan_mode.strip().lower()
    if mode not in ("free", "paid"):
        raise ValueError(f"plan_mode must be 'free' or 'paid', got {plan_mode!r}")

    in_org = _require_exact_bool(in_aws_organizations, "in_aws_organizations")
    spend_lim = _require_exact_bool(has_spend_limit, "has_spend_limit")
    adv_feat = _require_exact_bool(advanced_features_enabled, "advanced_features_enabled")
    corp_id = _require_exact_bool(
        has_company_website_and_domain_email, "has_company_website_and_domain_email"
    )

    signup_val = _require_nonneg_finite_number(signup_credit_usd, "signup_credit_usd")
    tasks_val = _require_exact_int(tasks_completed, "tasks_completed")
    if tasks_val < 0:
        raise ValueError("tasks_completed must be >= 0")
    usage_val = _require_nonneg_finite_number(usage_usd, "usage_usd")
    days_val = _require_nonneg_finite_number(days_elapsed, "days_elapsed")

    # Joining AWS Organizations forces Paid Plan and forfeits Free Tier credits
    effective_mode = "paid" if in_org else mode
    if in_org:
        capped_signup = 0.0
        capped_tasks = 0
        bonus_usd = 0.0
        total_cap = 0.0
    else:
        capped_signup = min(100.0, signup_val)
        capped_tasks = min(5, tasks_val)  # 6-task pool capped at 5 x 20.00 USD
        bonus_usd = round(20.0 * capped_tasks, 4)
        total_cap = round(min(200.0, capped_signup + bonus_usd), 4)

    # Conservative 184-day (6-month) Oct 2026 Settings Portal credit expiry
    window_expired = days_val > 184.0
    usable_credit = 0.0 if window_expired else total_cap
    applied = round(min(usage_val, usable_credit), 4)
    remaining = round(max(0.0, usable_credit - usage_val), 4)
    lock80 = round(0.80 * total_cap, 4)

    # AWS Activate Founders requires Paid Plan + company website + corporate domain email
    activate_ok = (effective_mode == "paid") and corp_id

    if effective_mode == "free":
        cash_overage = 0.0
        zero_cash = True
        eff_spend_lim = True
        if window_expired:
            status = "FREE_PLAN_184D_EXPIRED_SUSPENDED"
            score = 45
        elif total_cap <= 0.0 or usage_val >= total_cap:
            status = "FREE_PLAN_CREDIT_DEPLETED_SUSPENDED"
            score = 50
        elif usage_val > lock80:
            status = "FREE_PLAN_ABOVE_LOCK80_THROTTLE"
            score = 68
        else:
            status = "FREE_PLAN_SHIELD_ACTIVE"
            score = 80 + int(((lock80 - usage_val) / max(0.0001, lock80)) * 20.0)
            if score > 100:
                score = 100
    else:
        # Enabling Advanced Features deletes Paid Plan spend limits automatically
        eff_spend_lim = spend_lim and (not adv_feat)
        cash_overage = round(max(0.0, usage_val - applied), 4)
        zero_cash = False
        if in_org and mode == "free":
            status = "AWS_ORG_FORCED_PAID_CREDITS_FORFEITED"
            score = 0
        elif cash_overage > 0.0:
            status = "PAID_PLAN_CARD_OVERAGE_BREACH"
            score = 0
        elif adv_feat and spend_lim:
            status = "PAID_PLAN_SPEND_LIMIT_WIPED_BY_ADVANCED_FEATURES"
            score = 25
        else:
            status = "PAID_PLAN_UNFENCED_LIABILITY"
            score = 40

    return AwsFreePlanShieldReport(
        plan_mode=mode,
        effective_plan_mode=effective_mode,
        in_aws_organizations=in_org,
        signup_credit_usd=round(capped_signup, 4),
        tasks_completed=capped_tasks,
        task_bonus_usd=bonus_usd,
        total_credit_cap_usd=total_cap,
        days_elapsed=round(days_val, 4),
        credit_window_expired=window_expired,
        usage_usd=round(usage_val, 4),
        credits_applied_usd=applied,
        remaining_credit_usd=remaining,
        cash_overage_usd=cash_overage,
        effective_spend_limit_active=eff_spend_lim,
        activate_founders_eligible=activate_ok,
        zero_cash_guaranteed=zero_cash,
        lock80_budget_usd=lock80,
        status=status,
        gate_bin_score=score,
    )


@dataclass(frozen=True)
class CfSaasPasskeyCtiReport:
    active_hostnames: int
    pending_zombie_hostnames: int
    reaped_pending_hostnames: int
    billable_hostnames: int
    cf_monthly_overage_usd: float
    auth_provider: str
    mau_count: int
    is_b2b_tenant_flow: bool
    passkey_zero_cash_supported: bool
    stytch_b2b_passkey_unsupported: bool
    clerk_free_passkey_blocked: bool
    supabase_idle_pause_hazard: bool
    idp_monthly_cash_usd: float
    recommended_zero_cash_idp: str
    abuse_ch_commercial_violation: bool
    cf_url_scanner_private_leak_violation: bool
    total_monthly_cash_usd: float
    zero_cash_compliant: bool
    cf_bin_score: int
    idp_bin_score: int
    compliance_bin_score: int
    status: str

    def to_dict(self) -> Dict[str, Any]:
        return asdict(self)


_VALID_IDPS = (
    "clerk_free",
    "cognito_lite",
    "cognito_essentials",
    "stytch_free",
    "auth0_free",
    "supabase_free",
)


def evaluate_cf_saas_and_passkey_route(
    active_hostnames: int,
    pending_zombie_hostnames: int,
    pending_reaper_enabled: bool,
    auth_provider: str,
    mau_count: int,
    is_b2b_tenant_flow: bool = False,
    max_db_idle_days: int = 0,
    uses_abuse_ch_or_spamhaus_free: bool = False,
    is_commercial_workload: bool = True,
    has_commercial_cti_license: bool = False,
    scans_private_customer_urls_on_cf_free: bool = False,
) -> CfSaasPasskeyCtiReport:
    """Audit Cloudflare for SaaS 100-hostname cap, Passkey IdP cliffs, and CTI/URL leaks."""
    act = _require_exact_int(active_hostnames, "active_hostnames")
    pend = _require_exact_int(pending_zombie_hostnames, "pending_zombie_hostnames")
    if act < 0 or pend < 0:
        raise ValueError("hostname counts must be >= 0")
    reaper = _require_exact_bool(pending_reaper_enabled, "pending_reaper_enabled")
    if type(auth_provider) is not str or auth_provider not in _VALID_IDPS:
        raise ValueError(f"auth_provider must be one of {_VALID_IDPS}")
    mau = _require_exact_int(mau_count, "mau_count")
    if mau < 0:
        raise ValueError("mau_count must be >= 0")
    b2b = _require_exact_bool(is_b2b_tenant_flow, "is_b2b_tenant_flow")
    idle_d = _require_exact_int(max_db_idle_days, "max_db_idle_days")
    cti_free = _require_exact_bool(uses_abuse_ch_or_spamhaus_free, "uses_abuse_ch_or_spamhaus_free")
    comm = _require_exact_bool(is_commercial_workload, "is_commercial_workload")
    cti_lic = _require_exact_bool(has_commercial_cti_license, "has_commercial_cti_license")
    priv_scan = _require_exact_bool(
        scans_private_customer_urls_on_cf_free, "scans_private_customer_urls_on_cf_free"
    )

    if reaper:
        kept_pend = max(0, min(pend, max(0, 100 - act))) if act <= 80 else 0
    else:
        kept_pend = pend
    reaped = pend - kept_pend
    billable = act + kept_pend
    over_hosts = max(0, billable - 100)
    cf_usd = round(0.10 * over_hosts, 4)

    clerk_blocked = auth_provider == "clerk_free"
    stytch_b2b_err = (auth_provider == "stytch_free") and b2b
    supa_pause = (auth_provider == "supabase_free") and (idle_d >= 7)

    if auth_provider == "clerk_free":
        passkey_ok = False
        idp_usd = 25.0
    elif auth_provider == "cognito_lite":
        passkey_ok = False
        idp_usd = 0.0
    elif auth_provider == "cognito_essentials":
        over_mau = max(0, mau - 10000)
        idp_usd = round(0.015 * over_mau, 4)
        passkey_ok = idp_usd == 0.0
    elif auth_provider == "stytch_free":
        if b2b:
            passkey_ok = False
            idp_usd = 0.0
        else:
            over_mau = max(0, mau - 10000)
            idp_usd = round(0.015 * over_mau, 4)
            passkey_ok = idp_usd == 0.0
    elif auth_provider == "auth0_free":
        if mau <= 25000:
            idp_usd = 0.0
            passkey_ok = True
        else:
            idp_usd = 150.0 if b2b else 35.0
            passkey_ok = False
    else:  # supabase_free
        if mau <= 50000 and not supa_pause:
            idp_usd = 0.0
            passkey_ok = True
        else:
            idp_usd = 25.0
            passkey_ok = False

    if mau <= 10000 and not b2b:
        rec_idp = "cognito_essentials"
    elif mau <= 25000:
        rec_idp = "auth0_free"
    else:
        rec_idp = "supabase_free_with_4d_keepalive"

    cti_violation = cti_free and comm and (not cti_lic)
    url_leak = priv_scan  # CF URL Scanner Free has 0 Unlisted scans (all public for 12 mo)
    total_usd = round(cf_usd + idp_usd, 4)
    compliant = (
        cf_usd == 0.0
        and passkey_ok
        and (not cti_violation)
        and (not url_leak)
        and (not supa_pause)
    )

    cf_score = 0 if cf_usd > 0.0 else (90 if billable <= 80 else 65)
    idp_score = 90 if passkey_ok else 0
    comp_score = 92 if (not cti_violation and not url_leak) else 0

    if compliant:
        status = "ZERO_CASH_SAAS_PASSKEY_CTI_OK"
    elif stytch_b2b_err:
        status = "REJECT_STYTCH_B2B_NO_NATIVE_PASSKEY"
    elif clerk_blocked:
        status = "REJECT_CLERK_FREE_PASSKEY_BLOCKED"
    elif url_leak:
        status = "REJECT_CF_URL_SCANNER_FREE_PUBLIC_LEAK"
    elif cti_violation:
        status = "REJECT_ABUSE_CH_SPAMHAUS_COMMERCIAL_BAN"
    elif cf_usd > 0.0:
        status = "REJECT_CF_SAAS_HOSTNAME_OVERAGE"
    else:
        status = "REJECT_IDP_QUOTA_OR_IDLE_PAUSE"

    return CfSaasPasskeyCtiReport(
        active_hostnames=act,
        pending_zombie_hostnames=pend,
        reaped_pending_hostnames=reaped,
        billable_hostnames=billable,
        cf_monthly_overage_usd=cf_usd,
        auth_provider=auth_provider,
        mau_count=mau,
        is_b2b_tenant_flow=b2b,
        passkey_zero_cash_supported=passkey_ok,
        stytch_b2b_passkey_unsupported=stytch_b2b_err,
        clerk_free_passkey_blocked=clerk_blocked,
        supabase_idle_pause_hazard=supa_pause,
        idp_monthly_cash_usd=idp_usd,
        recommended_zero_cash_idp=rec_idp,
        abuse_ch_commercial_violation=cti_violation,
        cf_url_scanner_private_leak_violation=url_leak,
        total_monthly_cash_usd=total_usd,
        zero_cash_compliant=compliant,
        cf_bin_score=cf_score,
        idp_bin_score=idp_score,
        compliance_bin_score=comp_score,
        status=status,
    )


def run_crn500_drift_guard_ablation(seeds: int = 500, horizon_days: int = 90) -> Dict[str, Any]:
    """Run 500-seed Common Random Numbers 90-day simulation of naive vs guarded policy."""
    n_seeds = _require_exact_int(seeds, "seeds")
    h_days = _require_exact_int(horizon_days, "horizon_days")
    if n_seeds < 1 or h_days < 30:
        raise ValueError("seeds >= 1 and horizon_days >= 30 required")

    months = h_days / 30.0
    naive_cash_list: List[float] = []
    guarded_cash_list: List[float] = []
    naive_tls_outages = 0
    guarded_tls_outages = 0
    naive_policy_breaches = 0
    guarded_policy_breaches = 0
    guarded_gate_admitted = 0

    epochs = ("2027-03-20", "2028-03-20", "2029-04-01")

    for seed in range(n_seeds):
        rng = random.Random(20261201 + seed)
        epoch_iso = epochs[seed % 3]
        aws_usage = rng.uniform(110.0, 260.0)
        aws_tasks = rng.randint(3, 6)
        active_hosts = rng.randint(62, 80)
        pending_zombies = rng.randint(18, 48)
        mau = rng.randint(2500, 22000)
        b2b_flow = (seed % 4) == 0

        # Naive policy: static 60d cron, Paid Plan (0 tasks), no CF pending reaper, Clerk Free -> Pro forced
        n_tls = evaluate_tls_ari_schedule(epoch_iso, cron_days=60, uses_rfc9773_ari=False)
        n_aws = evaluate_aws_free_plan_shield(
            "paid", signup_credit_usd=100.0, tasks_completed=0, usage_usd=aws_usage, days_elapsed=float(h_days)
        )
        n_saas = evaluate_cf_saas_and_passkey_route(
            active_hostnames=active_hosts,
            pending_zombie_hostnames=pending_zombies,
            pending_reaper_enabled=False,
            auth_provider="clerk_free",
            mau_count=mau,
            is_b2b_tenant_flow=b2b_flow,
            uses_abuse_ch_or_spamhaus_free=True,
            is_commercial_workload=True,
            has_commercial_cti_license=False,
            scans_private_customer_urls_on_cf_free=(seed % 5 == 0),
        )
        n_total_cash = n_aws.cash_overage_usd + n_saas.total_monthly_cash_usd * months
        naive_cash_list.append(n_total_cash)
        if n_tls.cron_cliff_hazard:
            naive_tls_outages += 1
        if not n_saas.zero_cash_compliant:
            naive_policy_breaches += 1

        # Guarded policy: RFC 9773 ARI 2*L//3, AWS Free Plan + 5 tasks + Lock-80 cap, CF pending reaper,
        # Auth0 Free (for B2B or >10k MAU) / Cognito Essentials (<=10k Consumer), zero commercial abuse.ch
        g_tls = evaluate_tls_ari_schedule(epoch_iso, cron_days=60, uses_rfc9773_ari=True)
        capped_aws_usage = min(aws_usage, 0.80 * min(200.0, 100.0 + 20.0 * min(5, aws_tasks)))
        g_aws = evaluate_aws_free_plan_shield(
            "free",
            signup_credit_usd=100.0,
            tasks_completed=aws_tasks,
            usage_usd=capped_aws_usage,
            days_elapsed=float(h_days),
        )
        g_idp = "auth0_free" if (b2b_flow or mau > 10000) else "cognito_essentials"
        g_saas = evaluate_cf_saas_and_passkey_route(
            active_hostnames=active_hosts,
            pending_zombie_hostnames=pending_zombies,
            pending_reaper_enabled=True,
            auth_provider=g_idp,
            mau_count=mau,
            is_b2b_tenant_flow=b2b_flow,
            uses_abuse_ch_or_spamhaus_free=False,
            is_commercial_workload=True,
            has_commercial_cti_license=False,
            scans_private_customer_urls_on_cf_free=False,
        )
        g_total_cash = g_aws.cash_overage_usd + g_saas.total_monthly_cash_usd * months
        guarded_cash_list.append(g_total_cash)
        if g_tls.cron_cliff_hazard:
            guarded_tls_outages += 1
        if not g_saas.zero_cash_compliant:
            guarded_policy_breaches += 1

        gate_bps = tls_saas_passkey_aws_zero_cash_gate_bps(
            g_tls.gate_bin_score,
            g_aws.gate_bin_score,
            g_saas.cf_bin_score,
            g_saas.idp_bin_score,
            g_saas.compliance_bin_score,
        )
        if gate_bps >= 61000:
            guarded_gate_admitted += 1

    mean_naive = round(sum(naive_cash_list) / n_seeds, 4)
    mean_guarded = round(sum(guarded_cash_list) / n_seeds, 4)
    seed_wins = sum(1 for n_c, g_c in zip(naive_cash_list, guarded_cash_list) if g_c < n_c)

    return {
        "seeds": n_seeds,
        "horizon_days": h_days,
        "naive_mean_cash_usd": mean_naive,
        "guarded_mean_cash_usd": mean_guarded,
        "mean_cash_savings_usd": round(mean_naive - mean_guarded, 4),
        "guarded_max_cash_usd": round(max(guarded_cash_list), 4),
        "seed_strict_win_count": seed_wins,
        "naive_tls_cliff_count": naive_tls_outages,
        "guarded_tls_cliff_count": guarded_tls_outages,
        "naive_policy_breach_count": naive_policy_breaches,
        "guarded_policy_breach_count": guarded_policy_breaches,
        "guarded_gate_admitted_count": guarded_gate_admitted,
    }
