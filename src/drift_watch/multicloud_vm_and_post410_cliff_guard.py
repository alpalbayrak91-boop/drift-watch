# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Multi-cloud free-tier VM billing cliffs and post-sunset HTTP 410 endpoint guard.

Covers four empirically verified cloud/API drift failure modes:
1. Oracle Cloud Infrastructure (OCI) post-June-2026 Always-Free Ampere A1 halving
   (1,500 OCPU-hours and 9,000 GB-hours per month = max 2 OCPU / 12 GB 24x7 in a
   744-hour 31-day month, vs legacy 4 OCPU / 24 GB assumptions that silently bill
   28.044000 USD/31-day month on PAYG), 200 GB Block Volume vs 20 GB Object Storage
   trial-expiry deletion cliff, and prepaid/virtual card rejection.
2. Dedicated GPU Developer Cloud (MI300X class) powered-off full-rate billing trap
   (instances left powered_off continue burning hourly credits until destroyed),
   30-day credit expiry, and Terms-of-Use workload exclusions (e.g. patent analysis).
3. AWS post-July-2025 6-month credit-based Free Plan (up to 200 USD credits across
   6 months with public IPv4 hourly drawdown, non-permanent for 24x7 zero-USD hosting).
4. Post-sunset HTTP 410 Gone endpoint cutover (Firecrawl v1 removal after
   2026-12-10T15:00:00Z, epoch 1796914800) with zero-retry fail-closed routing to
   /v2/scrape (JSON schema mode) and /v2/agent.

All monetary calculations use exact integer micro-USD (1 USD = 1_000_000 micro-USD)
and explicit ValueError checks so Python -O optimization never strips runtime guards.
"""

from __future__ import annotations

from dataclasses import dataclass

MICRO_USD_PER_USD: int = 1_000_000
HOURS_IN_30_DAY_MONTH: int = 720
HOURS_IN_31_DAY_MONTH: int = 744

# 1. OCI Always-Free (post-2026-06-12 specification)
OCI_A1_FREE_OCPU_HOURS_MONTHLY: int = 1_500
OCI_A1_FREE_GB_HOURS_MONTHLY: int = 9_000
OCI_A1_MAX_ZERO_USD_OCPUS_31D: int = 2
OCI_A1_MAX_ZERO_USD_RAM_GB_31D: int = 12
OCI_E2_MICRO_MAX_INSTANCES: int = 2
OCI_BLOCK_FREE_TOTAL_GB: int = 200
OCI_BOOT_MIN_VOLUME_GB: int = 47
OCI_OBJECT_FREE_TOTAL_GB: int = 20
OCI_A1_OCPU_RATE_MICRO_USD_PER_HOUR: int = 10_000  # 0.010000 USD / OCPU-hour
OCI_A1_GB_RATE_MICRO_USD_PER_HOUR: int = 1_500     # 0.001500 USD / GB-hour

# 2. Dedicated GPU Developer Cloud (MI300X 192 GB class)
GPU_DEV_CREDIT_POOL_MICRO_USD: int = 100_000_000   # 100.000000 USD
GPU_MI300X_HOURLY_RATE_MICRO_USD: int = 1_990_000  # 1.990000 USD / hour
GPU_CREDIT_VALIDITY_HOURS: int = 720               # 30 days
FIREWORKS_COMPANION_CREDIT_MICRO_USD: int = 50_000_000
FIREWORKS_COMPANION_VALIDITY_DAYS: int = 90
GPU_PROHIBITED_WORKLOADS: frozenset[str] = frozenset(
    {"patent_analysis", "patent_claim_chart", "prior_art_prosecution"}
)

# 3. AWS post-July-2025 6-month Free Plan
AWS_FREE_PLAN_MAX_MONTHS: int = 6
AWS_FREE_PLAN_SIGNUP_MICRO_USD: int = 100_000_000
AWS_FREE_PLAN_MAX_TOTAL_MICRO_USD: int = 200_000_000
AWS_PUBLIC_IPV4_HOURLY_MICRO_USD: int = 5_000      # 0.005000 USD / hour

# 4. Firecrawl v1 HTTP 410 sunset epoch (2026-12-10T15:00:00Z)
FIRECRAWL_V1_SUNSET_EPOCH_SEC: int = 1_796_914_800


@dataclass(frozen=True)
class OciAlwaysFreeDecision:
    """Deterministic evaluation of an OCI Always-Free / PAYG-compartment topology."""

    admissible_zero_usd: bool
    monthly_overage_micro_usd: int
    ocpu_hours: int
    gb_hours: int
    total_block_gb: int
    object_trial_deletion_risk: bool
    card_rejected: bool
    violation_codes: tuple[str, ...]


@dataclass(frozen=True)
class GpuCloudDispatchDecision:
    """Deterministic evaluation of a GPU developer cloud job lifecycle and ToU gate."""

    dispatch_allowed: bool
    billed_hours: int
    burn_micro_usd: int
    remaining_credit_micro_usd: int
    powered_off_leak_micro_usd: int
    violation_codes: tuple[str, ...]


@dataclass(frozen=True)
class AwsFreePlanBridgeDecision:
    """Evaluation of an AWS post-July-2025 6-month credit-plan bridge."""

    bridge_admissible: bool
    total_burn_micro_usd: int
    remaining_credit_micro_usd: int
    ipv4_burn_micro_usd: int
    violation_codes: tuple[str, ...]


@dataclass(frozen=True)
class Post410EndpointDecision:
    """Fail-closed endpoint routing decision across HTTP 410 sunset boundaries."""

    allow_direct_call: bool
    retry_allowed: bool
    target_path: str
    requires_json_schema_format: bool
    reason_code: str


def _require_non_negative_int(value: int, field_name: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{field_name} must be an integer")
    if value < 0:
        raise ValueError(f"{field_name} must be non-negative, got {value}")
    return value


def compute_oci_a1_monthly_overage_micro_usd(
    a1_ocpus: int,
    a1_ram_gb: int,
    hours_in_month: int = HOURS_IN_31_DAY_MONTH,
) -> int:
    """Compute exact monthly OCI Ampere A1 PAYG overage in micro-USD."""
    _require_non_negative_int(a1_ocpus, "a1_ocpus")
    _require_non_negative_int(a1_ram_gb, "a1_ram_gb")
    _require_non_negative_int(hours_in_month, "hours_in_month")
    if hours_in_month == 0:
        raise ValueError("hours_in_month must be strictly positive")

    ocpu_hours = a1_ocpus * hours_in_month
    gb_hours = a1_ram_gb * hours_in_month
    excess_ocpu_hours = max(0, ocpu_hours - OCI_A1_FREE_OCPU_HOURS_MONTHLY)
    excess_gb_hours = max(0, gb_hours - OCI_A1_FREE_GB_HOURS_MONTHLY)
    return (
        excess_ocpu_hours * OCI_A1_OCPU_RATE_MICRO_USD_PER_HOUR
        + excess_gb_hours * OCI_A1_GB_RATE_MICRO_USD_PER_HOUR
    )


def evaluate_oci_always_free_topology(
    *,
    a1_ocpus: int,
    a1_ram_gb: int,
    e2_micro_instances: int,
    boot_volumes_gb: tuple[int, ...],
    extra_block_gb: int = 0,
    object_storage_gb: int = 0,
    payg_upgraded: bool = True,
    card_is_prepaid_or_virtual: bool = False,
    compartment_quota_locked: bool = True,
    hours_in_month: int = HOURS_IN_31_DAY_MONTH,
) -> OciAlwaysFreeDecision:
    """Validate an OCI topology against post-June-2026 Always-Free and PAYG cliffs."""
    _require_non_negative_int(a1_ocpus, "a1_ocpus")
    _require_non_negative_int(a1_ram_gb, "a1_ram_gb")
    _require_non_negative_int(e2_micro_instances, "e2_micro_instances")
    _require_non_negative_int(extra_block_gb, "extra_block_gb")
    _require_non_negative_int(object_storage_gb, "object_storage_gb")
    _require_non_negative_int(hours_in_month, "hours_in_month")
    if hours_in_month == 0:
        raise ValueError("hours_in_month must be strictly positive")
    if not isinstance(payg_upgraded, bool) or not isinstance(
        card_is_prepaid_or_virtual, bool
    ) or not isinstance(compartment_quota_locked, bool):
        raise TypeError("boolean flags must be bool instances")

    violations: list[str] = []
    for idx, vol_gb in enumerate(boot_volumes_gb):
        _require_non_negative_int(vol_gb, f"boot_volumes_gb[{idx}]")
        if vol_gb < OCI_BOOT_MIN_VOLUME_GB:
            violations.append("OCI_BOOT_VOLUME_BELOW_47GB_MIN")
            break

    expected_instances = (1 if (a1_ocpus > 0 or a1_ram_gb > 0) else 0) + e2_micro_instances
    if len(boot_volumes_gb) < expected_instances:
        violations.append("OCI_MISSING_BOOT_VOLUME_FOR_INSTANCE")

    overage_micro_usd = compute_oci_a1_monthly_overage_micro_usd(
        a1_ocpus, a1_ram_gb, hours_in_month
    )
    ocpu_hours = a1_ocpus * hours_in_month
    gb_hours = a1_ram_gb * hours_in_month
    if ocpu_hours > OCI_A1_FREE_OCPU_HOURS_MONTHLY:
        violations.append("OCI_A1_OCPU_HOURS_EXCEED_1500_CAP")
    if gb_hours > OCI_A1_FREE_GB_HOURS_MONTHLY:
        violations.append("OCI_A1_GB_HOURS_EXCEED_9000_CAP")
    if e2_micro_instances > OCI_E2_MICRO_MAX_INSTANCES:
        violations.append("OCI_E2_MICRO_EXCEEDS_2_INSTANCE_CAP")

    total_block_gb = sum(boot_volumes_gb) + extra_block_gb
    if total_block_gb > OCI_BLOCK_FREE_TOTAL_GB:
        violations.append("OCI_BLOCK_STORAGE_EXCEEDS_200GB_CAP")

    object_trial_deletion_risk = (not payg_upgraded) and (
        object_storage_gb > OCI_OBJECT_FREE_TOTAL_GB
    )
    if object_storage_gb > OCI_OBJECT_FREE_TOTAL_GB:
        violations.append(
            "OCI_OBJECT_STORAGE_TRIAL_DELETION_CLIFF"
            if not payg_upgraded
            else "OCI_OBJECT_STORAGE_EXCEEDS_20GB_FREE_CAP"
        )

    card_rejected = card_is_prepaid_or_virtual
    if card_rejected:
        violations.append("OCI_PREPAID_OR_VIRTUAL_CARD_REJECTED")
    if payg_upgraded and not compartment_quota_locked:
        violations.append("OCI_PAYG_COMPARTMENT_QUOTA_UNLOCKED")

    return OciAlwaysFreeDecision(
        admissible_zero_usd=(len(violations) == 0 and overage_micro_usd == 0),
        monthly_overage_micro_usd=overage_micro_usd,
        ocpu_hours=ocpu_hours,
        gb_hours=gb_hours,
        total_block_gb=total_block_gb,
        object_trial_deletion_risk=object_trial_deletion_risk,
        card_rejected=card_rejected,
        violation_codes=tuple(violations),
    )


def compute_gpu_credit_burn_micro_usd(
    active_hours: int,
    powered_off_hours: int,
    destroyed_hours: int = 0,
    hourly_rate_micro_usd: int = GPU_MI300X_HOURLY_RATE_MICRO_USD,
) -> int:
    """Compute GPU cloud credit burn where powered_off still bills at full rate."""
    _require_non_negative_int(active_hours, "active_hours")
    _require_non_negative_int(powered_off_hours, "powered_off_hours")
    _require_non_negative_int(destroyed_hours, "destroyed_hours")
    _require_non_negative_int(hourly_rate_micro_usd, "hourly_rate_micro_usd")
    if hourly_rate_micro_usd == 0:
        raise ValueError("hourly_rate_micro_usd must be strictly positive")
    return (active_hours + powered_off_hours) * hourly_rate_micro_usd


def evaluate_gpu_cloud_dispatch(
    *,
    workload_kind: str,
    active_hours: int,
    powered_off_hours: int,
    elapsed_hours_since_activation: int,
    teardown_action: str,
    credit_pool_micro_usd: int = GPU_DEV_CREDIT_POOL_MICRO_USD,
    hourly_rate_micro_usd: int = GPU_MI300X_HOURLY_RATE_MICRO_USD,
    validity_hours: int = GPU_CREDIT_VALIDITY_HOURS,
) -> GpuCloudDispatchDecision:
    """Guard GPU developer cloud jobs against powered-off billing leaks and ToU blocks."""
    if not isinstance(workload_kind, str) or not workload_kind.strip():
        raise ValueError("workload_kind must be a non-empty string")
    if not isinstance(teardown_action, str) or not teardown_action.strip():
        raise ValueError("teardown_action must be a non-empty string")
    _require_non_negative_int(active_hours, "active_hours")
    _require_non_negative_int(powered_off_hours, "powered_off_hours")
    _require_non_negative_int(
        elapsed_hours_since_activation, "elapsed_hours_since_activation"
    )
    _require_non_negative_int(credit_pool_micro_usd, "credit_pool_micro_usd")
    _require_non_negative_int(hourly_rate_micro_usd, "hourly_rate_micro_usd")
    _require_non_negative_int(validity_hours, "validity_hours")
    if hourly_rate_micro_usd == 0 or validity_hours == 0:
        raise ValueError("hourly_rate_micro_usd and validity_hours must be positive")

    normalized_workload = workload_kind.strip().lower()
    normalized_teardown = teardown_action.strip().lower()
    violations: list[str] = []

    if normalized_workload in GPU_PROHIBITED_WORKLOADS:
        violations.append("GPU_TOU_PATENT_WORKLOAD_PROHIBITED")
    if normalized_teardown != "destroy":
        violations.append("GPU_TEARDOWN_MUST_BE_DESTROY_NOT_POWER_OFF")
    if powered_off_hours > 0:
        violations.append("GPU_POWERED_OFF_FULL_RATE_LEAK")
    if elapsed_hours_since_activation > validity_hours:
        violations.append("GPU_CREDIT_30D_WINDOW_EXPIRED")

    billed_hours = active_hours + powered_off_hours
    burn_micro_usd = compute_gpu_credit_burn_micro_usd(
        active_hours, powered_off_hours, 0, hourly_rate_micro_usd
    )
    powered_off_leak_micro_usd = powered_off_hours * hourly_rate_micro_usd
    if burn_micro_usd > credit_pool_micro_usd:
        violations.append("GPU_CREDIT_POOL_EXHAUSTED_DATA_DESTROY_RISK")

    remaining = max(0, credit_pool_micro_usd - burn_micro_usd)
    return GpuCloudDispatchDecision(
        dispatch_allowed=(len(violations) == 0),
        billed_hours=billed_hours,
        burn_micro_usd=burn_micro_usd,
        remaining_credit_micro_usd=remaining,
        powered_off_leak_micro_usd=powered_off_leak_micro_usd,
        violation_codes=tuple(violations),
    )


def evaluate_aws_free_plan_bridge(
    *,
    months_elapsed: int,
    earned_credits_micro_usd: int,
    cumulative_compute_ebs_micro_usd: int,
    public_ipv4_hours: int,
    requires_permanent_zero_usd: bool,
) -> AwsFreePlanBridgeDecision:
    """Guard AWS post-July-2025 6-month credit Free Plan against permanent-free misuse."""
    _require_non_negative_int(months_elapsed, "months_elapsed")
    _require_non_negative_int(earned_credits_micro_usd, "earned_credits_micro_usd")
    _require_non_negative_int(
        cumulative_compute_ebs_micro_usd, "cumulative_compute_ebs_micro_usd"
    )
    _require_non_negative_int(public_ipv4_hours, "public_ipv4_hours")
    if not isinstance(requires_permanent_zero_usd, bool):
        raise TypeError("requires_permanent_zero_usd must be a bool")

    violations: list[str] = []
    if earned_credits_micro_usd > AWS_FREE_PLAN_MAX_TOTAL_MICRO_USD:
        violations.append("AWS_EARNED_CREDITS_EXCEED_200USD_PLAN_MAX")
    if requires_permanent_zero_usd:
        violations.append("AWS_FREE_PLAN_NON_PERMANENT_6M_CLIFF")
    if months_elapsed >= AWS_FREE_PLAN_MAX_MONTHS:
        violations.append("AWS_FREE_PLAN_6M_TERM_EXPIRED")

    ipv4_burn = public_ipv4_hours * AWS_PUBLIC_IPV4_HOURLY_MICRO_USD
    total_burn = cumulative_compute_ebs_micro_usd + ipv4_burn
    if total_burn > earned_credits_micro_usd:
        violations.append("AWS_FREE_PLAN_CREDIT_EXHAUSTED")

    return AwsFreePlanBridgeDecision(
        bridge_admissible=(len(violations) == 0),
        total_burn_micro_usd=total_burn,
        remaining_credit_micro_usd=max(0, earned_credits_micro_usd - total_burn),
        ipv4_burn_micro_usd=ipv4_burn,
        violation_codes=tuple(violations),
    )


_V1_TO_V2_ROUTE_MAP: dict[str, tuple[str, bool]] = {
    "/v1/scrape": ("/v2/scrape", False),
    "/v1/crawl": ("/v2/crawl", False),
    "/v1/map": ("/v2/map", False),
    "/v1/search": ("/v2/search", False),
    "/v1/extract": ("/v2/scrape", True),
    "/v1/deep-research": ("/v2/agent", False),
}


def classify_and_route_post410_endpoint(
    path: str,
    now_epoch_sec: int,
    observed_http_status: int | None = None,
    sunset_epoch_sec: int = FIRECRAWL_V1_SUNSET_EPOCH_SEC,
) -> Post410EndpointDecision:
    """Fail-closed router for post-sunset HTTP 410 /v1/* and legacy /v2/extract paths."""
    if not isinstance(path, str) or not path.strip():
        raise ValueError("path must be a non-empty string")
    _require_non_negative_int(now_epoch_sec, "now_epoch_sec")
    _require_non_negative_int(sunset_epoch_sec, "sunset_epoch_sec")
    if observed_http_status is not None:
        _require_non_negative_int(observed_http_status, "observed_http_status")

    clean_path = "/" + path.strip().lstrip("/").split("?", 1)[0].rstrip("/")
    is_post_sunset = now_epoch_sec >= sunset_epoch_sec

    if observed_http_status == 410:
        mapped, needs_schema = _V1_TO_V2_ROUTE_MAP.get(
            clean_path, ("/v2/scrape", clean_path.endswith("/extract"))
        )
        return Post410EndpointDecision(
            allow_direct_call=False,
            retry_allowed=False,
            target_path=mapped,
            requires_json_schema_format=needs_schema,
            reason_code="HTTP_410_ENDPOINT_REMOVED_NO_RETRY",
        )

    if clean_path.startswith("/v1/"):
        mapped, needs_schema = _V1_TO_V2_ROUTE_MAP.get(
            clean_path, ("/v2/scrape", False)
        )
        if is_post_sunset:
            return Post410EndpointDecision(
                allow_direct_call=False,
                retry_allowed=False,
                target_path=mapped,
                requires_json_schema_format=needs_schema,
                reason_code="POST_SUNSET_V1_BLOCKED_REWRITE_V2",
            )
        return Post410EndpointDecision(
            allow_direct_call=True,
            retry_allowed=(observed_http_status in (None, 429, 502, 503, 504)),
            target_path=mapped,
            requires_json_schema_format=needs_schema,
            reason_code="PRE_SUNSET_V1_MIGRATION_RECOMMENDED",
        )

    if clean_path == "/v2/extract":
        return Post410EndpointDecision(
            allow_direct_call=False,
            retry_allowed=False,
            target_path="/v2/agent",
            requires_json_schema_format=True,
            reason_code="LEGACY_V2_EXTRACT_REDIRECT_TO_V2_AGENT",
        )

    if clean_path in ("/v2/scrape", "/v2/crawl", "/v2/map", "/v2/search", "/v2/agent"):
        retry_ok = observed_http_status in (None, 429, 502, 503, 504)
        return Post410EndpointDecision(
            allow_direct_call=(observed_http_status != 401 and observed_http_status != 403),
            retry_allowed=retry_ok,
            target_path=clean_path,
            requires_json_schema_format=False,
            reason_code="ACTIVE_V2_ENDPOINT",
        )

    raise ValueError(f"Unsupported Firecrawl endpoint path: {clean_path}")
