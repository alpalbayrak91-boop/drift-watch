# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Multi-cloud free-tier VM billing cliffs and post-sunset HTTP 410 endpoint guard.

Covers four empirically verified cloud/API drift failure modes:
1. Oracle Cloud Infrastructure (OCI) post-June-2026 Always-Free Ampere A1 halving
   (1,500 OCPU-hours and 9,000 GB-hours per month = max 2 OCPU / 12 GB 24x7 in a
   744-hour 31-day month, vs legacy 4 OCPU / 24 GB assumptions that silently bill
   28.044000 USD/31-day month on PAYG), non-degenerate A1.Flex shape bounds
   (1..64 GB RAM per OCPU, zero phantom OCPU/RAM mismatch), valid calendar month
   hour bounds (1..744 hours), worst-case 31-day window sustainability against
   sub-month window gaming, 200 GB Block Volume vs 20 GB Object Storage trial-expiry
   deletion cliff, and prepaid/virtual card rejection.
2. Dedicated GPU Developer Cloud (MI300X class) powered-off full-rate billing trap
   (instances left powered_off continue burning hourly credits until destroyed),
   30-day credit expiry, physical temporal conservation (billed_hours <= elapsed_hours),
   and fail-closed workload allowlisting with canonical camelCase/hyphen/token
   patent-analysis Terms-of-Use exclusion.
3. AWS post-July-2025 6-month credit-based Free Plan (up to 200 USD credits across
   6 months with public IPv4 hourly drawdown, non-permanent for 24x7 zero-USD hosting).
4. Post-sunset HTTP 410 Gone endpoint cutover (Firecrawl v1 removal after
   2026-12-10T15:00:00Z, epoch 1796914800) with strict HTTPS-only, no-userinfo,
   port-443-only canonical URL/path normalization (rejecting percent-encoded
   dot-segment traversal, backslashes, and control characters), strict known-endpoint
   validation prior to HTTP 410 dispatch, /v2/extract -> /v2/agent target invariance,
   and fail-closed blocking of non-429 HTTP 4xx client/quota errors (including
   HTTP 402 credit exhaustion).

All monetary calculations use exact integer micro-USD (1 USD = 1_000_000 micro-USD)
and explicit ValueError/TypeError checks so Python -O optimization never strips guards.
"""

from __future__ import annotations

from dataclasses import dataclass
import re
import urllib.parse

MICRO_USD_PER_USD: int = 1_000_000
HOURS_IN_30_DAY_MONTH: int = 720
HOURS_IN_31_DAY_MONTH: int = 744

# 1. OCI Always-Free (post-2026-06-12 specification)
OCI_A1_FREE_OCPU_HOURS_MONTHLY: int = 1_500
OCI_A1_FREE_GB_HOURS_MONTHLY: int = 9_000
OCI_A1_MAX_ZERO_USD_OCPUS_31D: int = 2
OCI_A1_MAX_ZERO_USD_RAM_GB_31D: int = 12
OCI_A1_FLEX_MIN_RAM_GB_PER_OCPU: int = 1
OCI_A1_FLEX_MAX_RAM_GB_PER_OCPU: int = 64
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
GPU_ALLOWED_WORKLOADS: frozenset[str] = frozenset(
    {
        "lean_formal_verification",
        "open_data_connectomics",
        "combinatorics_search",
    }
)
GPU_PATENT_PROHIBITED_TOKENS: frozenset[str] = frozenset({"patent", "patroll"})

# 3. AWS post-July-2025 6-month Free Plan
AWS_FREE_PLAN_MAX_MONTHS: int = 6
AWS_FREE_PLAN_SIGNUP_MICRO_USD: int = 100_000_000
AWS_FREE_PLAN_MAX_TOTAL_MICRO_USD: int = 200_000_000
AWS_PUBLIC_IPV4_HOURLY_MICRO_USD: int = 5_000      # 0.005000 USD / hour

# 4. Firecrawl v1 HTTP 410 sunset epoch (2026-12-10T15:00:00Z)
FIRECRAWL_V1_SUNSET_EPOCH_SEC: int = 1_796_914_800
FIRECRAWL_ALLOWED_HOSTS: frozenset[str] = frozenset({"api.firecrawl.dev"})
FIRECRAWL_ACTIVE_V2_ENDPOINTS: frozenset[str] = frozenset(
    {"/v2/scrape", "/v2/crawl", "/v2/map", "/v2/search", "/v2/agent"}
)

_CAMEL_BOUNDARY_RE = re.compile(r"([a-z0-9])([A-Z])")
_NON_ALNUM_SEP_RE = re.compile(r"[^a-z0-9]+")
_MULTI_SLASH_RE = re.compile(r"/+")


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


def _require_valid_calendar_month_hours(hours_in_month: int) -> int:
    _require_non_negative_int(hours_in_month, "hours_in_month")
    if hours_in_month == 0 or hours_in_month > HOURS_IN_31_DAY_MONTH:
        raise ValueError(
            f"hours_in_month must be in [1, {HOURS_IN_31_DAY_MONTH}], got {hours_in_month}"
        )
    return hours_in_month


def normalize_gpu_workload_slug(workload_kind: str) -> str:
    """Normalize camelCase, hyphenated, or spaced workload labels to canonical snake_case."""
    if not isinstance(workload_kind, str) or not workload_kind.strip():
        raise ValueError("workload_kind must be a non-empty string")
    decamel = _CAMEL_BOUNDARY_RE.sub(r"\1_\2", workload_kind.strip())
    slug = _NON_ALNUM_SEP_RE.sub("_", decamel.lower()).strip("_")
    if not slug:
        raise ValueError("workload_kind must contain at least one alphanumeric token")
    return slug


def normalize_firecrawl_endpoint_path(path: str) -> str:
    """Normalize a relative endpoint path or full HTTPS Firecrawl URL into a canonical /vX/... path."""
    if not isinstance(path, str) or not path.strip():
        raise ValueError("path must be a non-empty string")
    if any(ord(ch) < 32 or ord(ch) == 127 for ch in path) or "\\" in path:
        raise ValueError("Control characters or backslashes forbidden in endpoint path")
    raw = path.strip()
    before_query_or_frag = raw.split("#", 1)[0].split("?", 1)[0]
    if "://" in before_query_or_frag:
        parsed = urllib.parse.urlsplit(raw)
        if parsed.scheme.lower() != "https":
            raise ValueError(f"Only HTTPS scheme allowed in endpoint URL: {parsed.scheme}")
        if parsed.username is not None or parsed.password is not None:
            raise ValueError("Userinfo credentials forbidden in endpoint URL")
        try:
            port = parsed.port
        except ValueError as exc:
            raise ValueError("Invalid port in endpoint URL") from exc
        if port not in (None, 443):
            raise ValueError(f"Non-standard HTTPS port forbidden in endpoint URL: {port}")
        host = (parsed.hostname or "").lower()
        if host not in FIRECRAWL_ALLOWED_HOSTS:
            raise ValueError(f"Untrusted Firecrawl host in endpoint URL: {host}")
        raw_path = parsed.path
    elif ":" in before_query_or_frag:
        raise ValueError(f"Unsupported URL scheme in endpoint path: {before_query_or_frag}")
    else:
        raw_path = before_query_or_frag

    decoded_path = urllib.parse.unquote(raw_path)
    if any(ord(ch) < 32 or ord(ch) == 127 for ch in decoded_path) or "\\" in decoded_path:
        raise ValueError("Encoded control characters or backslashes forbidden in endpoint path")
    segments = [seg for seg in decoded_path.split("/") if seg != ""]
    if any(seg in (".", "..") for seg in segments):
        raise ValueError(f"Dot-segment traversal forbidden in endpoint path: {path}")
    if not segments:
        raise ValueError("Unsupported Firecrawl endpoint path: /")
    collapsed = _MULTI_SLASH_RE.sub("/", "/" + "/".join(segments))
    return collapsed.lower()


def compute_oci_a1_monthly_overage_micro_usd(
    a1_ocpus: int,
    a1_ram_gb: int,
    hours_in_month: int = HOURS_IN_31_DAY_MONTH,
) -> int:
    """Compute exact monthly OCI Ampere A1 PAYG overage in micro-USD."""
    _require_non_negative_int(a1_ocpus, "a1_ocpus")
    _require_non_negative_int(a1_ram_gb, "a1_ram_gb")
    _require_valid_calendar_month_hours(hours_in_month)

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
    _require_valid_calendar_month_hours(hours_in_month)
    if not isinstance(boot_volumes_gb, tuple):
        raise TypeError("boot_volumes_gb must be a tuple of non-negative integers")
    if (
        not isinstance(payg_upgraded, bool)
        or not isinstance(card_is_prepaid_or_virtual, bool)
        or not isinstance(compartment_quota_locked, bool)
    ):
        raise TypeError("boolean flags must be bool instances")

    violations: list[str] = []
    if (a1_ocpus == 0) != (a1_ram_gb == 0):
        violations.append("OCI_A1_DEGENERATE_SHAPE_OCPU_RAM_MISMATCH")
    elif a1_ocpus > 0 and (
        a1_ram_gb < a1_ocpus * OCI_A1_FLEX_MIN_RAM_GB_PER_OCPU
        or a1_ram_gb > a1_ocpus * OCI_A1_FLEX_MAX_RAM_GB_PER_OCPU
    ):
        violations.append("OCI_A1_FLEX_RAM_PER_OCPU_OUT_OF_RANGE")

    below_min_recorded = False
    for idx, vol_gb in enumerate(boot_volumes_gb):
        _require_non_negative_int(vol_gb, f"boot_volumes_gb[{idx}]")
        if vol_gb < OCI_BOOT_MIN_VOLUME_GB and not below_min_recorded:
            violations.append("OCI_BOOT_VOLUME_BELOW_47GB_MIN")
            below_min_recorded = True

    expected_instances = (1 if (a1_ocpus > 0 or a1_ram_gb > 0) else 0) + e2_micro_instances
    if len(boot_volumes_gb) < expected_instances:
        violations.append("OCI_MISSING_BOOT_VOLUME_FOR_INSTANCE")

    overage_micro_usd = compute_oci_a1_monthly_overage_micro_usd(
        a1_ocpus, a1_ram_gb, hours_in_month
    )
    overage_31d_micro_usd = compute_oci_a1_monthly_overage_micro_usd(
        a1_ocpus, a1_ram_gb, HOURS_IN_31_DAY_MONTH
    )
    ocpu_hours = a1_ocpus * hours_in_month
    gb_hours = a1_ram_gb * hours_in_month
    if ocpu_hours > OCI_A1_FREE_OCPU_HOURS_MONTHLY:
        violations.append("OCI_A1_OCPU_HOURS_EXCEED_1500_CAP")
    if gb_hours > OCI_A1_FREE_GB_HOURS_MONTHLY:
        violations.append("OCI_A1_GB_HOURS_EXCEED_9000_CAP")
    if (
        hours_in_month < HOURS_IN_31_DAY_MONTH
        and overage_31d_micro_usd > 0
    ):
        violations.append("OCI_A1_NON_SUSTAINABLE_31D_24X7_WINDOW")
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
        admissible_zero_usd=(
            len(violations) == 0
            and overage_micro_usd == 0
            and overage_31d_micro_usd == 0
        ),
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
    normalized_workload = normalize_gpu_workload_slug(workload_kind)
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

    normalized_teardown = _NON_ALNUM_SEP_RE.sub(
        "_", _CAMEL_BOUNDARY_RE.sub(r"\1_\2", teardown_action.strip()).lower()
    ).strip("_")
    workload_tokens = set(normalized_workload.split("_"))
    is_patent_workload = (
        normalized_workload in GPU_PROHIBITED_WORKLOADS
        or bool(workload_tokens & GPU_PATENT_PROHIBITED_TOKENS)
        or "prior_art" in normalized_workload
    )

    violations: list[str] = []
    if is_patent_workload:
        violations.append("GPU_TOU_PATENT_WORKLOAD_PROHIBITED")
    elif normalized_workload not in GPU_ALLOWED_WORKLOADS:
        violations.append("GPU_WORKLOAD_NOT_IN_APPROVED_ALLOWLIST")

    if normalized_teardown != "destroy":
        violations.append("GPU_TEARDOWN_MUST_BE_DESTROY_NOT_POWER_OFF")
    if powered_off_hours > 0:
        violations.append("GPU_POWERED_OFF_FULL_RATE_LEAK")

    billed_hours = active_hours + powered_off_hours
    if billed_hours > elapsed_hours_since_activation:
        violations.append("GPU_BILLED_HOURS_EXCEED_ELAPSED_WINDOW")
    if elapsed_hours_since_activation > validity_hours:
        violations.append("GPU_CREDIT_30D_WINDOW_EXPIRED")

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
    clean_path = normalize_firecrawl_endpoint_path(path)
    _require_non_negative_int(now_epoch_sec, "now_epoch_sec")
    _require_non_negative_int(sunset_epoch_sec, "sunset_epoch_sec")
    if observed_http_status is not None:
        _require_non_negative_int(observed_http_status, "observed_http_status")
        if observed_http_status < 100 or observed_http_status > 599:
            raise ValueError(
                f"observed_http_status must be in [100, 599], got {observed_http_status}"
            )

    if clean_path in _V1_TO_V2_ROUTE_MAP:
        endpoint_gen = "v1_legacy"
        mapped, needs_schema = _V1_TO_V2_ROUTE_MAP[clean_path]
    elif clean_path == "/v2/extract":
        endpoint_gen = "v2_extract_legacy"
        mapped, needs_schema = ("/v2/agent", True)
    elif clean_path in FIRECRAWL_ACTIVE_V2_ENDPOINTS:
        endpoint_gen = "v2_active"
        mapped, needs_schema = (clean_path, False)
    else:
        raise ValueError(f"Unsupported Firecrawl endpoint path: {clean_path}")

    is_post_sunset = now_epoch_sec >= sunset_epoch_sec
    is_retryable_transient = observed_http_status in (None, 429, 502, 503, 504)
    is_terminal_4xx = (
        observed_http_status is not None
        and 400 <= observed_http_status < 500
        and observed_http_status != 429
    )

    if observed_http_status == 410:
        return Post410EndpointDecision(
            allow_direct_call=False,
            retry_allowed=False,
            target_path=mapped,
            requires_json_schema_format=needs_schema,
            reason_code="HTTP_410_ENDPOINT_REMOVED_NO_RETRY",
        )

    if endpoint_gen == "v1_legacy":
        if is_post_sunset:
            return Post410EndpointDecision(
                allow_direct_call=False,
                retry_allowed=False,
                target_path=mapped,
                requires_json_schema_format=needs_schema,
                reason_code="POST_SUNSET_V1_BLOCKED_REWRITE_V2",
            )
        if is_terminal_4xx:
            return Post410EndpointDecision(
                allow_direct_call=False,
                retry_allowed=False,
                target_path=mapped,
                requires_json_schema_format=needs_schema,
                reason_code=(
                    "HTTP_402_QUOTA_CREDIT_EXHAUSTED"
                    if observed_http_status == 402
                    else f"HTTP_{observed_http_status}_CLIENT_OR_AUTH_BLOCKED"
                ),
            )
        return Post410EndpointDecision(
            allow_direct_call=True,
            retry_allowed=is_retryable_transient,
            target_path=mapped,
            requires_json_schema_format=needs_schema,
            reason_code="PRE_SUNSET_V1_MIGRATION_RECOMMENDED",
        )

    if endpoint_gen == "v2_extract_legacy":
        return Post410EndpointDecision(
            allow_direct_call=False,
            retry_allowed=False,
            target_path="/v2/agent",
            requires_json_schema_format=True,
            reason_code="LEGACY_V2_EXTRACT_REDIRECT_TO_V2_AGENT",
        )

    if is_terminal_4xx:
        return Post410EndpointDecision(
            allow_direct_call=False,
            retry_allowed=False,
            target_path=clean_path,
            requires_json_schema_format=False,
            reason_code=(
                "HTTP_402_QUOTA_CREDIT_EXHAUSTED"
                if observed_http_status == 402
                else f"HTTP_{observed_http_status}_CLIENT_OR_AUTH_BLOCKED"
            ),
        )
    return Post410EndpointDecision(
        allow_direct_call=True,
        retry_allowed=is_retryable_transient,
        target_path=clean_path,
        requires_json_schema_format=False,
        reason_code="ACTIVE_V2_ENDPOINT",
    )
