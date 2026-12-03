"""BigQuery On-Demand Dry-Run, Heavy-Blob Projection, and Lock-80 Byte-Scan Guard.

Deterministic, zero-dependency preflight guard preventing unprojected full-column
text/blob scans and cumulative monthly free-tier byte overages on Google Cloud
BigQuery on-demand workloads:

1. Rejects unprojected heavy columns (`SELECT *`, `alias.*`, `description_localized`,
   `claims_localized`) before execution (`0` bytes billed).
2. Applies BigQuery's `10 MiB` (`10,485,760` B) per-query minimum billing floor
   whenever `dry_run_bytes > 0` (`0` B cache hits remain `0` B).
3. Enforces a per-query byte ceiling (default `50 GiB` = `53,687,091,200` B) and
   a monthly `Lock-80` cumulative ceiling (`879,609,302,220` B = `80%` of the
   `1 TiB` = `1,099,511,627,776` B monthly free tier).
4. Binds `maximum_bytes_billed = effective_billed_bytes` on every admitted query
   so server-side execution fails closed if runtime bytes exceed the dry-run bound.

All monetary quantities use exact integer micro-USD (`6,250,000` micro-USD per TiB).
"""

from __future__ import annotations

from dataclasses import dataclass
import re
from typing import Dict, List, Sequence, Tuple

TIB_BYTES: int = 1 << 40  # 1,099,511,627,776 B (1 TiB monthly free tier)
GIB_BYTES: int = 1 << 30  # 1,073,741,824 B
MIB_BYTES: int = 1 << 20  # 1,048,576 B
DECIMAL_GB_BYTES: int = 1_000_000_000

BQ_FREE_TIER_BYTES: int = TIB_BYTES
BQ_LOCK80_BYTES: int = (BQ_FREE_TIER_BYTES * 4) // 5  # 879,609,302,220 B
BQ_DEFAULT_QUERY_CAP_BYTES: int = 50 * GIB_BYTES  # 53,687,091,200 B (50 GiB)
BQ_MIN_QUERY_BILLED_BYTES: int = 10 * MIB_BYTES  # 10,485,760 B (10 MiB floor)
BQ_PRICE_PER_TIB_MICRO_USD: int = 6_250_000  # 6.2500 USD per TiB above 1 TiB

_HEAVY_BLOB_PATTERNS: Tuple[re.Pattern[str], ...] = (
    re.compile(r"\bselect\s+(?:distinct\s+)?\*", re.IGNORECASE),
    re.compile(r"\b[a-zA-Z_][a-zA-Z0-9_]*\.\*", re.IGNORECASE),
    re.compile(r"\bdescription_localized\b", re.IGNORECASE),
    re.compile(r"\bclaims_localized\b", re.IGNORECASE),
)


@dataclass(frozen=True)
class BigQueryDryRunSpec:
    query_id: str
    sql: str
    dry_run_bytes: int


@dataclass(frozen=True)
class BigQueryGuardDecision:
    query_id: str
    allowed: bool
    reason: str
    dry_run_bytes: int
    effective_billed_bytes: int
    maximum_bytes_billed: int
    projected_cumulative_bytes: int


def ceil_div(numerator: int, denominator: int) -> int:
    if denominator <= 0:
        raise ValueError("denominator must be positive")
    if numerator <= 0:
        return 0
    return (numerator + denominator - 1) // denominator


def effective_billed_bytes(
    dry_run_bytes: int,
    min_query_bytes: int = BQ_MIN_QUERY_BILLED_BYTES,
) -> int:
    if dry_run_bytes < 0 or min_query_bytes < 0:
        raise ValueError("byte counts must be non-negative")
    if dry_run_bytes == 0:
        return 0
    return dry_run_bytes if dry_run_bytes >= min_query_bytes else min_query_bytes


def detect_heavy_blob_sql(sql: str) -> bool:
    return any(pattern.search(sql) is not None for pattern in _HEAVY_BLOB_PATTERNS)


def bq_overage_micro_usd(
    total_billed_bytes: int,
    free_tier_bytes: int = BQ_FREE_TIER_BYTES,
    price_per_tib_micro_usd: int = BQ_PRICE_PER_TIB_MICRO_USD,
) -> int:
    if total_billed_bytes < 0 or free_tier_bytes < 0 or price_per_tib_micro_usd < 0:
        raise ValueError("billing inputs must be non-negative")
    if total_billed_bytes <= free_tier_bytes:
        return 0
    excess_bytes = total_billed_bytes - free_tier_bytes
    return ceil_div(excess_bytes * price_per_tib_micro_usd, TIB_BYTES)


def evaluate_bigquery_dryrun(
    used_bytes: int,
    spec: BigQueryDryRunSpec,
    lock80_cap_bytes: int = BQ_LOCK80_BYTES,
    query_cap_bytes: int = BQ_DEFAULT_QUERY_CAP_BYTES,
    min_query_bytes: int = BQ_MIN_QUERY_BILLED_BYTES,
) -> BigQueryGuardDecision:
    if used_bytes < 0 or spec.dry_run_bytes < 0:
        raise ValueError("byte counts must be non-negative")
    if lock80_cap_bytes < 0 or query_cap_bytes < 0 or min_query_bytes < 0:
        raise ValueError("caps must be non-negative")

    eff_bytes = effective_billed_bytes(spec.dry_run_bytes, min_query_bytes)

    if detect_heavy_blob_sql(spec.sql):
        return BigQueryGuardDecision(
            query_id=spec.query_id,
            allowed=False,
            reason="REJECT_HEAVY_UNPROJECTED_BLOB_COLUMN",
            dry_run_bytes=spec.dry_run_bytes,
            effective_billed_bytes=eff_bytes,
            maximum_bytes_billed=0,
            projected_cumulative_bytes=used_bytes,
        )
    if eff_bytes > query_cap_bytes:
        return BigQueryGuardDecision(
            query_id=spec.query_id,
            allowed=False,
            reason="REJECT_PER_QUERY_BYTE_CAP_EXCEEDED",
            dry_run_bytes=spec.dry_run_bytes,
            effective_billed_bytes=eff_bytes,
            maximum_bytes_billed=0,
            projected_cumulative_bytes=used_bytes,
        )
    if used_bytes + eff_bytes > lock80_cap_bytes:
        return BigQueryGuardDecision(
            query_id=spec.query_id,
            allowed=False,
            reason="REJECT_MONTHLY_LOCK80_CAP_EXCEEDED",
            dry_run_bytes=spec.dry_run_bytes,
            effective_billed_bytes=eff_bytes,
            maximum_bytes_billed=0,
            projected_cumulative_bytes=used_bytes,
        )
    return BigQueryGuardDecision(
        query_id=spec.query_id,
        allowed=True,
        reason="ALLOW_WITH_MAX_BYTES_BILLED",
        dry_run_bytes=spec.dry_run_bytes,
        effective_billed_bytes=eff_bytes,
        maximum_bytes_billed=eff_bytes,
        projected_cumulative_bytes=used_bytes + eff_bytes,
    )


def replay_31_query_patent_scan_trace() -> Dict[str, int]:
    """Deterministic replay of a 31-query 4,260 GB public-patent BigQuery burst.

    Workload composition (exact sum = 4,260,000,000,000 bytes = 3.874465 TiB):
    - 2 full-column `description_localized` scans at 1,185 GB each (2,370 GB)
    - 14 wide unpartitioned CPC/citation scans at 95 GB each (1,330 GB)
    - 10 projected family metadata lookups at 44 GB each (440 GB)
    - 5 projected publication-number lookups at 24 GB each (120 GB)
    """
    trace: List[BigQueryDryRunSpec] = [
        BigQueryDryRunSpec(
            query_id="Q01_desc_blob_scan",
            sql="SELECT publication_number, description_localized FROM `patents-public-data.patents.publications` WHERE country_code='US'",
            dry_run_bytes=1185 * DECIMAL_GB_BYTES,
        ),
        BigQueryDryRunSpec(
            query_id="Q02_claims_desc_blob_scan",
            sql="SELECT publication_number, claims_localized, description_localized FROM `patents-public-data.patents.publications` WHERE country_code='US'",
            dry_run_bytes=1185 * DECIMAL_GB_BYTES,
        ),
    ]
    for idx in range(14):
        trace.append(
            BigQueryDryRunSpec(
                query_id=f"Q{idx + 3:02d}_wide_cpc_scan",
                sql="SELECT publication_number, filing_date, citation FROM `patents-public-data.patents.publications` WHERE filing_date < 20160101",
                dry_run_bytes=95 * DECIMAL_GB_BYTES,
            )
        )
    for idx in range(10):
        trace.append(
            BigQueryDryRunSpec(
                query_id=f"Q{idx + 17:02d}_projected_family_lookup",
                sql="SELECT publication_number, family_id, priority_date FROM `patents-public-data.patents.publications` WHERE country_code='US'",
                dry_run_bytes=44 * DECIMAL_GB_BYTES,
            )
        )
    for idx in range(5):
        trace.append(
            BigQueryDryRunSpec(
                query_id=f"Q{idx + 27:02d}_projected_id_lookup",
                sql="SELECT publication_number, grant_date FROM `patents-public-data.patents.publications` WHERE publication_number IN ('US-9020350-B2')",
                dry_run_bytes=24 * DECIMAL_GB_BYTES,
            )
        )

    unguarded_bytes = sum(effective_billed_bytes(q.dry_run_bytes) for q in trace)
    unguarded_overage = bq_overage_micro_usd(unguarded_bytes)

    guarded_used = 0
    allowed_queries = 0
    blocked_heavy_blob = 0
    blocked_per_query = 0
    blocked_monthly_lock80 = 0
    for q in trace:
        dec = evaluate_bigquery_dryrun(guarded_used, q)
        if dec.allowed:
            guarded_used = dec.projected_cumulative_bytes
            allowed_queries += 1
        elif dec.reason == "REJECT_HEAVY_UNPROJECTED_BLOB_COLUMN":
            blocked_heavy_blob += 1
        elif dec.reason == "REJECT_PER_QUERY_BYTE_CAP_EXCEEDED":
            blocked_per_query += 1
        elif dec.reason == "REJECT_MONTHLY_LOCK80_CAP_EXCEEDED":
            blocked_monthly_lock80 += 1

    guarded_overage = bq_overage_micro_usd(guarded_used)
    return {
        "total_queries": len(trace),
        "unguarded_total_bytes": unguarded_bytes,
        "unguarded_overage_micro_usd": unguarded_overage,
        "guarded_total_bytes": guarded_used,
        "guarded_overage_micro_usd": guarded_overage,
        "saved_micro_usd": unguarded_overage - guarded_overage,
        "allowed_queries": allowed_queries,
        "blocked_heavy_blob": blocked_heavy_blob,
        "blocked_per_query_cap": blocked_per_query,
        "blocked_monthly_lock80": blocked_monthly_lock80,
    }


__all__: Sequence[str] = (
    "TIB_BYTES",
    "GIB_BYTES",
    "MIB_BYTES",
    "DECIMAL_GB_BYTES",
    "BQ_FREE_TIER_BYTES",
    "BQ_LOCK80_BYTES",
    "BQ_DEFAULT_QUERY_CAP_BYTES",
    "BQ_MIN_QUERY_BILLED_BYTES",
    "BQ_PRICE_PER_TIB_MICRO_USD",
    "BigQueryDryRunSpec",
    "BigQueryGuardDecision",
    "ceil_div",
    "effective_billed_bytes",
    "detect_heavy_blob_sql",
    "bq_overage_micro_usd",
    "evaluate_bigquery_dryrun",
    "replay_31_query_patent_scan_trace",
)
