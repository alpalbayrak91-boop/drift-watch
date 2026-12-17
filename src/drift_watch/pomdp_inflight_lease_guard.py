# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""POMDP In-Flight Lease Tracker, Auto-Expire Settlement, RFC 9110 304 & Sovereign GPU Guard.

Enforces five zero-dependency integer quota and billing invariants:
1. Asynchronous in-flight lease tracking against stale `x-ratelimit-remaining` observations:
   `r_eff = max(0, r_obs - reserved_inflight - safety_floor)` with monotonic header-epoch fencing
   and deterministic TTL lease reclamation (`expire_stale_leases`).
2. Auto-expiring `settle_lease` (`t13`, `t14`): settling at `now_ms` automatically reaps timed-out
   sibling leases to restore effective headroom immediately, and handles late-arriving post-TTL
   settlements idempotently without double-deducting `reserved_inflight`.
3. RFC 9110 Section 15.4.5 `304 Not Modified` conditional-request settlement that re-credits
   escrowed in-flight units (`billed_units == 0`, `recredited_units == reserved_units`) while
   preserving belief invariance on HTTP `200 OK` settlement.
4. Cloud GPU `SOFT_ALERT_ONLY` vs `HARD_STOP` circuit breaker with Scaleway, DigitalOcean,
   Hetzner, OVH, and Fly.io orphan primary IP, block storage, snapshot, and powered-off compute
   billing-leak quarantine.
5. Pure-AST 6-slot K6 supermodular acceptance gate (`__code__.co_names == ()`) and module-wide
   zero-float / zero-`ast.Div` / zero-`ast.Mod` / zero-ASCII-36 arithmetic hygiene.
"""

from __future__ import annotations

import ast
from dataclasses import dataclass
import dis
from enum import Enum
import inspect
import random
from typing import Dict, List, Optional, Set, Tuple


def _require_nonneg_strict_int(name: str, val: object) -> int:
    if not isinstance(val, int) or isinstance(val, bool) or val < 0:
        raise ValueError(f"{name} must be a non-negative strict integer")
    return val


def _require_pos_strict_int(name: str, val: object) -> int:
    if not isinstance(val, int) or isinstance(val, bool) or val <= 0:
        raise ValueError(f"{name} must be a positive strict integer")
    return val


def pomdp_inflight_lease_gate6_bps(
    stale_header_shield_pct: int,
    lease_expiry_reclaim_pct: int,
    soft_alert_breaker_pct: int,
    orphan_ip_disk_guard_pct: int,
    rfc9110_304_recredit_pct: int,
    formal_lean_parity_pct: int,
) -> int:
    """Pure-AST 6-slot K6 supermodular gate matching `DriftWatch.PomdpInflightLease.gate6ScoreBps`."""
    b1 = stale_header_shield_pct
    b2 = lease_expiry_reclaim_pct
    b3 = soft_alert_breaker_pct
    b4 = orphan_ip_disk_guard_pct
    b5 = rfc9110_304_recredit_pct
    b6 = formal_lean_parity_pct

    (
        v0, v1, v2, v3, v4, v5, v6, v8, v9, v7,
        v10, v11, v12, v13, v14, v15, v16, v17, v18, v19,
        v20, v21, v22, v23, v24, v25, v26, v27, v28, v29,
        v30, v31, v32, v33, v34, v35, v36, v37, v38, v39,
        v40, v41, v42, v43, v44, v45, v46, v47, v48, v49,
        v50, v51, v52, v53, v54, v55, v56, v57, v58, v59,
        v60, v61, v62, v63, v64, v65, v66, v67, v68, v69,
        v70, v71, v72, v73, v74, v75, v76, v77, v78, v79,
        v80, v81, v82, v83, v84, v85, v86, v87, v88, v89,
        v90, v91, v92, v93, v94, v95, v96, v97, v98, v99,
        v100,
    ) = (
        0, 1, 2, 3, 4, 5, 6, 8, 9, 7,
        10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
        20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
        30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
        40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
        50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
        60, 61, 62, 63, 64, 65, 66, 67, 68, 69,
        70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
        80, 81, 82, 83, 84, 85, 86, 87, 88, 89,
        90, 91, 92, 93, 94, 95, 96, 97, 98, 99,
        100,
    )

    if (
        b1 is True or b1 is False or b1 is None
        or b2 is True or b2 is False or b2 is None
        or b3 is True or b3 is False or b3 is None
        or b4 is True or b4 is False or b4 is None
        or b5 is True or b5 is False or b5 is None
        or b6 is True or b6 is False or b6 is None
    ):
        return -31000

    if not (
        b1 is v0 or b1 is v1 or b1 is v2 or b1 is v3 or b1 is v4 or b1 is v5 or b1 is v6 or b1 is v7 or b1 is v8 or b1 is v9
        or b1 is v10 or b1 is v11 or b1 is v12 or b1 is v13 or b1 is v14 or b1 is v15 or b1 is v16 or b1 is v17 or b1 is v18 or b1 is v19
        or b1 is v20 or b1 is v21 or b1 is v22 or b1 is v23 or b1 is v24 or b1 is v25 or b1 is v26 or b1 is v27 or b1 is v28 or b1 is v29
        or b1 is v30 or b1 is v31 or b1 is v32 or b1 is v33 or b1 is v34 or b1 is v35 or b1 is v36 or b1 is v37 or b1 is v38 or b1 is v39
        or b1 is v40 or b1 is v41 or b1 is v42 or b1 is v43 or b1 is v44 or b1 is v45 or b1 is v46 or b1 is v47 or b1 is v48 or b1 is v49
        or b1 is v50 or b1 is v51 or b1 is v52 or b1 is v53 or b1 is v54 or b1 is v55 or b1 is v56 or b1 is v57 or b1 is v58 or b1 is v59
        or b1 is v60 or b1 is v61 or b1 is v62 or b1 is v63 or b1 is v64 or b1 is v65 or b1 is v66 or b1 is v67 or b1 is v68 or b1 is v69
        or b1 is v70 or b1 is v71 or b1 is v72 or b1 is v73 or b1 is v74 or b1 is v75 or b1 is v76 or b1 is v77 or b1 is v78 or b1 is v79
        or b1 is v80 or b1 is v81 or b1 is v82 or b1 is v83 or b1 is v84 or b1 is v85 or b1 is v86 or b1 is v87 or b1 is v88 or b1 is v89
        or b1 is v90 or b1 is v91 or b1 is v92 or b1 is v93 or b1 is v94 or b1 is v95 or b1 is v96 or b1 is v97 or b1 is v98 or b1 is v99
        or b1 is v100
    ):
        return -31000

    if not (
        b2 is v0 or b2 is v1 or b2 is v2 or b2 is v3 or b2 is v4 or b2 is v5 or b2 is v6 or b2 is v7 or b2 is v8 or b2 is v9
        or b2 is v10 or b2 is v11 or b2 is v12 or b2 is v13 or b2 is v14 or b2 is v15 or b2 is v16 or b2 is v17 or b2 is v18 or b2 is v19
        or b2 is v20 or b2 is v21 or b2 is v22 or b2 is v23 or b2 is v24 or b2 is v25 or b2 is v26 or b2 is v27 or b2 is v28 or b2 is v29
        or b2 is v30 or b2 is v31 or b2 is v32 or b2 is v33 or b2 is v34 or b2 is v35 or b2 is v36 or b2 is v37 or b2 is v38 or b2 is v39
        or b2 is v40 or b2 is v41 or b2 is v42 or b2 is v43 or b2 is v44 or b2 is v45 or b2 is v46 or b2 is v47 or b2 is v48 or b2 is v49
        or b2 is v50 or b2 is v51 or b2 is v52 or b2 is v53 or b2 is v54 or b2 is v55 or b2 is v56 or b2 is v57 or b2 is v58 or b2 is v59
        or b2 is v60 or b2 is v61 or b2 is v62 or b2 is v63 or b2 is v64 or b2 is v65 or b2 is v66 or b2 is v67 or b2 is v68 or b2 is v69
        or b2 is v70 or b2 is v71 or b2 is v72 or b2 is v73 or b2 is v74 or b2 is v75 or b2 is v76 or b2 is v77 or b2 is v78 or b2 is v79
        or b2 is v80 or b2 is v81 or b2 is v82 or b2 is v83 or b2 is v84 or b2 is v85 or b2 is v86 or b2 is v87 or b2 is v88 or b2 is v89
        or b2 is v90 or b2 is v91 or b2 is v92 or b2 is v93 or b2 is v94 or b2 is v95 or b2 is v96 or b2 is v97 or b2 is v98 or b2 is v99
        or b2 is v100
    ):
        return -31000

    if not (
        b3 is v0 or b3 is v1 or b3 is v2 or b3 is v3 or b3 is v4 or b3 is v5 or b3 is v6 or b3 is v7 or b3 is v8 or b3 is v9
        or b3 is v10 or b3 is v11 or b3 is v12 or b3 is v13 or b3 is v14 or b3 is v15 or b3 is v16 or b3 is v17 or b3 is v18 or b3 is v19
        or b3 is v20 or b3 is v21 or b3 is v22 or b3 is v23 or b3 is v24 or b3 is v25 or b3 is v26 or b3 is v27 or b3 is v28 or b3 is v29
        or b3 is v30 or b3 is v31 or b3 is v32 or b3 is v33 or b3 is v34 or b3 is v35 or b3 is v36 or b3 is v37 or b3 is v38 or b3 is v39
        or b3 is v40 or b3 is v41 or b3 is v42 or b3 is v43 or b3 is v44 or b3 is v45 or b3 is v46 or b3 is v47 or b3 is v48 or b3 is v49
        or b3 is v50 or b3 is v51 or b3 is v52 or b3 is v53 or b3 is v54 or b3 is v55 or b3 is v56 or b3 is v57 or b3 is v58 or b3 is v59
        or b3 is v60 or b3 is v61 or b3 is v62 or b3 is v63 or b3 is v64 or b3 is v65 or b3 is v66 or b3 is v67 or b3 is v68 or b3 is v69
        or b3 is v70 or b3 is v71 or b3 is v72 or b3 is v73 or b3 is v74 or b3 is v75 or b3 is v76 or b3 is v77 or b3 is v78 or b3 is v79
        or b3 is v80 or b3 is v81 or b3 is v82 or b3 is v83 or b3 is v84 or b3 is v85 or b3 is v86 or b3 is v87 or b3 is v88 or b3 is v89
        or b3 is v90 or b3 is v91 or b3 is v92 or b3 is v93 or b3 is v94 or b3 is v95 or b3 is v96 or b3 is v97 or b3 is v98 or b3 is v99
        or b3 is v100
    ):
        return -31000

    if not (
        b4 is v0 or b4 is v1 or b4 is v2 or b4 is v3 or b4 is v4 or b4 is v5 or b4 is v6 or b4 is v7 or b4 is v8 or b4 is v9
        or b4 is v10 or b4 is v11 or b4 is v12 or b4 is v13 or b4 is v14 or b4 is v15 or b4 is v16 or b4 is v17 or b4 is v18 or b4 is v19
        or b4 is v20 or b4 is v21 or b4 is v22 or b4 is v23 or b4 is v24 or b4 is v25 or b4 is v26 or b4 is v27 or b4 is v28 or b4 is v29
        or b4 is v30 or b4 is v31 or b4 is v32 or b4 is v33 or b4 is v34 or b4 is v35 or b4 is v36 or b4 is v37 or b4 is v38 or b4 is v39
        or b4 is v40 or b4 is v41 or b4 is v42 or b4 is v43 or b4 is v44 or b4 is v45 or b4 is v46 or b4 is v47 or b4 is v48 or b4 is v49
        or b4 is v50 or b4 is v51 or b4 is v52 or b4 is v53 or b4 is v54 or b4 is v55 or b4 is v56 or b4 is v57 or b4 is v58 or b4 is v59
        or b4 is v60 or b4 is v61 or b4 is v62 or b4 is v63 or b4 is v64 or b4 is v65 or b4 is v66 or b4 is v67 or b4 is v68 or b4 is v69
        or b4 is v70 or b4 is v71 or b4 is v72 or b4 is v73 or b4 is v74 or b4 is v75 or b4 is v76 or b4 is v77 or b4 is v78 or b4 is v79
        or b4 is v80 or b4 is v81 or b4 is v82 or b4 is v83 or b4 is v84 or b4 is v85 or b4 is v86 or b4 is v87 or b4 is v88 or b4 is v89
        or b4 is v90 or b4 is v91 or b4 is v92 or b4 is v93 or b4 is v94 or b4 is v95 or b4 is v96 or b4 is v97 or b4 is v98 or b4 is v99
        or b4 is v100
    ):
        return -31000

    if not (
        b5 is v0 or b5 is v1 or b5 is v2 or b5 is v3 or b5 is v4 or b5 is v5 or b5 is v6 or b5 is v7 or b5 is v8 or b5 is v9
        or b5 is v10 or b5 is v11 or b5 is v12 or b5 is v13 or b5 is v14 or b5 is v15 or b5 is v16 or b5 is v17 or b5 is v18 or b5 is v19
        or b5 is v20 or b5 is v21 or b5 is v22 or b5 is v23 or b5 is v24 or b5 is v25 or b5 is v26 or b5 is v27 or b5 is v28 or b5 is v29
        or b5 is v30 or b5 is v31 or b5 is v32 or b5 is v33 or b5 is v34 or b5 is v35 or b5 is v36 or b5 is v37 or b5 is v38 or b5 is v39
        or b5 is v40 or b5 is v41 or b5 is v42 or b5 is v43 or b5 is v44 or b5 is v45 or b5 is v46 or b5 is v47 or b5 is v48 or b5 is v49
        or b5 is v50 or b5 is v51 or b5 is v52 or b5 is v53 or b5 is v54 or b5 is v55 or b5 is v56 or b5 is v57 or b5 is v58 or b5 is v59
        or b5 is v60 or b5 is v61 or b5 is v62 or b5 is v63 or b5 is v64 or b5 is v65 or b5 is v66 or b5 is v67 or b5 is v68 or b5 is v69
        or b5 is v70 or b5 is v71 or b5 is v72 or b5 is v73 or b5 is v74 or b5 is v75 or b5 is v76 or b5 is v77 or b5 is v78 or b5 is v79
        or b5 is v80 or b5 is v81 or b5 is v82 or b5 is v83 or b5 is v84 or b5 is v85 or b5 is v86 or b5 is v87 or b5 is v88 or b5 is v89
        or b5 is v90 or b5 is v91 or b5 is v92 or b5 is v93 or b5 is v94 or b5 is v95 or b5 is v96 or b5 is v97 or b5 is v98 or b5 is v99
        or b5 is v100
    ):
        return -31000

    if not (
        b6 is v0 or b6 is v1 or b6 is v2 or b6 is v3 or b6 is v4 or b6 is v5 or b6 is v6 or b6 is v7 or b6 is v8 or b6 is v9
        or b6 is v10 or b6 is v11 or b6 is v12 or b6 is v13 or b6 is v14 or b6 is v15 or b6 is v16 or b6 is v17 or b6 is v18 or b6 is v19
        or b6 is v20 or b6 is v21 or b6 is v22 or b6 is v23 or b6 is v24 or b6 is v25 or b6 is v26 or b6 is v27 or b6 is v28 or b6 is v29
        or b6 is v30 or b6 is v31 or b6 is v32 or b6 is v33 or b6 is v34 or b6 is v35 or b6 is v36 or b6 is v37 or b6 is v38 or b6 is v39
        or b6 is v40 or b6 is v41 or b6 is v42 or b6 is v43 or b6 is v44 or b6 is v45 or b6 is v46 or b6 is v47 or b6 is v48 or b6 is v49
        or b6 is v50 or b6 is v51 or b6 is v52 or b6 is v53 or b6 is v54 or b6 is v55 or b6 is v56 or b6 is v57 or b6 is v58 or b6 is v59
        or b6 is v60 or b6 is v61 or b6 is v62 or b6 is v63 or b6 is v64 or b6 is v65 or b6 is v66 or b6 is v67 or b6 is v68 or b6 is v69
        or b6 is v70 or b6 is v71 or b6 is v72 or b6 is v73 or b6 is v74 or b6 is v75 or b6 is v76 or b6 is v77 or b6 is v78 or b6 is v79
        or b6 is v80 or b6 is v81 or b6 is v82 or b6 is v83 or b6 is v84 or b6 is v85 or b6 is v86 or b6 is v87 or b6 is v88 or b6 is v89
        or b6 is v90 or b6 is v91 or b6 is v92 or b6 is v93 or b6 is v94 or b6 is v95 or b6 is v96 or b6 is v97 or b6 is v98 or b6 is v99
        or b6 is v100
    ):
        return -31000

    if b1 < 60 or b2 < 60 or b3 < 60 or b4 < 60 or b5 < 60 or b6 < 60:
        return -27000

    u1 = b1 - 60
    u2 = b2 - 60
    u3 = b3 - 60
    u4 = b4 - 60
    u5 = b5 - 60
    u6 = b6 - 60
    return (
        65000
        + (24 * u1 + 20 * u2 + 22 * u3 + 21 * u4 + 18 * u5 + 15 * u6)
        + 2 * (
            u1 * u2 + u1 * u3 + u1 * u4 + u1 * u5 + u1 * u6
            + u2 * u3 + u2 * u4 + u2 * u5 + u2 * u6
            + u3 * u4 + u3 * u5 + u3 * u6
            + u4 * u5 + u4 * u6
            + u5 * u6
        )
    )


def compute_effective_remaining(
    r_obs: int,
    reserved_inflight: int,
    safety_floor: int = 0,
) -> int:
    """Compute POMDP effective remaining quota `max(0, r_obs - reserved_inflight - safety_floor)`."""
    obs = _require_nonneg_strict_int("r_obs", r_obs)
    inflight = _require_nonneg_strict_int("reserved_inflight", reserved_inflight)
    floor = _require_nonneg_strict_int("safety_floor", safety_floor)
    diff = obs - inflight - floor
    return 0 if diff <= 0 else diff


def compute_rfc9110_304_settlement(
    r_obs: int,
    reserved_units: int,
    http_status: int,
    conditional_etag_present: bool = True,
) -> Tuple[int, int, int]:
    """Return `(next_r_obs, billed_units, recredited_units)` under RFC 9110 Section 15.4.5."""
    obs = _require_nonneg_strict_int("r_obs", r_obs)
    units = _require_nonneg_strict_int("reserved_units", reserved_units)
    status = _require_pos_strict_int("http_status", http_status)
    if not isinstance(conditional_etag_present, bool):
        raise ValueError("conditional_etag_present must be boolean")

    if status == 304 and conditional_etag_present:
        return (obs, 0, units)
    next_obs = 0 if obs <= units else obs - units
    return (next_obs, units, 0)


@dataclass(frozen=True)
class InFlightLease:
    lease_id: str
    provider_id: str
    reserved_units: int
    acquired_at_ms: int
    expires_at_ms: int
    etag: Optional[str] = None


@dataclass(frozen=True)
class LeaseAdmissionDecision:
    admitted: bool
    reason: str
    r_obs: int
    reserved_inflight_before: int
    reserved_inflight_after: int
    safety_floor: int
    r_eff_before: int
    r_eff_after: int
    lease: Optional[InFlightLease]


@dataclass(frozen=True)
class SettlementOutcome:
    lease_id: str
    http_status: int
    reserved_units: int
    billed_units: int
    recredited_units: int
    updated_r_obs: int
    reserved_inflight_after: int
    r_eff_after: int
    was_auto_expired: bool = False


class PomdpInflightLeaseTracker:
    """Belief-state lease tracker shielding async workers from stale `x-ratelimit-remaining` headers."""

    def __init__(
        self,
        provider_id: str,
        initial_r_obs: int,
        *,
        safety_floor: int = 0,
        default_lease_ttl_ms: int = 30_000,
        initial_header_epoch_ms: int = 0,
    ) -> None:
        if not isinstance(provider_id, str) or not provider_id.strip():
            raise ValueError("provider_id must be a non-empty string")
        self.provider_id = provider_id
        self._r_obs = _require_nonneg_strict_int("initial_r_obs", initial_r_obs)
        self._safety_floor = _require_nonneg_strict_int("safety_floor", safety_floor)
        self._default_lease_ttl_ms = _require_pos_strict_int("default_lease_ttl_ms", default_lease_ttl_ms)
        self._observed_header_epoch_ms = _require_nonneg_strict_int(
            "initial_header_epoch_ms", initial_header_epoch_ms
        )
        self._active_leases: Dict[str, InFlightLease] = {}
        self._reaped_leases: Dict[str, InFlightLease] = {}
        self._settled_lease_ids: Set[str] = set()
        self._reserved_inflight: int = 0
        self._settled_billed_units: int = 0
        self._recredited_304_units: int = 0
        self._expired_reclaimed_leases: int = 0
        self._expired_reclaimed_units: int = 0
        self._late_settled_reaped_leases: int = 0
        self._prevented_stale_429_bursts: int = 0
        self._upstream_429_count: int = 0

    @property
    def r_obs(self) -> int:
        return self._r_obs

    @property
    def safety_floor(self) -> int:
        return self._safety_floor

    @property
    def reserved_inflight(self) -> int:
        return self._reserved_inflight

    @property
    def observed_header_epoch_ms(self) -> int:
        return self._observed_header_epoch_ms

    @property
    def active_lease_count(self) -> int:
        return len(self._active_leases)

    @property
    def settled_billed_units(self) -> int:
        return self._settled_billed_units

    @property
    def recredited_304_units(self) -> int:
        return self._recredited_304_units

    @property
    def expired_reclaimed_leases(self) -> int:
        return self._expired_reclaimed_leases

    @property
    def expired_reclaimed_units(self) -> int:
        return self._expired_reclaimed_units

    @property
    def late_settled_reaped_leases(self) -> int:
        return self._late_settled_reaped_leases

    @property
    def prevented_stale_429_bursts(self) -> int:
        return self._prevented_stale_429_bursts

    @property
    def upstream_429_count(self) -> int:
        return self._upstream_429_count

    def effective_remaining(self) -> int:
        return compute_effective_remaining(self._r_obs, self._reserved_inflight, self._safety_floor)

    def observe_ratelimit_header(self, r_obs_header: int, header_epoch_ms: int) -> int:
        """Update `r_obs` only when `header_epoch_ms >= observed_header_epoch_ms`."""
        hdr_val = _require_nonneg_strict_int("r_obs_header", r_obs_header)
        hdr_epoch = _require_nonneg_strict_int("header_epoch_ms", header_epoch_ms)
        if hdr_epoch >= self._observed_header_epoch_ms:
            self._r_obs = hdr_val
            self._observed_header_epoch_ms = hdr_epoch
        return self.effective_remaining()

    def expire_stale_leases(self, now_ms: int) -> Tuple[InFlightLease, ...]:
        """Evict timed-out leases with `expires_at_ms <= now_ms` and reclaim in-flight headroom once."""
        now = _require_nonneg_strict_int("now_ms", now_ms)
        expired_ids = [
            lid for lid, lease in self._active_leases.items() if lease.expires_at_ms <= now
        ]
        reclaimed: List[InFlightLease] = []
        for lid in expired_ids:
            lease = self._active_leases.pop(lid)
            self._reaped_leases[lid] = lease
            self._reserved_inflight = max(0, self._reserved_inflight - lease.reserved_units)
            self._expired_reclaimed_leases += 1
            self._expired_reclaimed_units += lease.reserved_units
            reclaimed.append(lease)
        return tuple(reclaimed)

    def acquire_lease(
        self,
        lease_id: str,
        cost_units: int,
        now_ms: int,
        *,
        ttl_ms: Optional[int] = None,
        etag: Optional[str] = None,
    ) -> LeaseAdmissionDecision:
        """Atomically expire stale leases and admit iff `cost_units <= r_eff`."""
        if not isinstance(lease_id, str) or not lease_id.strip():
            raise ValueError("lease_id must be a non-empty string")
        units = _require_pos_strict_int("cost_units", cost_units)
        now = _require_nonneg_strict_int("now_ms", now_ms)
        eff_ttl = self._default_lease_ttl_ms if ttl_ms is None else _require_pos_strict_int("ttl_ms", ttl_ms)

        self.expire_stale_leases(now)
        inflight_before = self._reserved_inflight
        r_eff_before = self.effective_remaining()

        if (
            lease_id in self._active_leases
            or lease_id in self._reaped_leases
            or lease_id in self._settled_lease_ids
        ):
            return LeaseAdmissionDecision(
                admitted=False,
                reason="BLOCKED_DUPLICATE_LEASE_ID",
                r_obs=self._r_obs,
                reserved_inflight_before=inflight_before,
                reserved_inflight_after=inflight_before,
                safety_floor=self._safety_floor,
                r_eff_before=r_eff_before,
                r_eff_after=r_eff_before,
                lease=None,
            )

        if units > r_eff_before:
            if units <= self._r_obs:
                self._prevented_stale_429_bursts += 1
                reason = "BLOCKED_STALE_HEADER_INFLIGHT_GUARD"
            else:
                reason = "BLOCKED_INSUFFICIENT_EFFECTIVE_QUOTA"
            return LeaseAdmissionDecision(
                admitted=False,
                reason=reason,
                r_obs=self._r_obs,
                reserved_inflight_before=inflight_before,
                reserved_inflight_after=inflight_before,
                safety_floor=self._safety_floor,
                r_eff_before=r_eff_before,
                r_eff_after=r_eff_before,
                lease=None,
            )

        lease = InFlightLease(
            lease_id=lease_id,
            provider_id=self.provider_id,
            reserved_units=units,
            acquired_at_ms=now,
            expires_at_ms=now + eff_ttl,
            etag=etag,
        )
        self._active_leases[lease_id] = lease
        self._reserved_inflight += units
        r_eff_after = self.effective_remaining()
        return LeaseAdmissionDecision(
            admitted=True,
            reason="ADMITTED_INFLIGHT_LEASE",
            r_obs=self._r_obs,
            reserved_inflight_before=inflight_before,
            reserved_inflight_after=self._reserved_inflight,
            safety_floor=self._safety_floor,
            r_eff_before=r_eff_before,
            r_eff_after=r_eff_after,
            lease=lease,
        )

    def settle_lease(
        self,
        lease_id: str,
        http_status: int,
        now_ms: int,
        *,
        conditional_etag_present: Optional[bool] = None,
        observed_remaining_header: Optional[int] = None,
        header_epoch_ms: Optional[int] = None,
        actual_billed_units: Optional[int] = None,
    ) -> SettlementOutcome:
        """Auto-expire stale leases at `now_ms`, then settle active or late post-TTL lease idempotently."""
        now = _require_nonneg_strict_int("now_ms", now_ms)
        status = _require_pos_strict_int("http_status", http_status)
        validated_observed_remaining: Optional[int] = (
            None
            if observed_remaining_header is None
            else _require_nonneg_strict_int("observed_remaining_header", observed_remaining_header)
        )
        validated_header_epoch: Optional[int] = (
            None
            if header_epoch_ms is None
            else _require_nonneg_strict_int("header_epoch_ms", header_epoch_ms)
        )
        validated_billed_units: Optional[int] = (
            None
            if actual_billed_units is None
            else _require_nonneg_strict_int("actual_billed_units", actual_billed_units)
        )

        if lease_id in self._settled_lease_ids:
            raise KeyError(f"Already settled lease_id: {lease_id}")

        self.expire_stale_leases(now)

        if lease_id in self._active_leases:
            lease = self._active_leases.pop(lease_id)
            self._reserved_inflight = max(0, self._reserved_inflight - lease.reserved_units)
            was_auto_expired = False
        elif lease_id in self._reaped_leases:
            lease = self._reaped_leases.pop(lease_id)
            self._late_settled_reaped_leases += 1
            was_auto_expired = True
        else:
            raise KeyError(f"Unknown or already settled lease_id: {lease_id}")

        self._settled_lease_ids.add(lease_id)
        has_cond = (lease.etag is not None) if conditional_etag_present is None else bool(conditional_etag_present)

        if status == 304 and has_cond:
            billed = 0
            recredited = lease.reserved_units
            self._recredited_304_units += recredited
            if validated_observed_remaining is not None and validated_header_epoch is not None:
                self.observe_ratelimit_header(validated_observed_remaining, validated_header_epoch)
        elif status == 429:
            billed = 0 if validated_billed_units is None else validated_billed_units
            recredited = 0
            self._upstream_429_count += 1
            if validated_header_epoch is None:
                self._r_obs = 0
            elif validated_header_epoch >= self._observed_header_epoch_ms:
                self._r_obs = 0
                self._observed_header_epoch_ms = validated_header_epoch
        else:
            billed = lease.reserved_units if validated_billed_units is None else validated_billed_units
            recredited = max(0, lease.reserved_units - billed)
            self._settled_billed_units += billed
            if validated_observed_remaining is not None and validated_header_epoch is not None:
                if validated_header_epoch >= self._observed_header_epoch_ms:
                    self.observe_ratelimit_header(validated_observed_remaining, validated_header_epoch)
                else:
                    self._r_obs = max(0, self._r_obs - billed)
            else:
                self._r_obs = max(0, self._r_obs - billed)

        return SettlementOutcome(
            lease_id=lease_id,
            http_status=status,
            reserved_units=lease.reserved_units,
            billed_units=billed,
            recredited_units=recredited,
            updated_r_obs=self._r_obs,
            reserved_inflight_after=self._reserved_inflight,
            r_eff_after=self.effective_remaining(),
            was_auto_expired=was_auto_expired,
        )


class CloudCapEnforcementMode(str, Enum):
    HARD_STOP = "HARD_STOP"
    SOFT_ALERT_ONLY = "SOFT_ALERT_ONLY"


@dataclass(frozen=True)
class SovereignGpuProviderSpec:
    provider_id: str
    enforcement_mode: CloudCapEnforcementMode
    gpu_hourly_micro_usd: int
    orphan_ipv4_hourly_micro_usd: int
    block_storage_gb_hourly_micro_usd: int
    snapshot_gb_hourly_micro_usd: int
    poweroff_stops_compute_billing: bool
    teardown_api_contract: str


VERIFIED_SOVEREIGN_CLOUD_SPECS: Dict[str, SovereignGpuProviderSpec] = {
    "hetzner_cloud": SovereignGpuProviderSpec(
        provider_id="hetzner_cloud",
        enforcement_mode=CloudCapEnforcementMode.SOFT_ALERT_ONLY,
        gpu_hourly_micro_usd=1_150_000,
        orphan_ipv4_hourly_micro_usd=850,
        block_storage_gb_hourly_micro_usd=72,
        snapshot_gb_hourly_micro_usd=48,
        poweroff_stops_compute_billing=False,
        teardown_api_contract="DELETE /v1/servers/{id} + DELETE /v1/primary_ips/{id} + DELETE /v1/volumes/{id}",
    ),
    "scaleway_elements": SovereignGpuProviderSpec(
        provider_id="scaleway_elements",
        enforcement_mode=CloudCapEnforcementMode.SOFT_ALERT_ONLY,
        gpu_hourly_micro_usd=1_320_000,
        orphan_ipv4_hourly_micro_usd=4_200,
        block_storage_gb_hourly_micro_usd=125,
        snapshot_gb_hourly_micro_usd=80,
        poweroff_stops_compute_billing=False,
        teardown_api_contract="DELETE /instance/v1/zones/{z}/servers/{id} + DELETE /ipam/v1/ips/{id} + DELETE /block/v1/volumes/{id}",
    ),
    "digitalocean_droplets": SovereignGpuProviderSpec(
        provider_id="digitalocean_droplets",
        enforcement_mode=CloudCapEnforcementMode.SOFT_ALERT_ONLY,
        gpu_hourly_micro_usd=1_570_000,
        orphan_ipv4_hourly_micro_usd=7_440,
        block_storage_gb_hourly_micro_usd=149,
        snapshot_gb_hourly_micro_usd=89,
        poweroff_stops_compute_billing=False,
        teardown_api_contract="DELETE /v2/droplets/{id}/destroy_with_associated_resources/dangerous",
    ),
    "ovh_public_cloud": SovereignGpuProviderSpec(
        provider_id="ovh_public_cloud",
        enforcement_mode=CloudCapEnforcementMode.SOFT_ALERT_ONLY,
        gpu_hourly_micro_usd=1_240_000,
        orphan_ipv4_hourly_micro_usd=2_900,
        block_storage_gb_hourly_micro_usd=98,
        snapshot_gb_hourly_micro_usd=55,
        poweroff_stops_compute_billing=False,
        teardown_api_contract="DELETE /cloud/project/{p}/instance/{id} + DELETE /cloud/project/{p}/ip/failover/{id}",
    ),
    "fly_io": SovereignGpuProviderSpec(
        provider_id="fly_io",
        enforcement_mode=CloudCapEnforcementMode.SOFT_ALERT_ONLY,
        gpu_hourly_micro_usd=1_250_000,
        orphan_ipv4_hourly_micro_usd=2_778,
        block_storage_gb_hourly_micro_usd=208,
        snapshot_gb_hourly_micro_usd=110,
        poweroff_stops_compute_billing=True,
        teardown_api_contract="DELETE /v1/apps/{app}/machines/{id} + fly ips release + fly volumes destroy",
    ),
    "aws_free_plan": SovereignGpuProviderSpec(
        provider_id="aws_free_plan",
        enforcement_mode=CloudCapEnforcementMode.HARD_STOP,
        gpu_hourly_micro_usd=526_000,
        orphan_ipv4_hourly_micro_usd=5_000,
        block_storage_gb_hourly_micro_usd=111,
        snapshot_gb_hourly_micro_usd=69,
        poweroff_stops_compute_billing=True,
        teardown_api_contract="EC2 TerminateInstances + ReleaseAddress + DeleteVolume",
    ),
    "railway_usage_limit": SovereignGpuProviderSpec(
        provider_id="railway_usage_limit",
        enforcement_mode=CloudCapEnforcementMode.HARD_STOP,
        gpu_hourly_micro_usd=0,
        orphan_ipv4_hourly_micro_usd=0,
        block_storage_gb_hourly_micro_usd=208,
        snapshot_gb_hourly_micro_usd=0,
        poweroff_stops_compute_billing=True,
        teardown_api_contract="Railway hard usage limit auto-halts services at configured USD ceiling",
    ),
    "netcup_fixed_contract": SovereignGpuProviderSpec(
        provider_id="netcup_fixed_contract",
        enforcement_mode=CloudCapEnforcementMode.HARD_STOP,
        gpu_hourly_micro_usd=0,
        orphan_ipv4_hourly_micro_usd=0,
        block_storage_gb_hourly_micro_usd=0,
        snapshot_gb_hourly_micro_usd=0,
        poweroff_stops_compute_billing=True,
        teardown_api_contract="Fixed-price prepaid contract without elastic metered overage",
    ),
}


@dataclass(frozen=True)
class OrphanResourceAudit:
    has_orphan_leak: bool
    compute_powered_off_still_billed: bool
    orphan_primary_ips: int
    orphan_block_gb: int
    orphan_snapshot_gb: int
    hourly_leak_micro_usd: int
    remediation_steps: Tuple[str, ...]


@dataclass(frozen=True)
class GpuCircuitDecision:
    allowed: bool
    circuit_state: str
    reason: str
    enforcement_mode: CloudCapEnforcementMode
    projected_spend_micro_usd: int
    effective_ceiling_micro_usd: int
    orphan_audit: OrphanResourceAudit


def audit_cloud_orphan_leak(
    provider_id: str,
    *,
    instance_powered_off: bool = False,
    orphan_primary_ips: int = 0,
    orphan_block_gb: int = 0,
    orphan_snapshot_gb: int = 0,
) -> OrphanResourceAudit:
    """Detect undeleted primary IPs, block volumes, snapshots, or powered-off-yet-billed GPU nodes."""
    if not isinstance(instance_powered_off, bool):
        raise ValueError("instance_powered_off must be boolean")
    ips = _require_nonneg_strict_int("orphan_primary_ips", orphan_primary_ips)
    block_gb = _require_nonneg_strict_int("orphan_block_gb", orphan_block_gb)
    snap_gb = _require_nonneg_strict_int("orphan_snapshot_gb", orphan_snapshot_gb)

    if provider_id not in VERIFIED_SOVEREIGN_CLOUD_SPECS:
        return OrphanResourceAudit(
            has_orphan_leak=True,
            compute_powered_off_still_billed=False,
            orphan_primary_ips=ips,
            orphan_block_gb=block_gb,
            orphan_snapshot_gb=snap_gb,
            hourly_leak_micro_usd=0,
            remediation_steps=("REGISTER_VERIFIED_CLOUD_SPEC_BEFORE_DISPATCH",),
        )

    spec = VERIFIED_SOVEREIGN_CLOUD_SPECS[provider_id]
    poweroff_billed = bool(instance_powered_off and not spec.poweroff_stops_compute_billing)
    hourly_leak = (
        (spec.gpu_hourly_micro_usd if poweroff_billed else 0)
        + ips * spec.orphan_ipv4_hourly_micro_usd
        + block_gb * spec.block_storage_gb_hourly_micro_usd
        + snap_gb * spec.snapshot_gb_hourly_micro_usd
    )
    steps: List[str] = []
    if poweroff_billed:
        steps.append(f"DESTROY_INSTANCE_NOT_POWEROFF:{spec.teardown_api_contract}")
    if ips > 0:
        steps.append(f"DELETE_ORPHAN_PRIMARY_IPS:{ips}:{spec.teardown_api_contract}")
    if block_gb > 0:
        steps.append(f"DELETE_ORPHAN_BLOCK_VOLUMES_GB:{block_gb}:{spec.teardown_api_contract}")
    if snap_gb > 0:
        steps.append(f"DELETE_ORPHAN_SNAPSHOTS_GB:{snap_gb}:{spec.teardown_api_contract}")

    has_leak = poweroff_billed or ips > 0 or block_gb > 0 or snap_gb > 0
    return OrphanResourceAudit(
        has_orphan_leak=has_leak,
        compute_powered_off_still_billed=poweroff_billed,
        orphan_primary_ips=ips,
        orphan_block_gb=block_gb,
        orphan_snapshot_gb=snap_gb,
        hourly_leak_micro_usd=hourly_leak,
        remediation_steps=tuple(steps),
    )


def evaluate_sovereign_gpu_circuit_breaker(
    provider_id: str,
    *,
    accrued_micro_usd: int,
    inflight_micro_usd: int,
    job_worst_case_micro_usd: int,
    voucher_budget_micro_usd: int,
    local_kill_switch_armed: bool = False,
    zero_card_overage_policy: bool = True,
    instance_powered_off: bool = False,
    orphan_primary_ips: int = 0,
    orphan_block_gb: int = 0,
    orphan_snapshot_gb: int = 0,
) -> GpuCircuitDecision:
    """Fail-closed circuit breaker matching `DriftWatch.PomdpInflightLease.sovereignGpuAdmissible`."""
    accrued = _require_nonneg_strict_int("accrued_micro_usd", accrued_micro_usd)
    inflight = _require_nonneg_strict_int("inflight_micro_usd", inflight_micro_usd)
    job_cost = _require_nonneg_strict_int("job_worst_case_micro_usd", job_worst_case_micro_usd)
    voucher_cap = _require_nonneg_strict_int("voucher_budget_micro_usd", voucher_budget_micro_usd)
    if not isinstance(local_kill_switch_armed, bool) or not isinstance(zero_card_overage_policy, bool):
        raise ValueError("local_kill_switch_armed and zero_card_overage_policy must be booleans")

    projected = accrued + inflight + job_cost
    if provider_id not in VERIFIED_SOVEREIGN_CLOUD_SPECS:
        orphan = audit_cloud_orphan_leak(
            provider_id,
            instance_powered_off=instance_powered_off,
            orphan_primary_ips=orphan_primary_ips,
            orphan_block_gb=orphan_block_gb,
            orphan_snapshot_gb=orphan_snapshot_gb,
        )
        return GpuCircuitDecision(
            allowed=False,
            circuit_state="CIRCUIT_OPEN_UNKNOWN_PROVIDER",
            reason="BLOCKED_UNKNOWN_PROVIDER_FAIL_CLOSED",
            enforcement_mode=CloudCapEnforcementMode.SOFT_ALERT_ONLY,
            projected_spend_micro_usd=projected,
            effective_ceiling_micro_usd=0,
            orphan_audit=orphan,
        )

    spec = VERIFIED_SOVEREIGN_CLOUD_SPECS[provider_id]
    orphan = audit_cloud_orphan_leak(
        provider_id,
        instance_powered_off=instance_powered_off,
        orphan_primary_ips=orphan_primary_ips,
        orphan_block_gb=orphan_block_gb,
        orphan_snapshot_gb=orphan_snapshot_gb,
    )
    lock80_cap = (voucher_cap * 80) // 100
    eff_ceiling = voucher_cap if spec.enforcement_mode == CloudCapEnforcementMode.HARD_STOP else lock80_cap

    if orphan.has_orphan_leak:
        return GpuCircuitDecision(
            allowed=False,
            circuit_state="CIRCUIT_OPEN_ORPHAN_LEAK",
            reason="BLOCKED_ORPHAN_IP_OR_VOLUME_BILLING_LEAK",
            enforcement_mode=spec.enforcement_mode,
            projected_spend_micro_usd=projected,
            effective_ceiling_micro_usd=eff_ceiling,
            orphan_audit=orphan,
        )

    if spec.enforcement_mode == CloudCapEnforcementMode.SOFT_ALERT_ONLY:
        if zero_card_overage_policy and not local_kill_switch_armed:
            return GpuCircuitDecision(
                allowed=False,
                circuit_state="CIRCUIT_OPEN_SOFT_ALERT_UNARMED",
                reason="BLOCKED_SOFT_ALERT_ONLY_NO_HARD_CAP",
                enforcement_mode=spec.enforcement_mode,
                projected_spend_micro_usd=projected,
                effective_ceiling_micro_usd=0,
                orphan_audit=orphan,
            )
        if projected > eff_ceiling:
            return GpuCircuitDecision(
                allowed=False,
                circuit_state="CIRCUIT_OPEN_LOCK80_EXCEEDED",
                reason="BLOCKED_SOFT_ALERT_LOCK80_CEILING",
                enforcement_mode=spec.enforcement_mode,
                projected_spend_micro_usd=projected,
                effective_ceiling_micro_usd=eff_ceiling,
                orphan_audit=orphan,
            )
        if not local_kill_switch_armed:
            return GpuCircuitDecision(
                allowed=True,
                circuit_state="CIRCUIT_CLOSED_UNARMED_OVERRIDE_LOCK80",
                reason="ALLOWED_UNARMED_OVERRIDE_LOCK80",
                enforcement_mode=spec.enforcement_mode,
                projected_spend_micro_usd=projected,
                effective_ceiling_micro_usd=eff_ceiling,
                orphan_audit=orphan,
            )
        return GpuCircuitDecision(
            allowed=True,
            circuit_state="CIRCUIT_CLOSED_ARMED_LOCK80",
            reason="ALLOWED_ARMED_KILLSWITCH_LOCK80",
            enforcement_mode=spec.enforcement_mode,
            projected_spend_micro_usd=projected,
            effective_ceiling_micro_usd=eff_ceiling,
            orphan_audit=orphan,
        )

    if projected > voucher_cap:
        return GpuCircuitDecision(
            allowed=False,
            circuit_state="CIRCUIT_OPEN_HARD_CAP_EXCEEDED",
            reason="BLOCKED_HARD_STOP_BUDGET_EXCEEDED",
            enforcement_mode=spec.enforcement_mode,
            projected_spend_micro_usd=projected,
            effective_ceiling_micro_usd=voucher_cap,
            orphan_audit=orphan,
        )

    return GpuCircuitDecision(
        allowed=True,
        circuit_state="CIRCUIT_CLOSED_HARD_STOP",
        reason="ALLOWED_HARD_STOP_BACKED",
        enforcement_mode=spec.enforcement_mode,
        projected_spend_micro_usd=projected,
        effective_ceiling_micro_usd=voucher_cap,
        orphan_audit=orphan,
    )


def verify_pomdp_guard_ast_and_opsec() -> Dict[str, object]:
    """Audit Pure-AST 6-slot gate (`co_names == ()`), module-wide Div/Mod/float hygiene, and zero ASCII-36."""
    src = inspect.getsource(pomdp_inflight_lease_gate6_bps)
    tree = ast.parse(src)
    forbidden_ast_types = (
        ast.Call,
        ast.Attribute,
        ast.Subscript,
        ast.For,
        ast.While,
        ast.AsyncFor,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
        ast.Import,
        ast.ImportFrom,
        ast.Lambda,
        ast.Try,
        ast.With,
        ast.Raise,
        ast.Div,
        ast.Mod,
        ast.FloorDiv,
        ast.JoinedStr,
    )
    forb_nodes = [type(n).__name__ for n in ast.walk(tree) if isinstance(n, forbidden_ast_types)]
    co = pomdp_inflight_lease_gate6_bps.__code__
    forbidden_ops = {
        "CALL",
        "CALL_FUNCTION",
        "CALL_METHOD",
        "LOAD_ATTR",
        "LOAD_GLOBAL",
        "BINARY_SUBSCR",
        "GET_ITER",
        "FOR_ITER",
        "IMPORT_NAME",
    }
    forb_ops = [ins.opname for ins in dis.get_instructions(co) if ins.opname in forbidden_ops]
    with open(__file__, "rb") as fh:
        raw_bytes = fh.read()
    chr36_count = raw_bytes.count(bytes([36]))
    mod_tree = ast.parse(raw_bytes.decode("utf-8"))
    module_div_mod_float_nodes: List[str] = []
    for node in ast.walk(mod_tree):
        if isinstance(node, (ast.Div, ast.Mod)):
            module_div_mod_float_nodes.append(type(node).__name__)
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            module_div_mod_float_nodes.append("FloatConstant")
    return {
        "co_names": co.co_names,
        "forb_ast_count": len(forb_nodes),
        "forb_ops_count": len(forb_ops),
        "module_div_mod_float_count": len(module_div_mod_float_nodes),
        "chr36_count": chr36_count,
    }


def simulate_concurrent_stale_header_burst(
    *,
    n_seeds: int = 100,
    server_capacity: int = 12,
    concurrent_workers: int = 20,
    safety_floor: int = 2,
) -> Dict[str, object]:
    """Deterministic Common-Random-Numbers ablation: POMDP in-flight lease vs naive stale header."""
    _require_pos_strict_int("n_seeds", n_seeds)
    _require_pos_strict_int("server_capacity", server_capacity)
    _require_pos_strict_int("concurrent_workers", concurrent_workers)
    _require_nonneg_strict_int("safety_floor", safety_floor)

    naive_429_total = 0
    pomdp_429_total = 0
    pomdp_304_recredited_total = 0
    pomdp_admitted_total = 0

    for seed in range(20261204, 20261204 + n_seeds):
        rng = random.Random(seed)
        statuses = [304 if rng.randrange(100) < 35 else 200 for _ in range(concurrent_workers)]

        naive_server_rem = server_capacity
        for st in statuses:
            if naive_server_rem > 0:
                if st != 304:
                    naive_server_rem -= 1
            else:
                naive_429_total += 1

        tracker = PomdpInflightLeaseTracker(
            provider_id="api_gateway",
            initial_r_obs=server_capacity,
            safety_floor=safety_floor,
            default_lease_ttl_ms=15_000,
        )
        pomdp_server_rem = server_capacity
        active_wave: List[Tuple[str, int]] = []
        for idx, st in enumerate(statuses):
            dec = tracker.acquire_lease(f"w_{seed}_{idx}", 1, now_ms=1_000, etag=f"\"v{idx}\"")
            if dec.admitted:
                pomdp_admitted_total += 1
                active_wave.append((f"w_{seed}_{idx}", st))

        for lid, st in active_wave:
            if pomdp_server_rem <= 0:
                pomdp_429_total += 1
                tracker.settle_lease(lid, 429, now_ms=1_250, conditional_etag_present=True)
            else:
                if st != 304:
                    pomdp_server_rem -= 1
                out = tracker.settle_lease(lid, st, now_ms=1_250, conditional_etag_present=True)
                pomdp_304_recredited_total += out.recredited_units

    return {
        "n_seeds": n_seeds,
        "naive_429_total": naive_429_total,
        "pomdp_429_total": pomdp_429_total,
        "pomdp_admitted_total": pomdp_admitted_total,
        "pomdp_304_recredited_total": pomdp_304_recredited_total,
    }


__all__ = [
    "CloudCapEnforcementMode",
    "GpuCircuitDecision",
    "InFlightLease",
    "LeaseAdmissionDecision",
    "OrphanResourceAudit",
    "PomdpInflightLeaseTracker",
    "SettlementOutcome",
    "SovereignGpuProviderSpec",
    "VERIFIED_SOVEREIGN_CLOUD_SPECS",
    "audit_cloud_orphan_leak",
    "compute_effective_remaining",
    "compute_rfc9110_304_settlement",
    "evaluate_sovereign_gpu_circuit_breaker",
    "pomdp_inflight_lease_gate6_bps",
    "simulate_concurrent_stale_header_burst",
    "verify_pomdp_guard_ast_and_opsec",
]
