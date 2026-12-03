# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Voyage-4 Asymmetric 400M Sync/Opt-Out Bi-Temporal Hybrid Adapter, Escrow Phantom-Credit
Quarantine Guard, and Idempotent Circuit-Breaker tripped_at State-Transition Guard.

Zero external dependencies (Python 3.10+ stdlib only) and zero ASCII-36 currency symbols.
Matches Pure-Init Lean 4.36.0 specification `formal/DriftWatchVoyage4EscrowBreakerSoundness.lean`.
"""

from __future__ import annotations

import ast
from dataclasses import dataclass
import dis
from enum import Enum
import hashlib
import inspect
import math
import time
from typing import Dict, List, Mapping, Optional, Sequence, Tuple

VOYAGE4_VALID_DIMENSIONS: Tuple[int, ...] = (256, 512, 1024, 2048)
VOYAGE4_VALID_DTYPES: Tuple[str, ...] = ("float", "int8", "uint8", "binary", "ubinary")
VOYAGE4_MAX_LIST_LENGTH: int = 1000
VOYAGE4_MAX_CONTEXT_TOKENS: int = 32_000
VOYAGE4_PER_MODEL_FREE_TOKENS: int = 200_000_000
VOYAGE4_PER_MODEL_LOCK80_TOKENS: int = 160_000_000
VOYAGE4_DUAL_FREE_TOKENS: int = 400_000_000
VOYAGE4_DUAL_LOCK80_TOKENS: int = 320_000_000

VOYAGE4_MAX_SYNC_REQUEST_TOKENS: Dict[str, int] = {
    "voyage-4-large": 120_000,
    "voyage-4": 320_000,
    "voyage-4-lite": 1_000_000,
    "voyage-4-nano": 1_000_000,
}

VOYAGE4_STANDARD_MICRO_USD_PER_1K_TOKENS: Dict[str, int] = {
    "voyage-4-large": 120,
    "voyage-4": 60,
    "voyage-4-lite": 20,
    "voyage-4-nano": 0,
}

VOYAGE4_BATCH_MICRO_USD_PER_1K_TOKENS: Dict[str, int] = {
    "voyage-4-large": 80,
    "voyage-4": 40,
    "voyage-4-lite": 14,
    "voyage-4-nano": 0,
}


def _is_strict_int(val: object) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


class VoyageEndpoint(str, Enum):
    SYNC_EMBEDDINGS = "/v1/embeddings"
    BATCH_API = "/v1/batches"
    FILES_API = "/v1/files"


class BreakerState(str, Enum):
    CLOSED = "CLOSED"
    HALF_OPEN = "HALF_OPEN"
    MODE_DOWNGRADED = "MODE_DOWNGRADED"
    QUARANTINE = "QUARANTINE"


def voyage4_escrow_breaker_gate5_bps(
    voyage_sync_optout_pct: int,
    voyage_recall_parity_pct: int,
    escrow_phantom_filter_pct: int,
    breaker_trip_idempotence_pct: int,
    zero_overrun_safety_pct: int,
) -> int:
    """Pure-AST 5-slot supermodular gate matching `DriftWatchVoyage4EscrowBreaker.gate5ScoreBps`."""
    b1 = voyage_sync_optout_pct
    b2 = voyage_recall_parity_pct
    b3 = escrow_phantom_filter_pct
    b4 = breaker_trip_idempotence_pct
    b5 = zero_overrun_safety_pct

    (
        v0, v1, v2, v3, v4, v5, v6, v7, v8, v9,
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
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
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
        b1 is True or b1 is False
        or b2 is True or b2 is False
        or b3 is True or b3 is False
        or b4 is True or b4 is False
        or b5 is True or b5 is False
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

    if b1 < 60 or b2 < 60 or b3 < 60 or b4 < 60 or b5 < 60:
        return -27000

    u1 = b1 - 60
    u2 = b2 - 60
    u3 = b3 - 60
    u4 = b4 - 60
    u5 = b5 - 60
    return (
        64000
        + (25 * u1 + 21 * u2 + 19 * u3 + 20 * u4 + 15 * u5)
        + 2 * (
            u1 * u2 + u1 * u3 + u1 * u4 + u1 * u5
            + u2 * u3 + u2 * u4 + u2 * u5
            + u3 * u4 + u3 * u5
            + u4 * u5
        )
    )


@dataclass(frozen=True)
class Voyage4SyncDecision:
    allowed: bool
    reason: str
    endpoint: str
    model: str
    input_type: str
    output_dimension: int
    output_dtype: str
    billed_micro_usd: int
    rpm_ceiling: int
    tpm_ceiling: int
    remaining_large_lock80_tokens: int
    remaining_lite_lock80_tokens: int


class Voyage4AsymmetricSyncGuard:
    """Enforces Voyage-4 shared-space asymmetric sync indexing/querying, Opt-Out preflight, and Lock-80."""

    def __init__(
        self,
        *,
        payment_method_added: bool,
        opted_out_verified: bool,
        index_dimension: int = 1024,
        shared_pool_conservative: bool = False,
    ) -> None:
        if not isinstance(payment_method_added, bool) or not isinstance(opted_out_verified, bool):
            raise ValueError("payment_method_added and opted_out_verified must be booleans")
        if not isinstance(shared_pool_conservative, bool):
            raise ValueError("shared_pool_conservative must be boolean")
        if not _is_strict_int(index_dimension) or index_dimension not in VOYAGE4_VALID_DIMENSIONS:
            raise ValueError(f"index_dimension must be one of {VOYAGE4_VALID_DIMENSIONS}")
        self.payment_method_added = payment_method_added
        self.opted_out_verified = opted_out_verified
        self.index_dimension = index_dimension
        self.shared_pool_conservative = shared_pool_conservative
        self.used_large_tokens: int = 0
        self.used_lite_tokens: int = 0

    def evaluate_embedding_call(
        self,
        *,
        endpoint: str,
        model: str,
        input_type: str,
        output_dimension: int,
        output_dtype: str = "int8",
        list_length: int,
        request_tokens: int,
        truncation: bool = False,
    ) -> Voyage4SyncDecision:
        if not _is_strict_int(list_length) or not _is_strict_int(request_tokens) or request_tokens < 0:
            raise ValueError("list_length and request_tokens must be non-negative strict integers")
        if not _is_strict_int(output_dimension):
            raise ValueError("output_dimension must be a strict integer")
        if not isinstance(truncation, bool):
            raise ValueError("truncation must be boolean")

        rem_large = max(0, VOYAGE4_PER_MODEL_LOCK80_TOKENS - self.used_large_tokens)
        rem_lite = max(0, VOYAGE4_PER_MODEL_LOCK80_TOKENS - self.used_lite_tokens)

        if endpoint != VoyageEndpoint.SYNC_EMBEDDINGS.value:
            return Voyage4SyncDecision(
                allowed=False,
                reason="REJECT_BATCH_OR_FILES_API_BYPASSES_FREE_POOL",
                endpoint=endpoint,
                model=model,
                input_type=input_type,
                output_dimension=output_dimension,
                output_dtype=output_dtype,
                billed_micro_usd=0,
                rpm_ceiling=0,
                tpm_ceiling=0,
                remaining_large_lock80_tokens=rem_large,
                remaining_lite_lock80_tokens=rem_lite,
            )

        if model not in VOYAGE4_MAX_SYNC_REQUEST_TOKENS:
            return Voyage4SyncDecision(
                allowed=False,
                reason="REJECT_NON_VOYAGE4_SHARED_SPACE_MODEL",
                endpoint=endpoint,
                model=model,
                input_type=input_type,
                output_dimension=output_dimension,
                output_dtype=output_dtype,
                billed_micro_usd=0,
                rpm_ceiling=0,
                tpm_ceiling=0,
                remaining_large_lock80_tokens=rem_large,
                remaining_lite_lock80_tokens=rem_lite,
            )

        if model != "voyage-4-nano" and (not self.payment_method_added or not self.opted_out_verified):
            return Voyage4SyncDecision(
                allowed=False,
                reason="REJECT_OPT_OUT_OR_PAYMENT_METHOD_UNVERIFIED",
                endpoint=endpoint,
                model=model,
                input_type=input_type,
                output_dimension=output_dimension,
                output_dtype=output_dtype,
                billed_micro_usd=0,
                rpm_ceiling=3,
                tpm_ceiling=10_000,
                remaining_large_lock80_tokens=rem_large,
                remaining_lite_lock80_tokens=rem_lite,
            )

        if output_dimension not in VOYAGE4_VALID_DIMENSIONS or output_dimension != self.index_dimension:
            return Voyage4SyncDecision(
                allowed=False,
                reason="REJECT_ASYMMETRIC_DIMENSION_MISMATCH",
                endpoint=endpoint,
                model=model,
                input_type=input_type,
                output_dimension=output_dimension,
                output_dtype=output_dtype,
                billed_micro_usd=0,
                rpm_ceiling=0,
                tpm_ceiling=0,
                remaining_large_lock80_tokens=rem_large,
                remaining_lite_lock80_tokens=rem_lite,
            )

        if output_dtype not in VOYAGE4_VALID_DTYPES or input_type not in ("document", "query"):
            return Voyage4SyncDecision(
                allowed=False,
                reason="REJECT_INVALID_DTYPE_OR_INPUT_TYPE",
                endpoint=endpoint,
                model=model,
                input_type=input_type,
                output_dimension=output_dimension,
                output_dtype=output_dtype,
                billed_micro_usd=0,
                rpm_ceiling=0,
                tpm_ceiling=0,
                remaining_large_lock80_tokens=rem_large,
                remaining_lite_lock80_tokens=rem_lite,
            )

        max_req_tokens = VOYAGE4_MAX_SYNC_REQUEST_TOKENS[model]
        if list_length <= 0 or list_length > VOYAGE4_MAX_LIST_LENGTH or request_tokens <= 0 or request_tokens > max_req_tokens:
            return Voyage4SyncDecision(
                allowed=False,
                reason="REJECT_SYNC_LIST_OR_TOKEN_CAP_EXCEEDED",
                endpoint=endpoint,
                model=model,
                input_type=input_type,
                output_dimension=output_dimension,
                output_dtype=output_dtype,
                billed_micro_usd=0,
                rpm_ceiling=0,
                tpm_ceiling=0,
                remaining_large_lock80_tokens=rem_large,
                remaining_lite_lock80_tokens=rem_lite,
            )

        if model != "voyage-4-nano":
            if self.shared_pool_conservative:
                if self.used_large_tokens + self.used_lite_tokens + request_tokens > VOYAGE4_PER_MODEL_LOCK80_TOKENS:
                    return Voyage4SyncDecision(
                        allowed=False,
                        reason="REJECT_SHARED_LOCK80_160M_CAP_EXCEEDED",
                        endpoint=endpoint,
                        model=model,
                        input_type=input_type,
                        output_dimension=output_dimension,
                        output_dtype=output_dtype,
                        billed_micro_usd=0,
                        rpm_ceiling=2000,
                        tpm_ceiling=3_000_000 if model == "voyage-4-large" else 16_000_000,
                        remaining_large_lock80_tokens=rem_large,
                        remaining_lite_lock80_tokens=rem_lite,
                    )
            elif model in ("voyage-4-large", "voyage-4"):
                if self.used_large_tokens + request_tokens > VOYAGE4_PER_MODEL_LOCK80_TOKENS:
                    return Voyage4SyncDecision(
                        allowed=False,
                        reason="REJECT_LARGE_LOCK80_160M_CAP_EXCEEDED",
                        endpoint=endpoint,
                        model=model,
                        input_type=input_type,
                        output_dimension=output_dimension,
                        output_dtype=output_dtype,
                        billed_micro_usd=0,
                        rpm_ceiling=2000,
                        tpm_ceiling=3_000_000,
                        remaining_large_lock80_tokens=rem_large,
                        remaining_lite_lock80_tokens=rem_lite,
                    )
            elif model == "voyage-4-lite":
                if self.used_lite_tokens + request_tokens > VOYAGE4_PER_MODEL_LOCK80_TOKENS:
                    return Voyage4SyncDecision(
                        allowed=False,
                        reason="REJECT_LITE_LOCK80_160M_CAP_EXCEEDED",
                        endpoint=endpoint,
                        model=model,
                        input_type=input_type,
                        output_dimension=output_dimension,
                        output_dtype=output_dtype,
                        billed_micro_usd=0,
                        rpm_ceiling=2000,
                        tpm_ceiling=16_000_000,
                        remaining_large_lock80_tokens=rem_large,
                        remaining_lite_lock80_tokens=rem_lite,
                    )

        if model in ("voyage-4-large", "voyage-4"):
            self.used_large_tokens += request_tokens
            tpm_cap = 3_000_000 if model == "voyage-4-large" else 8_000_000
        elif model == "voyage-4-lite":
            self.used_lite_tokens += request_tokens
            tpm_cap = 16_000_000
        else:
            tpm_cap = 16_000_000

        return Voyage4SyncDecision(
            allowed=True,
            reason="ALLOW_SYNC_ZERO_CASH_FREE_POOL",
            endpoint=endpoint,
            model=model,
            input_type=input_type,
            output_dimension=output_dimension,
            output_dtype=output_dtype,
            billed_micro_usd=0,
            rpm_ceiling=2000,
            tpm_ceiling=tpm_cap,
            remaining_large_lock80_tokens=max(0, VOYAGE4_PER_MODEL_LOCK80_TOKENS - self.used_large_tokens),
            remaining_lite_lock80_tokens=max(0, VOYAGE4_PER_MODEL_LOCK80_TOKENS - self.used_lite_tokens),
        )


@dataclass(frozen=True)
class BiTemporalDocRecord:
    doc_id: str
    text: str
    valid_from_epoch: int
    valid_until_epoch: Optional[int]
    is_active: bool
    int8_vec: Tuple[int, ...]
    binary_bits: int


def _deterministic_shared_space_embed(
    text: str,
    dim: int,
    *,
    is_lite_query: bool,
) -> Tuple[Tuple[int, ...], int]:
    """Deterministic shared-latent-space Matryoshka projection for reproducible offline benchmarks."""
    tokens = [tok.lower() for tok in text.replace("-", " ").replace("_", " ").split() if tok]
    accum = [0.0] * dim
    for tok in tokens:
        digest = hashlib.sha256(tok.encode("utf-8")).digest()
        for k in range(8):
            idx = ((digest[2 * k] << 8) | digest[2 * k + 1]) % dim
            sign = 1.0 if (digest[16 + k] & 1) == 0 else -1.0
            weight = 1.0 + (digest[24 + k] / 255.0) * 0.25
            accum[idx] += sign * weight
            if not is_lite_query:
                idx2 = (idx * 31 + k + 7) % dim
                accum[idx2] += sign * 0.12
    norm = math.sqrt(sum(v * v for v in accum)) or 1.0
    int8_vals: List[int] = []
    bits = 0
    for i, v in enumerate(accum):
        scaled = max(-127, min(127, int(round((v / norm) * 127.0 * math.sqrt(dim / 8.0)))))
        int8_vals.append(scaled)
        if scaled >= 0:
            bits |= (1 << i)
    return tuple(int8_vals), bits


def run_bitemporal_hybrid_rrf_benchmark(
    *,
    n_docs: int = 240,
    n_queries: int = 60,
    dim: int = 256,
    as_of_epoch: int = 1_796_300_000,
) -> Dict[str, object]:
    """Benchmarks PG17-compatible bi-temporal filtering + binary Hamming 4x shortlist + int8 + BM25 RRF."""
    if dim not in VOYAGE4_VALID_DIMENSIONS:
        raise ValueError("dim must be a valid Voyage-4 Matryoshka dimension")

    guard = Voyage4AsymmetricSyncGuard(
        payment_method_added=True,
        opted_out_verified=True,
        index_dimension=dim,
    )
    topics = (
        "voyage4 asymmetric matryoshka embedding recall",
        "firecrawl v2 alexandria cache lock80 quota",
        "rfc9110 conditional etag 304 zero credit",
        "lean4 kernel trust zero formal verification",
        "bitemporal pg17 gist range exclusion index",
        "whittle restless bandit censored weibull cliff",
    )
    docs: List[BiTemporalDocRecord] = []
    gold_doc_for_query: List[str] = []
    queries: List[str] = []

    t_idx_start = time.perf_counter()
    for i in range(n_docs):
        topic = topics[i % len(topics)]
        unique_anchor = f"anchor_{i:04d}_sig_{(i * 73) % 997:03d}"
        is_superseded = (i % 6 == 5)
        valid_from = as_of_epoch - 86_400 * 30
        valid_until = (as_of_epoch - 3600) if is_superseded else None
        text = f"{topic} {unique_anchor} deterministic audit episode {i}"
        vec_i8, b_bits = _deterministic_shared_space_embed(text, dim, is_lite_query=False)
        docs.append(
            BiTemporalDocRecord(
                doc_id=f"DOC-{i:04d}",
                text=text,
                valid_from_epoch=valid_from,
                valid_until_epoch=valid_until,
                is_active=not is_superseded,
                int8_vec=vec_i8,
                binary_bits=b_bits,
            )
        )
        if not is_superseded and len(queries) < n_queries:
            queries.append(f"{unique_anchor} {topic}")
            gold_doc_for_query.append(f"DOC-{i:04d}")
    index_decision = guard.evaluate_embedding_call(
        endpoint=VoyageEndpoint.SYNC_EMBEDDINGS.value,
        model="voyage-4-large",
        input_type="document",
        output_dimension=dim,
        output_dtype="int8",
        list_length=min(1000, n_docs),
        request_tokens=n_docs * 48,
    )
    t_idx_ms = (time.perf_counter() - t_idx_start) * 1000.0
    assert index_decision.allowed

    active_docs = [
        d for d in docs
        if d.is_active and d.valid_from_epoch <= as_of_epoch and (d.valid_until_epoch is None or as_of_epoch < d.valid_until_epoch)
    ]
    stale_leaks = 0
    hits_at_1 = 0
    hits_at_10 = 0
    rr_sum = 0.0

    t_q_start = time.perf_counter()
    for q_idx, q_text in enumerate(queries):
        q_dec = guard.evaluate_embedding_call(
            endpoint=VoyageEndpoint.SYNC_EMBEDDINGS.value,
            model="voyage-4-lite",
            input_type="query",
            output_dimension=dim,
            output_dtype="int8",
            list_length=1,
            request_tokens=16,
        )
        assert q_dec.allowed
        q_i8, q_bits = _deterministic_shared_space_embed(q_text, dim, is_lite_query=True)
        q_terms = set(q_text.lower().split())

        hamming_ranked = sorted(
            active_docs,
            key=lambda d: (d.binary_bits ^ q_bits).bit_count(),
        )[:40]
        dense_scored = sorted(
            hamming_ranked,
            key=lambda d: sum(a * b for a, b in zip(d.int8_vec, q_i8)),
            reverse=True,
        )
        lex_scored = sorted(
            active_docs,
            key=lambda d: len(q_terms.intersection(d.text.lower().split())),
            reverse=True,
        )[:40]

        rrf_scores: Dict[str, float] = {}
        for rank, d in enumerate(dense_scored, start=1):
            rrf_scores[d.doc_id] = rrf_scores.get(d.doc_id, 0.0) + 1.0 / (60.0 + rank)
        for rank, d in enumerate(lex_scored, start=1):
            rrf_scores[d.doc_id] = rrf_scores.get(d.doc_id, 0.0) + 1.0 / (60.0 + rank)

        top10 = [doc_id for doc_id, _ in sorted(rrf_scores.items(), key=lambda kv: kv[1], reverse=True)[:10]]
        for doc_id in top10:
            idx_num = int(doc_id.split("-")[1])
            if idx_num % 6 == 5:
                stale_leaks += 1
        gold = gold_doc_for_query[q_idx]
        if top10 and top10[0] == gold:
            hits_at_1 += 1
        if gold in top10:
            hits_at_10 += 1
            rr_sum += 1.0 / (top10.index(gold) + 1)
    t_q_ms = (time.perf_counter() - t_q_start) * 1000.0

    float32_bytes_per_doc = dim * 4
    int8_plus_bin_bytes_per_doc = dim + (dim // 8)
    return {
        "n_docs_total": n_docs,
        "n_docs_active_bitemporal": len(active_docs),
        "n_queries": len(queries),
        "dimension": dim,
        "recall_at_1": round(hits_at_1 / float(len(queries)), 4),
        "recall_at_10": round(hits_at_10 / float(len(queries)), 4),
        "mrr_at_10": round(rr_sum / float(len(queries)), 4),
        "superseded_temporal_leaks": stale_leaks,
        "index_build_ms": round(t_idx_ms, 3),
        "mean_query_ms": round(t_q_ms / float(len(queries)), 4),
        "storage_compression_ratio": round(float32_bytes_per_doc / float(int8_plus_bin_bytes_per_doc), 4),
        "billed_usd_str": "0.0000 USD",
        "used_large_tokens": guard.used_large_tokens,
        "used_lite_tokens": guard.used_lite_tokens,
    }


@dataclass(frozen=True)
class EscrowLedgerEntry:
    program_code: str
    provider_name: str
    raw_available_micro_usd: int
    settled_micro_usd: int
    expires_epoch_day: int
    grant_verified: bool
    solo_tr_eligible: bool
    card_free_or_approved: bool
    disqualification_reason: str = ""


PG17_LIVE_ESCROW_SNAPSHOT_20261203: Tuple[EscrowLedgerEntry, ...] = (
    EscrowLedgerEntry("AWS-ACTIVATE-07", "AWS Activate Founders", 1_000_000_000, 0, 21140, False, False, False, "UNGRANTED_REQUIRES_ORG_ID"),
    EscrowLedgerEntry("DEEPGRAM-STARTUPS-04", "Deepgram Startup Program", 10_000_000_000, 0, 21140, False, False, False, "UNGRANTED_STARTUP_ENTITY_ONLY"),
    EscrowLedgerEntry("GCP-STARTUPS-01", "Google for Startups Cloud", 2_000_000_000, 0, 21140, False, False, False, "UNGRANTED_COMPANY_DOMAIN_REQUIRED"),
    EscrowLedgerEntry("MODAL-STARTUPS-03", "Modal Compute Credits", 10_000_000_000, 0, 21140, False, False, False, "UNGRANTED_VC_PARTNER_AND_CARD_WALL"),
    EscrowLedgerEntry("MS-FOUNDERS-02", "Microsoft Founders Hub", 5_000_000_000, 0, 21140, False, False, False, "UNGRANTED_LEGAL_ENTITY_AND_CARD_REQUIRED"),
    EscrowLedgerEntry("CLOUDFLARE-STARTUPS-06", "Cloudflare for Startups", 10_000_000_000, 0, 21140, False, False, False, "UNGRANTED_COMPANY_REQUIRED"),
    EscrowLedgerEntry("STRIPE-FINTECH-08", "Stripe Atlas Fee Credits", 6_500_000_000, 0, 21140, False, False, False, "UNGRANTED_US_LLC_FEE_WAIVER_ONLY"),
    EscrowLedgerEntry("ANTHROPIC-STARTUPS-05", "Anthropic Claude for Startups", 2_000_000_000, 0, 21140, False, False, False, "UNGRANTED_VC_PARTNER_REQUIRED"),
    EscrowLedgerEntry("ELEVENLABS-GRANTS-09", "ElevenLabs Startup Grants", 4_500_000_000, 0, 21140, False, False, False, "UNGRANTED_COMPANY_DOMAIN_REQUIRED"),
    EscrowLedgerEntry("OPENAI-OSS-10", "OpenAI Research Grants", 1_000_000_000, 0, 21030, False, False, False, "SOLO_INELIGIBLE_ACADEMIC_NONPROFIT_ONLY"),
    EscrowLedgerEntry("GCP-TRIAL-01EA77", "Google Cloud Free Trial", 300_000_000, 0, 20852, True, True, True, "ACTIVE_VERIFIED_VM_COMMITTED"),
)


def verified_spendable_micro_usd(entry: EscrowLedgerEntry, now_epoch_day: int) -> int:
    """Exact Python counterpart of `DriftWatchVoyage4EscrowBreaker.verifiedSpendableMicroUsd`."""
    if not _is_strict_int(now_epoch_day) or now_epoch_day < 0:
        raise ValueError("now_epoch_day must be a non-negative strict integer")
    if (
        not entry.grant_verified
        or not entry.solo_tr_eligible
        or not entry.card_free_or_approved
        or entry.expires_epoch_day <= now_epoch_day
    ):
        return 0
    lock80_cap = (entry.raw_available_micro_usd * 80) // 100
    if entry.settled_micro_usd >= lock80_cap:
        return 0
    return lock80_cap - entry.settled_micro_usd


def audit_escrow_credit_ledger(
    entries: Sequence[EscrowLedgerEntry] = PG17_LIVE_ESCROW_SNAPSHOT_20261203,
    now_epoch_day: int = 20790,
) -> Dict[str, object]:
    raw_total = 0
    quarantined_phantom = 0
    verified_lock80_spendable = 0
    quarantined_codes: List[str] = []
    verified_codes: List[str] = []

    for e in entries:
        raw_total += e.raw_available_micro_usd
        spendable = verified_spendable_micro_usd(e, now_epoch_day)
        if spendable == 0:
            quarantined_phantom += e.raw_available_micro_usd
            quarantined_codes.append(e.program_code)
        else:
            verified_lock80_spendable += spendable
            verified_codes.append(e.program_code)

    return {
        "raw_total_micro_usd": raw_total,
        "quarantined_phantom_micro_usd": quarantined_phantom,
        "verified_lock80_spendable_micro_usd": verified_lock80_spendable,
        "quarantined_phantom_usd_str": f"{quarantined_phantom / 1_000_000:.4f} USD",
        "verified_lock80_spendable_usd_str": f"{verified_lock80_spendable / 1_000_000:.4f} USD",
        "quarantined_count": len(quarantined_codes),
        "verified_count": len(verified_codes),
        "quarantined_codes": tuple(quarantined_codes),
        "verified_codes": tuple(verified_codes),
    }


@dataclass(frozen=True)
class BreakerSyncResult:
    new_state: BreakerState
    tripped_at_epoch: Optional[int]
    last_error_kind: Optional[str]
    preserved_existing_trip: bool
    cleared_on_recovery: bool


def is_tripped_breaker_state(state: BreakerState) -> bool:
    return state in (BreakerState.QUARANTINE, BreakerState.MODE_DOWNGRADED)


def resolve_breaker_sync_timestamps(
    *,
    prev_state: BreakerState,
    prev_tripped_at_epoch: Optional[int],
    prev_cooldown_until_epoch: int,
    prev_error_kind: Optional[str],
    new_state: BreakerState,
    now_epoch: int,
    new_cooldown_until_epoch: int,
    new_error_kind: Optional[str],
) -> BreakerSyncResult:
    """Idempotent state-transition resolver fixing Bug A (overwrite) and Bug B (stale COALESCE)."""
    for name, val in (
        ("prev_cooldown_until_epoch", prev_cooldown_until_epoch),
        ("now_epoch", now_epoch),
        ("new_cooldown_until_epoch", new_cooldown_until_epoch),
    ):
        if not _is_strict_int(val) or val < 0:
            raise ValueError(f"{name} must be a non-negative strict integer")
    if prev_tripped_at_epoch is not None and (not _is_strict_int(prev_tripped_at_epoch) or prev_tripped_at_epoch < 0):
        raise ValueError("prev_tripped_at_epoch must be None or non-negative strict integer")

    if not is_tripped_breaker_state(new_state):
        return BreakerSyncResult(
            new_state=new_state,
            tripped_at_epoch=None,
            last_error_kind=None,
            preserved_existing_trip=False,
            cleared_on_recovery=(prev_tripped_at_epoch is not None),
        )

    if is_tripped_breaker_state(prev_state) and prev_tripped_at_epoch is not None:
        if prev_cooldown_until_epoch < new_cooldown_until_epoch:
            return BreakerSyncResult(
                new_state=new_state,
                tripped_at_epoch=now_epoch,
                last_error_kind=new_error_kind or prev_error_kind,
                preserved_existing_trip=False,
                cleared_on_recovery=False,
            )
        return BreakerSyncResult(
            new_state=new_state,
            tripped_at_epoch=prev_tripped_at_epoch,
            last_error_kind=new_error_kind if new_error_kind is not None else prev_error_kind,
            preserved_existing_trip=True,
            cleared_on_recovery=False,
        )

    return BreakerSyncResult(
        new_state=new_state,
        tripped_at_epoch=now_epoch,
        last_error_kind=new_error_kind or prev_error_kind,
        preserved_existing_trip=False,
        cleared_on_recovery=False,
    )


def verify_voyage4_guard_ast_and_opsec() -> Dict[str, object]:
    src = inspect.getsource(voyage4_escrow_breaker_gate5_bps)
    tree = ast.parse(src)
    forbidden_ast_types = (
        ast.Call, ast.Attribute, ast.Subscript, ast.For, ast.While, ast.AsyncFor,
        ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp,
        ast.Import, ast.ImportFrom, ast.Lambda, ast.Try, ast.With, ast.Raise, ast.FloorDiv,
    )
    forb_nodes = [type(n).__name__ for n in ast.walk(tree) if isinstance(n, forbidden_ast_types)]
    co = voyage4_escrow_breaker_gate5_bps.__code__
    forbidden_ops = {
        "CALL", "CALL_FUNCTION", "CALL_METHOD", "LOAD_ATTR", "LOAD_GLOBAL",
        "BINARY_SUBSCR", "GET_ITER", "FOR_ITER", "IMPORT_NAME",
    }
    forb_ops = [ins.opname for ins in dis.get_instructions(co) if ins.opname in forbidden_ops]
    with open(__file__, "rb") as fh:
        chr36_count = fh.read().count(bytes([36]))
    return {
        "co_names": co.co_names,
        "forb_ast_count": len(forb_nodes),
        "forb_ops_count": len(forb_ops),
        "chr36_count": chr36_count,
    }
