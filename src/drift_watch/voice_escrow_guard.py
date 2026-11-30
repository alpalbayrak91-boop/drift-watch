# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Exact integer micro-USD PCM16/VAD voice escrow ledger and RFC 6962 TLBV receipt verifier.

Implements the open-core verification and fail-closed budget-gating primitives backed by
``formal/DriftWatchVoiceEscrowSoundness.lean`` (15 Pure-Init Lean 4 theorems, 0 sorryAx):

- Exact integer ceiling micro-USD (1 USD = 1,000,000 uCR) PCM16 chunk billing at 16 kHz mono Int16.
- Exact integer half-up VAD active-duration rounding matching ES6 ``Math.round`` with zero banker's drift.
- Absorbing 80% Lock-80 local hard-stop ledger (``160.00 USD`` on ``200.00 USD`` free tier,
  ``960.00 USD`` on ``1,200.00 USD`` startup tier) guaranteeing ``0.0000 USD`` card overage.
- 2-leaf RFC 8785 JCS + RFC 6962 Merkle ``TLBV-*`` receipt sealing and 6-guard fail-closed verification
  (strict non-bool int/float typing, recursive raw-voice/API-token leak rejection, zero server cost,
  30% VAD duty circuit-breaker warning, and optional SVG ``drawLayer`` SHA-256 + stroke-count binding).
"""

from __future__ import annotations

import hashlib
import hmac
import json
import math
import re
from dataclasses import dataclass
from typing import Any, Dict, List, Mapping, Optional, Tuple

from .merkle_transparency import (
    EMPTY_TREE_SHA256_HEX,
    jcs_canonical_bytes,
    rfc6962_leaf_hash,
    rfc6962_node_hash,
)

BYTES_PER_SEC_PCM16_16K: int = 32_000
BYTES_PER_MIN_PCM16_16K: int = 1_920_000
TLBV_FORMAT_TAG: str = "TAHTA-FSRS5-VAD-DG-RFC6962-V2"

VOICE_TIER_STOPS_UCR: Dict[str, int] = {
    "FREE_200": 160_000_000,
    "STARTUP_1200": 960_000_000,
}

DEEPGRAM_RATES_UCR_PER_MIN: Dict[str, int] = {
    "nova3_multilingual": 5_800,
    "nova3_multi_keyterm": 7_100,
    "nova3_multi_keyterm_diar": 9_100,
}

FORBIDDEN_VOICE_FIELDS: Tuple[str, ...] = (
    "transcript",
    "raw_transcript",
    "transcript_text",
    "raw_audio",
    "audio_b64",
    "audio_base64",
    "spoken_words",
    "api_key",
    "token",
)

_ALLOWED_ZERO_COSTS = frozenset({"0.00 USD", "0.0000 USD"})
_HEX64_RE = re.compile(r"\A[0-9a-f]{64}\Z", re.ASCII)
_DRAW_LAYER_RE = re.compile(
    r"<g\b[^>]*\bid\s*=\s*['\"]drawLayer['\"][^>]*>(.*?)</g>",
    re.DOTALL | re.IGNORECASE,
)
_SVG_PRIM_RE = re.compile(
    r"<(path|line|circle|rect|ellipse|polyline|polygon)\b",
    re.IGNORECASE,
)


def _strict_int(val: Any) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise TypeError(f"Expected strict non-bool int, got {type(val).__name__}")
    return val


def _strict_num(val: Any) -> float:
    if isinstance(val, bool) or not isinstance(val, (int, float)) or not math.isfinite(val):
        raise TypeError(f"Expected finite non-bool number, got {type(val).__name__}")
    return float(val)


def ceil_pcm16_chunk_ucr(chunk_bytes: int, rate_ucr_per_min: int) -> int:
    """Exact integer ceiling micro-USD for 16 kHz mono Int16 PCM bytes (`1,920,000 B/min`)."""
    cb = _strict_int(chunk_bytes)
    rate = _strict_int(rate_ucr_per_min)
    if cb < 0 or rate < 0:
        raise ValueError("chunk_bytes and rate_ucr_per_min must be non-negative")
    if cb == 0 or rate == 0:
        return 0
    return (cb * rate + BYTES_PER_MIN_PCM16_16K - 1) // BYTES_PER_MIN_PCM16_16K


def exact_vad_active_sec(raw_audio_sec: int, vad_duty_pct: int) -> int:
    """Exact integer half-up VAD active speech seconds matching ES6 `Math.max(1, Math.round(r*v/100))`."""
    raw_s = _strict_int(raw_audio_sec)
    vad_p = _strict_int(vad_duty_pct)
    if raw_s < 1 or not (1 <= vad_p <= 100):
        raise ValueError("raw_audio_sec >= 1 and 1 <= vad_duty_pct <= 100 required")
    return max(1, (2 * raw_s * vad_p + 100) // 200)


def _merkle_2leaf_root_hex(leaf0: bytes, leaf1: bytes) -> str:
    return rfc6962_node_hash(rfc6962_leaf_hash(leaf0), rfc6962_leaf_hash(leaf1)).hex()


@dataclass
class VoiceHardStopLedger:
    """Fail-closed local micro-USD voice budget ledger with absorbing hard-stop lock."""

    tier: str = "FREE_200"
    spent_ucr: int = 0
    billed_bytes: int = 0
    locked: bool = False
    lock_reason: str = ""

    def __post_init__(self) -> None:
        if self.tier not in VOICE_TIER_STOPS_UCR:
            raise ValueError(f"Unsupported voice credit tier: {self.tier}")
        _strict_int(self.spent_ucr)
        _strict_int(self.billed_bytes)
        if not isinstance(self.locked, bool):
            raise TypeError("locked must be bool")
        if self.spent_ucr < 0 or self.billed_bytes < 0:
            raise ValueError("spent_ucr and billed_bytes must be non-negative")
        if self.spent_ucr > self.hard_stop_ucr:
            raise ValueError("Initial spent_ucr exceeds tier hard_stop_ucr")

    @property
    def hard_stop_ucr(self) -> int:
        return VOICE_TIER_STOPS_UCR[self.tier]

    def reserve_chunk(self, chunk_bytes: int, rate_ucr_per_min: int) -> bool:
        """Reserve integer ceiling uCR for a PCM16 chunk; lock fail-closed before any overage."""
        cb = _strict_int(chunk_bytes)
        rate = _strict_int(rate_ucr_per_min)
        if cb < 0 or rate < 0:
            raise ValueError("chunk_bytes and rate_ucr_per_min must be non-negative")
        if self.locked:
            return False
        delta = ceil_pcm16_chunk_ucr(cb, rate)
        stop = self.hard_stop_ucr
        if self.spent_ucr + delta > stop:
            self.locked = True
            self.lock_reason = f"EXCEEDED_{stop // 1_000_000}_USD_LOCAL_HARD_STOP"
            return False
        self.spent_ucr += delta
        self.billed_bytes += cb
        return True


def _collect_forbidden_voice_fields(node: Any, out: List[str]) -> None:
    if isinstance(node, Mapping):
        for k, v in node.items():
            kl = str(k).lower()
            if kl in FORBIDDEN_VOICE_FIELDS and kl not in out:
                out.append(kl)
            _collect_forbidden_voice_fields(v, out)
    elif isinstance(node, (list, tuple)):
        for item in node:
            _collect_forbidden_voice_fields(item, out)


def seal_voice_escrow_receipt(
    meta: Mapping[str, Any],
    *,
    server_cost_usd: str = "0.00 USD",
) -> Dict[str, Any]:
    """Seal a 2-leaf RFC 8785 JCS + RFC 6962 Merkle `TLBV-*` zero-PII voice escrow receipt."""
    meta_dict = dict(meta)
    leaf0 = jcs_canonical_bytes(meta_dict)
    leaf1 = jcs_canonical_bytes({"cost_usd": "0.00 USD", "mode": "ZERO_PII_VOICE_RECEIPT"})
    root_hex = _merkle_2leaf_root_hex(leaf0, leaf1)
    return {
        "receipt_id": "TLBV-" + root_hex[:12].upper(),
        "rfc8785_jcs": meta_dict,
        "rfc6962_merkle_root": root_hex,
        "server_cost_usd": server_cost_usd,
    }


def verify_voice_escrow_receipt(
    receipt: Any,
    *,
    svg_text: Optional[str] = None,
) -> Dict[str, Any]:
    """Fail-closed 6-guard verifier for `TLBV-*` (`TAHTA-FSRS5-VAD-DG-RFC6962-V2`) receipts."""
    if not isinstance(receipt, Mapping):
        return {
            "verified": False,
            "format": "TAHTA_VOICE_BROWSER_V2",
            "receipt_id": "",
            "merkle_valid": False,
            "receipt_id_valid": False,
            "reasons": ["TLBV_NON_MAPPING_RECEIPT"],
            "warnings": [],
            "rfc6962_merkle_root": "",
            "extra": {},
        }

    reasons: List[str] = []
    warnings: List[str] = []
    extra: Dict[str, Any] = {}
    rec_id = str(receipt.get("receipt_id", ""))
    expected_root = str(receipt.get("rfc6962_merkle_root", ""))
    meta = receipt.get("rfc8785_jcs")

    try:
        raw_str = json.dumps(dict(receipt), ensure_ascii=False)
        if chr(36) in raw_str:
            reasons.append("KURAL3_DOLLAR_SIGN_DETECTED")
    except (TypeError, ValueError):
        pass

    forb_hits: List[str] = []
    _collect_forbidden_voice_fields(receipt, forb_hits)
    if forb_hits:
        reasons.append("RAW_VOICE_TRANSCRIPT_FORBIDDEN")
        for fk in FORBIDDEN_VOICE_FIELDS:
            if fk in forb_hits:
                reasons.append(f"VOICE_FORBIDDEN_RAW_FIELD:{fk}")

    if receipt.get("server_cost_usd") not in _ALLOWED_ZERO_COSTS:
        reasons.append("TAHTA_VOICE_SERVER_COST_NONZERO")

    if not isinstance(meta, Mapping) or meta.get("format") != TLBV_FORMAT_TAG:
        reasons.append("INVALID_TAHTA_VOICE_META")
        return {
            "verified": False,
            "format": "TAHTA_VOICE_BROWSER_V2",
            "receipt_id": rec_id,
            "merkle_valid": False,
            "receipt_id_valid": False,
            "reasons": reasons,
            "warnings": warnings,
            "rfc6962_merkle_root": expected_root,
            "extra": extra,
        }

    computed_root = ""
    merkle_ok = False
    id_ok = False
    if not _HEX64_RE.fullmatch(expected_root):
        reasons.append("INVALID_MERKLE_ROOT_HEX")
        reasons.append("RFC6962_MERKLE_ROOT_MISMATCH")
    else:
        try:
            leaf0 = jcs_canonical_bytes(dict(meta))
            leaf1 = jcs_canonical_bytes({"cost_usd": "0.00 USD", "mode": "ZERO_PII_VOICE_RECEIPT"})
            computed_root = _merkle_2leaf_root_hex(leaf0, leaf1)
            merkle_ok = hmac.compare_digest(computed_root, expected_root)
            if not merkle_ok:
                reasons.append("RFC6962_MERKLE_ROOT_MISMATCH")
            id_ok = hmac.compare_digest("TLBV-" + computed_root[:12].upper(), rec_id)
            if not id_ok:
                reasons.append("RECEIPT_ID_PREFIX_MISMATCH")
        except (TypeError, ValueError):
            reasons.append("RFC8785_NAN_INF_FORBIDDEN")

    tier = str(meta.get("tier", ""))
    expected_stop = VOICE_TIER_STOPS_UCR.get(tier)
    hard_stop_ucr = -1
    spent_ucr = -1
    stroke_count = -1
    int_ok = True
    try:
        hard_stop_ucr = _strict_int(meta.get("hard_stop_ucr"))
        spent_ucr = _strict_int(meta.get("spent_ucr"))
        stroke_count = _strict_int(meta.get("stroke_count", 0))
        if "aligned_words" in meta and _strict_int(meta.get("aligned_words")) < 0:
            int_ok = False
        if "hesitation_count" in meta and _strict_int(meta.get("hesitation_count")) < 0:
            int_ok = False
    except TypeError:
        int_ok = False
    if not int_ok:
        reasons.append("TAHTA_VOICE_NON_INT_OR_BOOL")

    vad_duty_pct = -1.0
    try:
        vad_duty_pct = _strict_num(meta.get("vad_duty_pct"))
        if "s_days" in meta and _strict_num(meta.get("s_days")) < 0.1:
            reasons.append("TAHTA_VOICE_INVALID_FSRS5")
        if "d" in meta and not (1.0 <= _strict_num(meta.get("d")) <= 10.0):
            reasons.append("TAHTA_VOICE_INVALID_FSRS5")
    except TypeError:
        vad_duty_pct = -1.0
        reasons.append("TAHTA_VOICE_NON_FINITE_OR_BOOL_NUM")
        if "TAHTA_VOICE_NON_INT_OR_BOOL" not in reasons:
            reasons.append("TAHTA_VOICE_NON_INT_OR_BOOL")

    if expected_stop is None:
        reasons.append("INVALID_TAHTA_VOICE_TIER_CAP")
        reasons.append("VOICE_UNKNOWN_CREDIT_TIER")
    elif int_ok:
        if hard_stop_ucr != expected_stop:
            reasons.append("INVALID_TAHTA_VOICE_TIER_CAP")
            reasons.append("VOICE_TIER_HARD_STOP_MISMATCH")
        if spent_ucr < 0 or spent_ucr > expected_stop:
            reasons.append("TAHTA_VOICE_HARD_STOP_BREACH")
            reasons.append("VOICE_HARD_STOP_OVERAGE_BREACH")
        extra["voice_tier_util_pct"] = round((100.0 * max(0, spent_ucr)) / expected_stop, 4)

    tx_sha = str(meta.get("transcript_sha256", ""))
    if not _HEX64_RE.fullmatch(tx_sha):
        reasons.append("INVALID_TRANSCRIPT_SHA256")

    svg_sha = str(meta.get("svg_sha256", ""))
    if not _HEX64_RE.fullmatch(svg_sha):
        reasons.append("INVALID_SVG_SHA256_HEX64")

    if not (0.0 <= vad_duty_pct <= 100.0):
        reasons.append("INVALID_VAD_DUTY_PCT")
    elif vad_duty_pct > 30.0:
        warnings.append("VAD_DUTY_EXCEEDS_30PCT_BREAKER")
        warnings.append("VAD_DUTY_CYCLE_BREAKER_EXCEEDED")

    if (int_ok and stroke_count <= 0) or svg_sha == EMPTY_TREE_SHA256_HEX:
        warnings.append("EMPTY_WHITEBOARD_SUBMISSION")

    if svg_text is not None:
        m = _DRAW_LAYER_RE.search(svg_text)
        if not m:
            reasons.append("SVG_MISSING_DRAW_LAYER")
        else:
            inner = m.group(1)
            inner_sha = hashlib.sha256(inner.encode("utf-8")).hexdigest()
            if not hmac.compare_digest(inner_sha, svg_sha):
                reasons.append("SVG_DRAW_LAYER_SHA256_MISMATCH")
            if not int_ok or len(_SVG_PRIM_RE.findall(inner)) != stroke_count:
                reasons.append("SVG_STROKE_COUNT_MISMATCH")

    extra["tier"] = tier
    extra["spent_ucr"] = spent_ucr
    extra["hard_stop_ucr"] = hard_stop_ucr
    extra["vad_duty_pct"] = vad_duty_pct
    extra["zero_raw_transcript"] = len(forb_hits) == 0

    return {
        "verified": len(reasons) == 0,
        "format": "TAHTA_VOICE_BROWSER_V2",
        "receipt_id": rec_id,
        "merkle_valid": merkle_ok,
        "receipt_id_valid": id_ok,
        "reasons": reasons,
        "warnings": warnings,
        "rfc6962_merkle_root": computed_root or expected_root,
        "extra": extra,
    }
