# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Gemini API Dec 1 / Dec 3 / Dec 15, 2026 Deprecation, Silent Redirect, Contributor Tier,
Thinking-Token Spend Ceiling, and Interactions API system_input Cache-Preservation Guard.

Grounded in primary Google AI Studio changelog & pricing pages verified 2026-12-04:
- https://ai.google.dev/gemini-api/docs/changelog#12-01-2026
- https://ai.google.dev/gemini-api/docs/changelog#12-03-2026
- https://ai.google.dev/gemini-api/docs/pricing

Dependencies: Python standard library only.
Currency rule: USD / micro-USD only; zero ASCII-36 characters.
"""

from __future__ import annotations

from dataclasses import dataclass
import random
from typing import Dict, Optional

GEMINI_NOV30_INTRO_END_EPOCH_UTC: int = 1796083200  # 2026-12-01T00:00:00Z
GEMINI_DEC03_SYSTEM_INPUT_EPOCH_UTC: int = 1796256000  # 2026-12-03T00:00:00Z
GEMINI_ARGON_DEC15_REDIRECT_EPOCH_UTC: int = 1797292800  # 2026-12-15T00:00:00Z
GEMINI_DEC18_PREVIEW_TTS_SHUTDOWN_EPOCH_UTC: int = 1797552000  # 2026-12-18T00:00:00Z
GEMINI_JAN01_FLASH_2X_EPOCH_UTC: int = 1798761600  # 2027-01-01T00:00:00Z

HYDROGEN_STD_INPUT_MICRO_USD_PER_1M: int = 500_000  # 0.50 USD / 1M
HYDROGEN_STD_CACHED_MICRO_USD_PER_1M: int = 50_000  # 0.05 USD / 1M
HYDROGEN_STD_OUTPUT_MICRO_USD_PER_1M: int = 3_000_000  # 3.00 USD / 1M

PREVIEW_TTS_DEC18_SHUTDOWN_MODELS = frozenset(
    {
        "gemini-3.1-flash-tts-preview",
        "gemini-2.5-flash-preview-tts",
        "gemini-2.5-pro-preview-tts",
    }
)

CARBON_STD_INPUT_MICRO_USD_PER_1M: int = 4_000_000  # 4.00 USD / 1M
CARBON_STD_CACHED_MICRO_USD_PER_1M: int = 200_000  # 0.20 USD / 1M (20x lower than uncached)
CARBON_STD_OUTPUT_MICRO_USD_PER_1M: int = 20_000_000  # 20.00 USD / 1M (incl. thinking tokens)

NEON_STD_INPUT_MICRO_USD_PER_1M: int = 3_000_000  # 3.00 USD / 1M
NEON_STD_CACHED_MICRO_USD_PER_1M: int = 150_000  # 0.15 USD / 1M
NEON_STD_OUTPUT_MICRO_USD_PER_1M: int = 15_000_000  # 15.00 USD / 1M

CARBON_REDIRECT_MIN_TIMEOUT_MS: int = 30_000
DEFAULT_MAX_BUDGET_OUTPUT_TOKENS: int = 16_384
ALLOWED_THINKING_LEVELS = frozenset({"MINIMAL", "LOW", "MEDIUM", "HIGH"})


def _require_strict_nonneg_int(val: object, name: str) -> int:
    if type(val) is not int:
        raise TypeError(f"{name} must be strict int, got {type(val).__name__}")
    if val < 0:
        raise ValueError(f"{name} must be >= 0, got {val}")
    return val


def _require_strict_pos_int(val: object, name: str) -> int:
    v = _require_strict_nonneg_int(val, name)
    if v <= 0:
        raise ValueError(f"{name} must be >= 1, got {v}")
    return v


def _ceil_div_1m(numerator: int) -> int:
    if numerator <= 0:
        return 0
    return (numerator + 999_999) // 1_000_000


@dataclass(frozen=True)
class GeminiRedirectGuardDecision:
    allowed: bool
    effective_model: str
    reason_code: str
    worst_case_cost_micro_usd: int
    neon_alternative_cost_micro_usd: int
    contributor_tier_lost: bool
    silent_flash_downgrade: bool


@dataclass(frozen=True)
class SystemInputCacheAudit:
    system_input_supported: bool
    resend_prefix_cost_micro_usd: int
    system_input_cached_cost_micro_usd: int
    saved_micro_usd: int


def gemini4_dec15_redirect_zero_cash_gate_bps(b1, b2, b3, b4, b5):
    """Pure-AST 5-slot supermodular health gate for Gemini 4 Dec 2026 transitions.

    Satisfies __code__.co_names == () with zero Call/Attribute/Subscript/FloorDiv/Loop/Try nodes.
    Error codes:
      -35000: non-int type (bool, None, float, IntEnum, int subclass, spoof object)
      -31000: out-of-domain input outside [0, 100]
      -27000: below safety floor (< 60)
    Valid active range [60..100]^5 maps strictly monotonically and supermodularly into [63000..99000] bps.
    """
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
    linear_bps = 25 * u1 + 23 * u2 + 19 * u3 + 18 * u4 + 15 * u5
    cross_bps = 2 * (
        u1 * u2
        + u1 * u3
        + u1 * u4
        + u1 * u5
        + u2 * u3
        + u2 * u4
        + u2 * u5
        + u3 * u4
        + u3 * u5
        + u4 * u5
    )
    return 63000 + linear_bps + cross_bps


def normalize_gemini_model_id(raw_model: str) -> str:
    """Strips official Google REST `models/` prefix and whitespace cleanly."""
    if not isinstance(raw_model, str):
        raise TypeError("raw_model must be str")
    cleaned = raw_model.strip().lower()
    if cleaned.startswith("models/"):
        cleaned = cleaned[len("models/") :].strip()
    return cleaned


def compute_gemini3_flash_paid_cost_micro_usd(
    now_epoch_utc: int,
    uncached_input_tokens: int,
    cached_input_tokens: int,
    output_including_thinking_tokens: int,
) -> int:
    """Computes paid gemini-3.8-flash / gemini-3.6-flash micro-USD across the 2027-01-01 2x tariff cliff."""
    ep = _require_strict_nonneg_int(now_epoch_utc, "now_epoch_utc")
    u_in = _require_strict_nonneg_int(uncached_input_tokens, "uncached_input_tokens")
    c_in = _require_strict_nonneg_int(cached_input_tokens, "cached_input_tokens")
    out_tok = _require_strict_nonneg_int(
        output_including_thinking_tokens, "output_including_thinking_tokens"
    )
    doubled = ep >= GEMINI_JAN01_FLASH_2X_EPOCH_UTC
    in_rate = 500_000 if doubled else 250_000
    cache_rate = 50_000 if doubled else 25_000
    out_rate = 3_000_000 if doubled else 1_500_000
    return _ceil_div_1m(u_in * in_rate + c_in * cache_rate + out_tok * out_rate)


def compute_gemini4_standard_cost_micro_usd(
    model_family: str,
    uncached_input_tokens: int,
    cached_input_tokens: int,
    output_including_thinking_tokens: int,
) -> int:
    """Computes exact ceil micro-USD under post-Nov-30-2026 standard Gemini 4 pricing."""
    u_in = _require_strict_nonneg_int(uncached_input_tokens, "uncached_input_tokens")
    c_in = _require_strict_nonneg_int(cached_input_tokens, "cached_input_tokens")
    out_tok = _require_strict_nonneg_int(
        output_including_thinking_tokens, "output_including_thinking_tokens"
    )
    if not isinstance(model_family, str):
        raise TypeError("model_family must be str")
    fam = normalize_gemini_model_id(model_family)
    if fam in ("gemini-4-carbon", "gemini-4-argon", "carbon", "argon") or fam.startswith(
        ("gemini-4-carbon-", "gemini-4-argon-")
    ):
        num = (
            u_in * CARBON_STD_INPUT_MICRO_USD_PER_1M
            + c_in * CARBON_STD_CACHED_MICRO_USD_PER_1M
            + out_tok * CARBON_STD_OUTPUT_MICRO_USD_PER_1M
        )
        return _ceil_div_1m(num)
    if fam in ("gemini-4-neon", "neon") or fam.startswith("gemini-4-neon-"):
        num = (
            u_in * NEON_STD_INPUT_MICRO_USD_PER_1M
            + c_in * NEON_STD_CACHED_MICRO_USD_PER_1M
            + out_tok * NEON_STD_OUTPUT_MICRO_USD_PER_1M
        )
        return _ceil_div_1m(num)
    if fam in ("gemini-4-hydrogen", "hydrogen") or fam.startswith("gemini-4-hydrogen-"):
        num = (
            u_in * HYDROGEN_STD_INPUT_MICRO_USD_PER_1M
            + c_in * HYDROGEN_STD_CACHED_MICRO_USD_PER_1M
            + out_tok * HYDROGEN_STD_OUTPUT_MICRO_USD_PER_1M
        )
        return _ceil_div_1m(num)
    raise ValueError(f"unsupported Gemini 4 pricing family: {model_family}")


def evaluate_gemini_dec2026_model_route(
    requested_model: str,
    now_epoch_utc: int,
    uncached_input_tokens: int = 0,
    cached_input_tokens: int = 0,
    max_output_tokens: int = 0,
    thinking_level: Optional[str] = None,
    client_timeout_ms: int = 0,
    is_contributor_tier: bool = False,
    has_paid_billing: bool = False,
    zero_cash_strict: bool = True,
    strict_non_flash: bool = True,
    max_budget_output_tokens: int = DEFAULT_MAX_BUDGET_OUTPUT_TOKENS,
) -> GeminiRedirectGuardDecision:
    """Enforces Dec 1 silent Flash downgrade, Dec 15 Argon->Carbon redirect, Contributor Tier & thinking bounds."""
    if not isinstance(requested_model, str):
        raise TypeError("requested_model must be str")
    now_ep = _require_strict_nonneg_int(now_epoch_utc, "now_epoch_utc")
    u_in = _require_strict_nonneg_int(uncached_input_tokens, "uncached_input_tokens")
    c_in = _require_strict_nonneg_int(cached_input_tokens, "cached_input_tokens")
    max_out = _require_strict_nonneg_int(max_output_tokens, "max_output_tokens")
    timeout_ms = _require_strict_nonneg_int(client_timeout_ms, "client_timeout_ms")
    budget_out = _require_strict_pos_int(max_budget_output_tokens, "max_budget_output_tokens")
    for fname, fval in (
        ("is_contributor_tier", is_contributor_tier),
        ("has_paid_billing", has_paid_billing),
        ("zero_cash_strict", zero_cash_strict),
        ("strict_non_flash", strict_non_flash),
    ):
        if type(fval) is not bool:
            raise TypeError(f"{fname} must be strict bool")

    req = normalize_gemini_model_id(requested_model)

    # 0) Dec 18, 2026 preview TTS shutdown -> migrate to gemini-3.8-flash-tts
    if req in PREVIEW_TTS_DEC18_SHUTDOWN_MODELS and now_ep >= GEMINI_DEC18_PREVIEW_TTS_SHUTDOWN_EPOCH_UTC:
        return GeminiRedirectGuardDecision(
            False, "gemini-3.8-flash-tts", "BLOCKED_PREVIEW_TTS_SHUTDOWN_DEC18", 0, 0, False, False
        )

    # 0b) Dec 3, 2026 gemini-omni-1.1-flash -> gemini-omni-1.2-flash paid redirect
    if req in ("gemini-omni-1.1-flash", "gemini-omni-1.2-flash"):
        eff_omni = (
            "gemini-omni-1.2-flash"
            if (req == "gemini-omni-1.2-flash" or now_ep >= GEMINI_DEC03_SYSTEM_INPUT_EPOCH_UTC)
            else "gemini-omni-1.1-flash"
        )
        if strict_non_flash:
            return GeminiRedirectGuardDecision(
                False, eff_omni, "BLOCKED_NON_FLASH_POLICY", 0, 0, False, False
            )
        if zero_cash_strict or not has_paid_billing:
            return GeminiRedirectGuardDecision(
                False, eff_omni, "BLOCKED_PAID_ONLY_MODEL_ZERO_CASH_STRICT", 0, 0, False, False
            )
        if max_out <= 0 or max_out > budget_out:
            return GeminiRedirectGuardDecision(
                False, eff_omni, "BLOCKED_MISSING_MAX_OUTPUT_TOKENS", 0, 0, False, False
            )
        return GeminiRedirectGuardDecision(
            True, eff_omni, "OK_PAID_OMNI_BOUNDED", 0, 0, False, False
        )

    # 1) Dec 1, 2026 silent Flash / Flash-Lite downgrades on gemini-2.5-pro and gemini-2.5-flash
    if req == "gemini-2.5-pro" and now_ep >= GEMINI_NOV30_INTRO_END_EPOCH_UTC:
        if strict_non_flash:
            return GeminiRedirectGuardDecision(
                False, "gemini-3.8-flash", "BLOCKED_SILENT_FLASH_DOWNGRADE_DEC01", 0, 0, False, True
            )
        return GeminiRedirectGuardDecision(
            True, "gemini-3.8-flash", "REDIRECTED_TO_38_FLASH", 0, 0, False, True
        )
    if req == "gemini-2.5-flash" and now_ep >= GEMINI_NOV30_INTRO_END_EPOCH_UTC:
        if strict_non_flash:
            return GeminiRedirectGuardDecision(
                False,
                "gemini-3.5-flash-lite",
                "BLOCKED_SILENT_FLASH_LITE_DOWNGRADE_DEC01",
                0,
                0,
                False,
                True,
            )
        return GeminiRedirectGuardDecision(
            True, "gemini-3.5-flash-lite", "REDIRECTED_TO_35_FLASH_LITE", 0, 0, False, True
        )

    # 2) Idempotent Free-tier / Redirect-target models (Hydrogen, Gemma 3, 3.8/3.6 Flash, 3.5/2.5 Flash-Lite)
    if req.startswith("gemini-4-hydrogen"):
        if zero_cash_strict or not has_paid_billing:
            return GeminiRedirectGuardDecision(
                True, "gemini-4-hydrogen", "OK_FREE_TIER_ELIGIBLE", 0, 0, False, False
            )
        if max_out <= 0 or max_out > budget_out:
            return GeminiRedirectGuardDecision(
                False,
                "gemini-4-hydrogen",
                "BLOCKED_MISSING_MAX_OUTPUT_TOKENS",
                0,
                0,
                False,
                False,
            )
        hyd_cost = compute_gemini4_standard_cost_micro_usd("gemini-4-hydrogen", u_in, c_in, max_out)
        neon_alt = compute_gemini4_standard_cost_micro_usd("gemini-4-neon", u_in, c_in, max_out)
        return GeminiRedirectGuardDecision(
            True, "gemini-4-hydrogen", "OK_PAID_GEMINI4_BOUNDED", hyd_cost, neon_alt, False, False
        )

    if req in (
        "gemma-3-27b-it",
        "gemini-2.5-flash-lite",
        "gemini-3.5-flash-lite",
        "gemini-3.8-flash",
        "gemini-3.6-flash",
    ):
        if strict_non_flash and "flash" in req:
            return GeminiRedirectGuardDecision(
                False, req, "BLOCKED_NON_FLASH_POLICY", 0, 0, False, False
            )
        if has_paid_billing and (not zero_cash_strict) and req in ("gemini-3.8-flash", "gemini-3.6-flash"):
            if max_out <= 0 or max_out > budget_out:
                return GeminiRedirectGuardDecision(
                    False, req, "BLOCKED_MISSING_MAX_OUTPUT_TOKENS", 0, 0, False, False
                )
            fl_cost = compute_gemini3_flash_paid_cost_micro_usd(now_ep, u_in, c_in, max_out)
            neon_alt = compute_gemini4_standard_cost_micro_usd("gemini-4-neon", u_in, c_in, max_out)
            code = (
                "OK_PAID_FLASH_JAN2027_2X_TARIFF"
                if now_ep >= GEMINI_JAN01_FLASH_2X_EPOCH_UTC
                else "OK_PAID_FLASH_PRE_JAN2027_TARIFF"
            )
            return GeminiRedirectGuardDecision(
                True, req, code, fl_cost, neon_alt, False, False
            )
        return GeminiRedirectGuardDecision(True, req, "OK_FREE_TIER_ELIGIBLE", 0, 0, False, False)

    # 3) Gemini 4 Argon / Carbon / Neon
    is_argon = req.startswith("gemini-4-argon")
    is_carbon = req.startswith("gemini-4-carbon")
    is_neon = req.startswith("gemini-4-neon")
    if not (is_argon or is_carbon or is_neon):
        return GeminiRedirectGuardDecision(
            False, req, "UNSUPPORTED_GEMINI_MODEL", 0, 0, False, False
        )

    redirected_to_carbon = is_argon and now_ep >= GEMINI_ARGON_DEC15_REDIRECT_EPOCH_UTC
    effective = "gemini-4-carbon" if (is_carbon or redirected_to_carbon) else ("gemini-4-neon" if is_neon else "gemini-4-argon")

    # Contributor Tier on Argon does NOT transfer automatically through Dec 15 Carbon redirect
    if is_contributor_tier:
        if is_argon and now_ep < GEMINI_ARGON_DEC15_REDIRECT_EPOCH_UTC:
            return GeminiRedirectGuardDecision(
                True, effective, "OK_PRE_DEC15_ARGON_CONTRIBUTOR_TIER", 0, 0, False, False
            )
        if redirected_to_carbon:
            return GeminiRedirectGuardDecision(
                False,
                effective,
                "BLOCKED_CONTRIBUTOR_TIER_NOT_TRANSFERRED_DEC15",
                0,
                0,
                True,
                False,
            )

    # Neither Argon, Carbon, nor Neon is on the Free tier -> block under zero_cash_strict
    if zero_cash_strict or not has_paid_billing:
        return GeminiRedirectGuardDecision(
            False,
            effective,
            "BLOCKED_PAID_ONLY_MODEL_ZERO_CASH_STRICT",
            0,
            0,
            False,
            False,
        )

    # Paid Carbon / Argon->Carbon redirect requires bounded thinking_level, max_output_tokens, and >=30s timeout
    norm_think = thinking_level.strip().upper() if isinstance(thinking_level, str) else ""
    if effective == "gemini-4-carbon":
        if norm_think not in ALLOWED_THINKING_LEVELS or max_out <= 0 or max_out > budget_out:
            return GeminiRedirectGuardDecision(
                False,
                effective,
                "BLOCKED_UNBOUNDED_CARBON_THINKING_TOKENS",
                0,
                0,
                False,
                False,
            )
        if timeout_ms < CARBON_REDIRECT_MIN_TIMEOUT_MS:
            return GeminiRedirectGuardDecision(
                False,
                effective,
                "BLOCKED_CARBON_TIMEOUT_BELOW_30S",
                0,
                0,
                False,
                False,
            )
    elif max_out <= 0 or max_out > budget_out:
        return GeminiRedirectGuardDecision(
            False, effective, "BLOCKED_MISSING_MAX_OUTPUT_TOKENS", 0, 0, False, False
        )

    fam_cost = compute_gemini4_standard_cost_micro_usd(effective, u_in, c_in, max_out)
    neon_cost = compute_gemini4_standard_cost_micro_usd("gemini-4-neon", u_in, c_in, max_out)
    code = "OK_PAID_CARBON_BOUNDED_REDIRECT" if redirected_to_carbon else "OK_PAID_GEMINI4_BOUNDED"
    return GeminiRedirectGuardDecision(
        True, effective, code, fam_cost, neon_cost, False, False
    )


def evaluate_interactions_system_input_cache_savings(
    model_id: str,
    now_epoch_utc: int,
    prefix_tokens: int,
    turns: int,
) -> SystemInputCacheAudit:
    """Quantifies Dec 3, 2026 Interactions API system_input cache preservation vs full prefix resend."""
    if not isinstance(model_id, str):
        raise TypeError("model_id must be str")
    now_ep = _require_strict_nonneg_int(now_epoch_utc, "now_epoch_utc")
    pref = _require_strict_nonneg_int(prefix_tokens, "prefix_tokens")
    n_turns = _require_strict_pos_int(turns, "turns")
    m = model_id.strip().lower()
    supported = (
        now_ep >= GEMINI_DEC03_SYSTEM_INPUT_EPOCH_UTC
        and m in ("gemini-4-carbon", "gemini-4-neon", "gemini-4-hydrogen")
    )
    if m == "gemini-4-neon":
        in_rate, cache_rate = NEON_STD_INPUT_MICRO_USD_PER_1M, NEON_STD_CACHED_MICRO_USD_PER_1M
    else:
        in_rate, cache_rate = CARBON_STD_INPUT_MICRO_USD_PER_1M, CARBON_STD_CACHED_MICRO_USD_PER_1M

    resend_num = n_turns * pref * in_rate
    resend_cost = _ceil_div_1m(resend_num)
    if not supported or n_turns == 1:
        return SystemInputCacheAudit(supported, resend_cost, resend_cost, 0)
    cached_num = pref * in_rate + (n_turns - 1) * pref * cache_rate
    cached_cost = _ceil_div_1m(cached_num)
    return SystemInputCacheAudit(
        True, resend_cost, cached_cost, max(0, resend_cost - cached_cost)
    )


def run_crn500_gemini4_dec15_redirect_ablation(seeds: int = 500) -> Dict[str, object]:
    """500-seed CRN ablation comparing unguarded Argon/2.5 callers vs Dec-15 Redirect Guard."""
    n_seeds = _require_strict_pos_int(seeds, "seeds")
    unguarded_contributor_paid_spills = 0
    guarded_contributor_paid_spills = 0
    unguarded_silent_flash_downgrades = 0
    guarded_silent_flash_downgrades = 0
    unguarded_carbon_thinking_micro_usd = 0
    guarded_bounded_micro_usd = 0
    neon_migrated_micro_usd = 0

    post_dec15_ep = GEMINI_ARGON_DEC15_REDIRECT_EPOCH_UTC + 3600

    for i in range(n_seeds):
        rng = random.Random(20261215 + i)
        u_in = rng.randint(4_000, 30_000)
        c_in = rng.randint(10_000, 80_000)
        unbounded_thinking_out = rng.randint(18_000, 48_000)
        bounded_out = min(unbounded_thinking_out, 8_192)

        # Case A: Contributor Tier caller on gemini-4-argon with fallback billing card after Dec 15
        if rng.random() < 0.35:
            unguarded_contributor_paid_spills += 1
            dec_contrib = evaluate_gemini_dec2026_model_route(
                requested_model="gemini-4-argon",
                now_epoch_utc=post_dec15_ep,
                uncached_input_tokens=u_in,
                cached_input_tokens=c_in,
                max_output_tokens=bounded_out,
                thinking_level="MEDIUM",
                client_timeout_ms=45_000,
                is_contributor_tier=True,
                has_paid_billing=True,
                zero_cash_strict=False,
            )
            if dec_contrib.allowed:
                guarded_contributor_paid_spills += 1

        # Case B: Legacy gemini-2.5-pro caller after Dec 1
        if rng.random() < 0.30:
            unguarded_silent_flash_downgrades += 1
            dec_25 = evaluate_gemini_dec2026_model_route(
                requested_model="gemini-2.5-pro",
                now_epoch_utc=post_dec15_ep,
                strict_non_flash=True,
            )
            if dec_25.allowed:
                guarded_silent_flash_downgrades += 1

        # Case C: Paid Argon->Carbon redirect with unbounded thinking vs bounded Carbon / Neon
        unguarded_carbon_thinking_micro_usd += compute_gemini4_standard_cost_micro_usd(
            "gemini-4-carbon", u_in, c_in, unbounded_thinking_out
        )
        dec_paid = evaluate_gemini_dec2026_model_route(
            requested_model="gemini-4-argon",
            now_epoch_utc=post_dec15_ep,
            uncached_input_tokens=u_in,
            cached_input_tokens=c_in,
            max_output_tokens=bounded_out,
            thinking_level="MEDIUM",
            client_timeout_ms=45_000,
            is_contributor_tier=False,
            has_paid_billing=True,
            zero_cash_strict=False,
        )
        guarded_bounded_micro_usd += dec_paid.worst_case_cost_micro_usd
        neon_migrated_micro_usd += dec_paid.neon_alternative_cost_micro_usd

    return {
        "seeds": n_seeds,
        "unguarded_contributor_paid_spills": unguarded_contributor_paid_spills,
        "guarded_contributor_paid_spills": guarded_contributor_paid_spills,
        "unguarded_silent_flash_downgrades": unguarded_silent_flash_downgrades,
        "guarded_silent_flash_downgrades": guarded_silent_flash_downgrades,
        "unguarded_carbon_thinking_usd": round(unguarded_carbon_thinking_micro_usd / 1_000_000, 4),
        "guarded_bounded_carbon_usd": round(guarded_bounded_micro_usd / 1_000_000, 4),
        "neon_migrated_usd": round(neon_migrated_micro_usd / 1_000_000, 4),
    }
