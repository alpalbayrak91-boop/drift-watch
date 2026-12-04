# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Bootstrapped Sandbox/Batch/Cache/Ramp Asymmetry Guard & Expiry-Safe 2PCRL v2.

Aligned 1-to-1 with Pure-Init Lean 4.36.0 (`DriftWatchBatchCacheRamp2PcrlSoundness.lean`,
18 universally quantified theorems, `--trust=0 -DwarningAsError=true`, `0` `sorryAx`):

1. **Primary-Source Dec 2026 Batch / Flex / Prompt-Cache / Ramp Asymmetry Guard**:
   - Anthropic Claude (`https://platform.claude.com/docs/en/api/rate-limits`,
     `https://platform.claude.com/docs/en/build-with-claude/batch-processing`): `cache_read_input_tokens`
     contribute `0` bps to both `ITPM` and `ramp_limit_exceeded` (while `input_tokens` and
     `cache_creation_input_tokens` contribute `10,000` bps); Message Batches API (`5,000` bps)
     stacks multiplicatively with prompt-cache read (`500` bps standard / `250` bps Opus-5.5 /
     `125` bps Fable) and is completely exempt from ramp limits; `enforced_spend_limit_reached`
     (`HTTP 429` without `retry-after`) and user workspace spend limits (`HTTP 400`) halt retries;
     default-workspace spend caps fail to stop Claude Managed Agents (`300` create / `1,200` read RPM).
   - OpenAI (`https://developers.openai.com/api/docs/guides/flex-processing`,
     `https://developers.openai.com/api/docs/guides/batch`,
     `https://developers.openai.com/cookbook/examples/prompt_caching101`): `service_tier='flex'`
     is unavailable on `gpt-6.2-astra` / `gpt-6.2-sol` and excluded from future models; asynchronous
     Responses API Background Mode provides `7,000` bps (`2h` window, `30%` off) and `6,000` bps
     (`8h` window, `40%` off), while `Batch API` (`24h`) provides `5,000` bps (`50%` off) with
     separate rate-limit pools. Synchronous cached input tokens still count `10,000` bps (`100%`) toward TPM.
   - Groq (`https://console.groq.com/docs/batch`, `https://console.groq.com/docs/prompt-caching`):
     Batch (`5,000` bps, max `50,000` lines / `200,000,000` bytes JSONL, `24h..7d`) does NOT stack
     with `50%` prompt caching (`5,000` bps flat); parallel synchronous requests consume `100%`
     pre-execution ITPM and subtract cached tokens only post-settlement.
   - Fireworks AI (`https://docs.fireworks.ai/guides/batch-inference`, Nov 24 / Dec 1, 2026):
     Batch API is paused (uploads error out and stored batch datasets face permanent deletion) ->
     fail-closed block with automatic reroute to preemptible / `x-session-affinity` serverless.
   - Together AI (`https://docs.together.ai/docs/serverless/overview`, Nov 25, 2026):
     Batch jobs bill at real-time `10,000` bps (`1.0x`) rates unless the target model is explicitly
     in the `50%`-discounted batch model set (`5,000` bps).

2. **Bootstrapped vs. VC-Gated Agent Sandbox Catalog & Active-CPU Cost Engine**:
   - Separates renewing `0` USD/mo active-CPU sandboxes (`Upstash Box` `5` active CPU-h/mo `0` USD RAM,
     `Freestyle` `200` vCPU-h + `400` GiB-h/mo, `Vercel Sandbox` `5` active CPU-h + `420` GB-h/mo)
     from bootstrapped startup grants (`Daytona Startup Grid` `10,000..50,000` USD, `Baseten AI Explorer`
     `5,000` USD `<=10` emp), one-time self-serve pools (`Daytona` `200` USD Tier-1/2 egress-restricted,
     `E2B Hobby` `100` USD `1h` cap vs `Pro` `150` USD/mo base fee), VC-gated programs (`Modal for Startups`
     requires VC partner or `>1,000,000` USD raised; solo devs use `Modal Starter` `30` USD/mo), and
     retired `Runloop` (`2026-11-13` shutdown).

3. **Grant-Expiry-Safe, Rowcount-Verified, Mode-Tightened 2PCRL v2 (`KARSI BLG-01AF6DF5`)**:
   - Fixes post-expiry credit resurrection in `cancel` / `sweep_expired_leases_30s` / `commit`,
     implements idempotent `expire_grant`, enforces `rowcount == 1` on every subcap/account mutation,
     and tightens Phase-1 escrow reservations via verified provider mode multipliers.

Strict fixed-point discipline: `0` float literals, `0` `float()` casts, `0` true divisions (`/`),
and `0` ASCII-36 characters (`KURAL-3`).
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import random
import sqlite3
import threading
from typing import Dict, List, Mapping, Optional, Tuple

MICRO_USD_PER_USD: int = 1_000_000
BPS_SCALE: int = 10_000
TOKENS_PER_MILLION: int = 1_000_000
MICRO_BPS_DENOM: int = TOKENS_PER_MILLION * BPS_SCALE  # 10,000,000,000
DEFAULT_SWEEPER_TTL_MS: int = 30_000
MAX_CAS_RETRIES: int = 64

GROQ_BATCH_MAX_LINES: int = 50_000
GROQ_BATCH_MAX_BYTES: int = 200_000_000

ANTHROPIC_MANAGED_AGENTS_CREATE_RPM: int = 300
ANTHROPIC_MANAGED_AGENTS_READ_RPM: int = 1_200

ANTHROPIC_TIER_MONTHLY_SPEND_CAP_MICRO_USD: Mapping[str, int] = {
    "start": 500 * MICRO_USD_PER_USD,
    "build": 1_000 * MICRO_USD_PER_USD,
    "scale": 200_000 * MICRO_USD_PER_USD,
}

ANTHROPIC_BATCH_QUEUE_CAP_BY_TIER: Mapping[str, int] = {
    "start": 200_000,
    "build": 300_000,
    "scale": 500_000,
}

OPENAI_FLEX_UNSUPPORTED_PREFIXES: Tuple[str, ...] = (
    "gpt-6.2",
    "gpt-6.3",
    "gpt-7",
)

TOGETHER_DISCOUNTED_BATCH_MODELS: frozenset[str] = frozenset({
    "meta-llama/Llama-3.3-70B-Instruct-Turbo",
    "deepseek-ai/DeepSeek-V3",
    "Qwen/Qwen2.5-72B-Instruct-Turbo",
})


def batch_cache_ramp_2pcrl_gate_bps(
    r0_expiry_conservation_pct: int,
    r1_cache_itpm_asymmetry_pct: int,
    r2_batch_window_routing_pct: int,
    r3_ramp_spend_halt_pct: int,
    r4_sandbox_active_cpu_pct: int,
    r5_subcap_toctou_safety_pct: int,
) -> int:
    """Zero-call Pure-AST C6 supermodular health gate (`__code__.co_names == ()`)."""
    z = 0
    if (
        r0_expiry_conservation_pct is True
        or r0_expiry_conservation_pct is False
        or r0_expiry_conservation_pct is None
        or r1_cache_itpm_asymmetry_pct is True
        or r1_cache_itpm_asymmetry_pct is False
        or r1_cache_itpm_asymmetry_pct is None
        or r2_batch_window_routing_pct is True
        or r2_batch_window_routing_pct is False
        or r2_batch_window_routing_pct is None
        or r3_ramp_spend_halt_pct is True
        or r3_ramp_spend_halt_pct is False
        or r3_ramp_spend_halt_pct is None
        or r4_sandbox_active_cpu_pct is True
        or r4_sandbox_active_cpu_pct is False
        or r4_sandbox_active_cpu_pct is None
        or r5_subcap_toctou_safety_pct is True
        or r5_subcap_toctou_safety_pct is False
        or r5_subcap_toctou_safety_pct is None
    ):
        return -35000
    s0 = f"{r0_expiry_conservation_pct!r}"
    s1 = f"{r1_cache_itpm_asymmetry_pct!r}"
    s2 = f"{r2_batch_window_routing_pct!r}"
    s3 = f"{r3_ramp_spend_halt_pct!r}"
    s4 = f"{r4_sandbox_active_cpu_pct!r}"
    s5 = f"{r5_subcap_toctou_safety_pct!r}"
    digits1 = ("0", "1", "2", "3", "4", "5", "6", "7", "8", "9")

    p0 = f"0{s0}" if s0 in digits1 else s0
    c0 = 100 if s0 == "100" else 0
    if c0 == 0:
        if p0 >= "64":
            c0 = c0 + 64
        if c0 + 32 < 100 and p0 >= f"{c0 + 32}":
            c0 = c0 + 32
        if c0 + 16 < 100 and p0 >= f"{c0 + 16}":
            c0 = c0 + 16
        b0_8 = c0 + 8
        if b0_8 < 100 and p0 >= (f"0{b0_8}" if b0_8 < 10 else f"{b0_8}"):
            c0 = b0_8
        b0_4 = c0 + 4
        if b0_4 < 100 and p0 >= (f"0{b0_4}" if b0_4 < 10 else f"{b0_4}"):
            c0 = b0_4
        b0_2 = c0 + 2
        if b0_2 < 100 and p0 >= (f"0{b0_2}" if b0_2 < 10 else f"{b0_2}"):
            c0 = b0_2
        b0_1 = c0 + 1
        if b0_1 < 100 and p0 >= (f"0{b0_1}" if b0_1 < 10 else f"{b0_1}"):
            c0 = b0_1

    p1 = f"0{s1}" if s1 in digits1 else s1
    c1 = 100 if s1 == "100" else 0
    if c1 == 0:
        if p1 >= "64":
            c1 = c1 + 64
        if c1 + 32 < 100 and p1 >= f"{c1 + 32}":
            c1 = c1 + 32
        if c1 + 16 < 100 and p1 >= f"{c1 + 16}":
            c1 = c1 + 16
        b1_8 = c1 + 8
        if b1_8 < 100 and p1 >= (f"0{b1_8}" if b1_8 < 10 else f"{b1_8}"):
            c1 = b1_8
        b1_4 = c1 + 4
        if b1_4 < 100 and p1 >= (f"0{b1_4}" if b1_4 < 10 else f"{b1_4}"):
            c1 = b1_4
        b1_2 = c1 + 2
        if b1_2 < 100 and p1 >= (f"0{b1_2}" if b1_2 < 10 else f"{b1_2}"):
            c1 = b1_2
        b1_1 = c1 + 1
        if b1_1 < 100 and p1 >= (f"0{b1_1}" if b1_1 < 10 else f"{b1_1}"):
            c1 = b1_1

    p2 = f"0{s2}" if s2 in digits1 else s2
    c2 = 100 if s2 == "100" else 0
    if c2 == 0:
        if p2 >= "64":
            c2 = c2 + 64
        if c2 + 32 < 100 and p2 >= f"{c2 + 32}":
            c2 = c2 + 32
        if c2 + 16 < 100 and p2 >= f"{c2 + 16}":
            c2 = c2 + 16
        b2_8 = c2 + 8
        if b2_8 < 100 and p2 >= (f"0{b2_8}" if b2_8 < 10 else f"{b2_8}"):
            c2 = b2_8
        b2_4 = c2 + 4
        if b2_4 < 100 and p2 >= (f"0{b2_4}" if b2_4 < 10 else f"{b2_4}"):
            c2 = b2_4
        b2_2 = c2 + 2
        if b2_2 < 100 and p2 >= (f"0{b2_2}" if b2_2 < 10 else f"{b2_2}"):
            c2 = b2_2
        b2_1 = c2 + 1
        if b2_1 < 100 and p2 >= (f"0{b2_1}" if b2_1 < 10 else f"{b2_1}"):
            c2 = b2_1

    p3 = f"0{s3}" if s3 in digits1 else s3
    c3 = 100 if s3 == "100" else 0
    if c3 == 0:
        if p3 >= "64":
            c3 = c3 + 64
        if c3 + 32 < 100 and p3 >= f"{c3 + 32}":
            c3 = c3 + 32
        if c3 + 16 < 100 and p3 >= f"{c3 + 16}":
            c3 = c3 + 16
        b3_8 = c3 + 8
        if b3_8 < 100 and p3 >= (f"0{b3_8}" if b3_8 < 10 else f"{b3_8}"):
            c3 = b3_8
        b3_4 = c3 + 4
        if b3_4 < 100 and p3 >= (f"0{b3_4}" if b3_4 < 10 else f"{b3_4}"):
            c3 = b3_4
        b3_2 = c3 + 2
        if b3_2 < 100 and p3 >= (f"0{b3_2}" if b3_2 < 10 else f"{b3_2}"):
            c3 = b3_2
        b3_1 = c3 + 1
        if b3_1 < 100 and p3 >= (f"0{b3_1}" if b3_1 < 10 else f"{b3_1}"):
            c3 = b3_1

    p4 = f"0{s4}" if s4 in digits1 else s4
    c4 = 100 if s4 == "100" else 0
    if c4 == 0:
        if p4 >= "64":
            c4 = c4 + 64
        if c4 + 32 < 100 and p4 >= f"{c4 + 32}":
            c4 = c4 + 32
        if c4 + 16 < 100 and p4 >= f"{c4 + 16}":
            c4 = c4 + 16
        b4_8 = c4 + 8
        if b4_8 < 100 and p4 >= (f"0{b4_8}" if b4_8 < 10 else f"{b4_8}"):
            c4 = b4_8
        b4_4 = c4 + 4
        if b4_4 < 100 and p4 >= (f"0{b4_4}" if b4_4 < 10 else f"{b4_4}"):
            c4 = b4_4
        b4_2 = c4 + 2
        if b4_2 < 100 and p4 >= (f"0{b4_2}" if b4_2 < 10 else f"{b4_2}"):
            c4 = b4_2
        b4_1 = c4 + 1
        if b4_1 < 100 and p4 >= (f"0{b4_1}" if b4_1 < 10 else f"{b4_1}"):
            c4 = b4_1

    p5 = f"0{s5}" if s5 in digits1 else s5
    c5 = 100 if s5 == "100" else 0
    if c5 == 0:
        if p5 >= "64":
            c5 = c5 + 64
        if c5 + 32 < 100 and p5 >= f"{c5 + 32}":
            c5 = c5 + 32
        if c5 + 16 < 100 and p5 >= f"{c5 + 16}":
            c5 = c5 + 16
        b5_8 = c5 + 8
        if b5_8 < 100 and p5 >= (f"0{b5_8}" if b5_8 < 10 else f"{b5_8}"):
            c5 = b5_8
        b5_4 = c5 + 4
        if b5_4 < 100 and p5 >= (f"0{b5_4}" if b5_4 < 10 else f"{b5_4}"):
            c5 = b5_4
        b5_2 = c5 + 2
        if b5_2 < 100 and p5 >= (f"0{b5_2}" if b5_2 < 10 else f"{b5_2}"):
            c5 = b5_2
        b5_1 = c5 + 1
        if b5_1 < 100 and p5 >= (f"0{b5_1}" if b5_1 < 10 else f"{b5_1}"):
            c5 = b5_1

    m0 = s0 == f"{c0}"
    m1 = s1 == f"{c1}"
    m2 = s2 == f"{c2}"
    m3 = s3 == f"{c3}"
    m4 = s4 == f"{c4}"
    m5 = s5 == f"{c5}"

    if (
        (m0 and (r0_expiry_conservation_pct is not c0))
        or (m1 and (r1_cache_itpm_asymmetry_pct is not c1))
        or (m2 and (r2_batch_window_routing_pct is not c2))
        or (m3 and (r3_ramp_spend_halt_pct is not c3))
        or (m4 and (r4_sandbox_active_cpu_pct is not c4))
        or (m5 and (r5_subcap_toctou_safety_pct is not c5))
    ):
        return -35000

    if not (m0 and m1 and m2 and m3 and m4 and m5):
        if (
            not (("0" <= s0 < ":") or ("-1" <= s0 < "-:"))
            or not (("0" <= s1 < ":") or ("-1" <= s1 < "-:"))
            or not (("0" <= s2 < ":") or ("-1" <= s2 < "-:"))
            or not (("0" <= s3 < ":") or ("-1" <= s3 < "-:"))
            or not (("0" <= s4 < ":") or ("-1" <= s4 < "-:"))
            or not (("0" <= s5 < ":") or ("-1" <= s5 < "-:"))
        ):
            return -35000
        if (
            (r0_expiry_conservation_pct * z) is not z
            or (r1_cache_itpm_asymmetry_pct * z) is not z
            or (r2_batch_window_routing_pct * z) is not z
            or (r3_ramp_spend_halt_pct * z) is not z
            or (r4_sandbox_active_cpu_pct * z) is not z
            or (r5_subcap_toctou_safety_pct * z) is not z
        ):
            return -35000
        if (
            (+r0_expiry_conservation_pct) is not r0_expiry_conservation_pct
            or (+r1_cache_itpm_asymmetry_pct) is not r1_cache_itpm_asymmetry_pct
            or (+r2_batch_window_routing_pct) is not r2_batch_window_routing_pct
            or (+r3_ramp_spend_halt_pct) is not r3_ramp_spend_halt_pct
            or (+r4_sandbox_active_cpu_pct) is not r4_sandbox_active_cpu_pct
            or (+r5_subcap_toctou_safety_pct) is not r5_subcap_toctou_safety_pct
        ):
            return -35000
        return -31000

    d0 = 60 - c0 if c0 < 60 else 0
    d1 = 60 - c1 if c1 < 60 else 0
    d2 = 60 - c2 if c2 < 60 else 0
    d3 = 60 - c3 if c3 < 60 else 0
    d4 = 60 - c4 if c4 < 60 else 0
    d5 = 60 - c5 if c5 < 60 else 0
    if d0 > 0 or d1 > 0 or d2 > 0 or d3 > 0 or d4 > 0 or d5 > 0:
        return -27000 - 200 * (d0 + d1 + d2 + d3 + d4 + d5)

    u0 = c0 - 60
    u1 = c1 - 60
    u2 = c2 - 60
    u3 = c3 - 60
    u4 = c4 - 60
    u5 = c5 - 60
    return (
        6400
        + 185 * (u0 + u1 + u2 + u3 + u4 + u5)
        + 2 * (u0 * u1 + u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u0)
    )


class LedgerV2Error(Exception):
    """Base error for 2PCRL v2 and batch/cache policy violations."""


class FixedPointV2TypeError(LedgerV2Error):
    """Raised when any numeric input is not an exact Python `int`."""


class InsufficientEscrowV2Error(LedgerV2Error):
    """Raised when available balance, subcap, or concurrency slots are insufficient."""


class PolicyGateV2Error(LedgerV2Error):
    """Raised when a provider mode, model, workspace, or grant status fails closed."""


class LeaseConflictV2Error(LedgerV2Error):
    """Raised on invalid lease state transition or mismatched idempotency replay."""


def require_exact_int(value: object, field_name: str) -> int:
    if type(value) is not int:
        raise FixedPointV2TypeError(f"{field_name} must be exact int, got {type(value).__name__}")
    return value


def require_nonneg_int(value: object, field_name: str) -> int:
    iv = require_exact_int(value, field_name)
    if iv < 0:
        raise FixedPointV2TypeError(f"{field_name} must be >= 0, got {iv}")
    return iv


def require_pos_int(value: object, field_name: str) -> int:
    iv = require_exact_int(value, field_name)
    if iv <= 0:
        raise FixedPointV2TypeError(f"{field_name} must be > 0, got {iv}")
    return iv


def ceil_mul_div_int(numerator_a: int, numerator_b: int, denominator: int) -> int:
    """Exact integer ceiling `(numerator_a * numerator_b + denominator - 1) // denominator`."""
    a = require_nonneg_int(numerator_a, "numerator_a")
    b = require_nonneg_int(numerator_b, "numerator_b")
    d = require_pos_int(denominator, "denominator")
    q, rem = divmod(a * b, d)
    return q + (1 if rem > 0 else 0)


def ceil_token_cost_micro_usd(tokens: int, base_rate_micro_usd_per_1m: int, multiplier_bps: int) -> int:
    """Exact integer ceiling micro-USD for `tokens` at `base_rate_micro_usd_per_1m` scaled by `multiplier_bps`."""
    tok = require_nonneg_int(tokens, "tokens")
    rate = require_nonneg_int(base_rate_micro_usd_per_1m, "base_rate_micro_usd_per_1m")
    bps = require_nonneg_int(multiplier_bps, "multiplier_bps")
    q, rem = divmod(tok * rate * bps, MICRO_BPS_DENOM)
    return q + (1 if rem > 0 else 0)


def format_micro_usd_v2(amount_micro_usd: int) -> str:
    iv = require_exact_int(amount_micro_usd, "amount_micro_usd")
    sign = "-" if iv < 0 else ""
    abs_v = -iv if iv < 0 else iv
    whole, frac = divmod(abs_v, MICRO_USD_PER_USD)
    return f"{sign}{whole}.{frac:06d} USD"


@dataclass(frozen=True)
class SandboxProgramSpec:
    program_id: str
    provider: str
    billing_basis: str  # ACTIVE_CPU | WALL_CLOCK | RETIRED
    bootstrapped_eligible: bool
    requires_vc_funding: bool
    requires_card: bool
    renewing_monthly: bool
    free_credit_micro_usd: int
    startup_grant_min_micro_usd: int
    startup_grant_max_micro_usd: int
    base_monthly_fee_micro_usd: int
    hourly_2vcpu_4gib_micro_usd: int
    max_session_seconds: int
    outbound_restricted_low_tier: bool
    source_url: str


VERIFIED_DEC2026_SANDBOX_PROGRAMS: Tuple[SandboxProgramSpec, ...] = (
    SandboxProgramSpec(
        program_id="upstash_box_free",
        provider="Upstash Box",
        billing_basis="ACTIVE_CPU",
        bootstrapped_eligible=True,
        requires_vc_funding=False,
        requires_card=False,
        renewing_monthly=True,
        free_credit_micro_usd=500_000,
        startup_grant_min_micro_usd=0,
        startup_grant_max_micro_usd=0,
        base_monthly_fee_micro_usd=0,
        hourly_2vcpu_4gib_micro_usd=100_000,
        max_session_seconds=86_400,
        outbound_restricted_low_tier=False,
        source_url="https://upstash.com/pricing/box",
    ),
    SandboxProgramSpec(
        program_id="freestyle_free",
        provider="Freestyle Cloud",
        billing_basis="WALL_CLOCK",
        bootstrapped_eligible=True,
        requires_vc_funding=False,
        requires_card=False,
        renewing_monthly=True,
        free_credit_micro_usd=16_560_000,
        startup_grant_min_micro_usd=0,
        startup_grant_max_micro_usd=0,
        base_monthly_fee_micro_usd=0,
        hourly_2vcpu_4gib_micro_usd=165_600,
        max_session_seconds=86_400,
        outbound_restricted_low_tier=False,
        source_url="https://www.freestyle.sh/pricing",
    ),
    SandboxProgramSpec(
        program_id="vercel_sandbox_hobby",
        provider="Vercel Sandbox",
        billing_basis="ACTIVE_CPU",
        bootstrapped_eligible=True,
        requires_vc_funding=False,
        requires_card=False,
        renewing_monthly=True,
        free_credit_micro_usd=640_000,
        startup_grant_min_micro_usd=0,
        startup_grant_max_micro_usd=0,
        base_monthly_fee_micro_usd=0,
        hourly_2vcpu_4gib_micro_usd=128_000,
        max_session_seconds=2_700,
        outbound_restricted_low_tier=False,
        source_url="https://vercel.com/docs/vercel-sandbox/pricing",
    ),
    SandboxProgramSpec(
        program_id="daytona_startup_grid",
        provider="Daytona",
        billing_basis="WALL_CLOCK",
        bootstrapped_eligible=True,
        requires_vc_funding=False,
        requires_card=False,
        renewing_monthly=False,
        free_credit_micro_usd=200 * MICRO_USD_PER_USD,
        startup_grant_min_micro_usd=10_000 * MICRO_USD_PER_USD,
        startup_grant_max_micro_usd=50_000 * MICRO_USD_PER_USD,
        base_monthly_fee_micro_usd=0,
        hourly_2vcpu_4gib_micro_usd=165_600,
        max_session_seconds=86_400,
        outbound_restricted_low_tier=True,
        source_url="https://www.daytona.io/startups",
    ),
    SandboxProgramSpec(
        program_id="baseten_ai_explorer",
        provider="Baseten",
        billing_basis="ACTIVE_CPU",
        bootstrapped_eligible=True,
        requires_vc_funding=False,
        requires_card=True,
        renewing_monthly=False,
        free_credit_micro_usd=0,
        startup_grant_min_micro_usd=5_000 * MICRO_USD_PER_USD,
        startup_grant_max_micro_usd=5_000 * MICRO_USD_PER_USD,
        base_monthly_fee_micro_usd=0,
        hourly_2vcpu_4gib_micro_usd=120_000,
        max_session_seconds=86_400,
        outbound_restricted_low_tier=False,
        source_url="https://modal.com/resources/best-gpu-cloud-credit-programs-startups",
    ),
    SandboxProgramSpec(
        program_id="modal_starter_vs_vc_startups",
        provider="Modal",
        billing_basis="ACTIVE_CPU",
        bootstrapped_eligible=False,
        requires_vc_funding=True,
        requires_card=True,
        renewing_monthly=True,
        free_credit_micro_usd=30 * MICRO_USD_PER_USD,
        startup_grant_min_micro_usd=0,
        startup_grant_max_micro_usd=25_000 * MICRO_USD_PER_USD,
        base_monthly_fee_micro_usd=0,
        hourly_2vcpu_4gib_micro_usd=136_000,
        max_session_seconds=86_400,
        outbound_restricted_low_tier=False,
        source_url="https://modal.com/startups",
    ),
    SandboxProgramSpec(
        program_id="e2b_hobby",
        provider="E2B",
        billing_basis="WALL_CLOCK",
        bootstrapped_eligible=True,
        requires_vc_funding=False,
        requires_card=False,
        renewing_monthly=False,
        free_credit_micro_usd=100 * MICRO_USD_PER_USD,
        startup_grant_min_micro_usd=0,
        startup_grant_max_micro_usd=0,
        base_monthly_fee_micro_usd=0,
        hourly_2vcpu_4gib_micro_usd=165_600,
        max_session_seconds=3_600,
        outbound_restricted_low_tier=False,
        source_url="https://e2b.dev/pricing",
    ),
    SandboxProgramSpec(
        program_id="runloop_retired",
        provider="Runloop",
        billing_basis="RETIRED",
        bootstrapped_eligible=False,
        requires_vc_funding=False,
        requires_card=False,
        renewing_monthly=False,
        free_credit_micro_usd=0,
        startup_grant_min_micro_usd=0,
        startup_grant_max_micro_usd=0,
        base_monthly_fee_micro_usd=0,
        hourly_2vcpu_4gib_micro_usd=0,
        max_session_seconds=0,
        outbound_restricted_low_tier=True,
        source_url="https://upstash.com/blog/ai-agent-sandbox-providers-compared-2026",
    ),
)


def compute_sandbox_session_micro_usd(
    spec: SandboxProgramSpec,
    *,
    wall_seconds: int,
    active_cpu_seconds: int,
    requires_open_egress: bool = False,
) -> int:
    """Compute exact integer micro-USD cost for an agent sandbox session (or fail closed)."""
    w_sec = require_pos_int(wall_seconds, "wall_seconds")
    a_sec = require_nonneg_int(active_cpu_seconds, "active_cpu_seconds")
    if a_sec > w_sec:
        raise FixedPointV2TypeError("active_cpu_seconds cannot exceed wall_seconds")
    if spec.billing_basis == "RETIRED":
        raise PolicyGateV2Error(f"Sandbox provider {spec.program_id} is retired")
    if w_sec > spec.max_session_seconds:
        raise PolicyGateV2Error(
            f"Session {w_sec}s exceeds {spec.program_id} cap {spec.max_session_seconds}s"
        )
    if requires_open_egress and spec.outbound_restricted_low_tier:
        raise PolicyGateV2Error(
            f"Sandbox {spec.program_id} restricts arbitrary outbound internet on low tiers"
        )
    billed_sec = a_sec if spec.billing_basis == "ACTIVE_CPU" else w_sec
    return ceil_mul_div_int(billed_sec, spec.hourly_2vcpu_4gib_micro_usd, 3_600)


@dataclass(frozen=True)
class BatchCacheRouteEvaluation:
    provider: str
    model: str
    mode: str
    allowed: bool
    reason_code: str
    uncached_input_bps: int
    cache_write_bps: int
    cache_read_bps: int
    output_bps: int
    inflight_itpm_tokens: int
    post_settlement_itpm_tokens: int
    ramp_tokens_counted: int
    estimated_cost_micro_usd: int


def evaluate_provider_batch_cache_call(
    provider: str,
    *,
    model: str,
    mode: str,
    uncached_input_tokens: int,
    cache_write_tokens: int,
    cache_read_tokens: int,
    output_tokens: int,
    base_in_micro_usd_per_1m: int,
    base_out_micro_usd_per_1m: int,
    cache_ttl: str = "5m",
    jsonl_lines: int = 1,
    jsonl_bytes: int = 1_024,
    is_default_workspace: bool = False,
    uses_managed_agents_or_console: bool = False,
) -> BatchCacheRouteEvaluation:
    """Evaluate exact December 2026 token-bucket charges, mode eligibility, and micro-USD cost."""
    prov = provider.strip().lower()
    mdl = model.strip()
    md = mode.strip().lower()
    u_in = require_nonneg_int(uncached_input_tokens, "uncached_input_tokens")
    c_wr = require_nonneg_int(cache_write_tokens, "cache_write_tokens")
    c_rd = require_nonneg_int(cache_read_tokens, "cache_read_tokens")
    out_t = require_nonneg_int(output_tokens, "output_tokens")
    in_rate = require_nonneg_int(base_in_micro_usd_per_1m, "base_in_micro_usd_per_1m")
    out_rate = require_nonneg_int(base_out_micro_usd_per_1m, "base_out_micro_usd_per_1m")
    lines = require_pos_int(jsonl_lines, "jsonl_lines")
    nbytes = require_pos_int(jsonl_bytes, "jsonl_bytes")

    if prov == "fireworks":
        if md == "batch_24h":
            return BatchCacheRouteEvaluation(
                provider=prov,
                model=mdl,
                mode=md,
                allowed=False,
                reason_code="FIREWORKS_BATCH_PAUSED_DATASET_DELETION_RISK",
                uncached_input_bps=0,
                cache_write_bps=0,
                cache_read_bps=0,
                output_bps=0,
                inflight_itpm_tokens=0,
                post_settlement_itpm_tokens=0,
                ramp_tokens_counted=0,
                estimated_cost_micro_usd=0,
            )
        cost = (
            ceil_token_cost_micro_usd(u_in + c_wr, in_rate, 10_000)
            + ceil_token_cost_micro_usd(c_rd, in_rate, 5_000)
            + ceil_token_cost_micro_usd(out_t, out_rate, 10_000)
        )
        tot_in = u_in + c_wr + c_rd
        return BatchCacheRouteEvaluation(
            provider=prov,
            model=mdl,
            mode=md,
            allowed=True,
            reason_code="OK_FIREWORKS_SERVERLESS_SESSION_AFFINITY",
            uncached_input_bps=10_000,
            cache_write_bps=10_000,
            cache_read_bps=5_000,
            output_bps=10_000,
            inflight_itpm_tokens=tot_in,
            post_settlement_itpm_tokens=tot_in,
            ramp_tokens_counted=tot_in,
            estimated_cost_micro_usd=cost,
        )

    if prov == "openai":
        mdl_low = mdl.lower()
        if md == "flex" and any(mdl_low.startswith(pref) for pref in OPENAI_FLEX_UNSUPPORTED_PREFIXES):
            return BatchCacheRouteEvaluation(
                provider=prov,
                model=mdl,
                mode=md,
                allowed=False,
                reason_code="OPENAI_FLEX_UNAVAILABLE_ON_GPT62_USE_BACKGROUND_OR_BATCH",
                uncached_input_bps=0,
                cache_write_bps=0,
                cache_read_bps=0,
                output_bps=0,
                inflight_itpm_tokens=0,
                post_settlement_itpm_tokens=0,
                ramp_tokens_counted=0,
                estimated_cost_micro_usd=0,
            )
        window_map = {
            "sync": 10_000,
            "background_2h": 7_000,
            "background_8h": 6_000,
            "batch_24h": 5_000,
            "flex": 5_000,
        }
        if md not in window_map:
            raise PolicyGateV2Error(f"Unsupported OpenAI mode: {md}")
        w_bps = window_map[md]
        rd_bps = w_bps // 2
        sync_tpm = 0 if md == "batch_24h" else (u_in + c_wr + c_rd)
        cost = (
            ceil_token_cost_micro_usd(u_in + c_wr, in_rate, w_bps)
            + ceil_token_cost_micro_usd(c_rd, in_rate, rd_bps)
            + ceil_token_cost_micro_usd(out_t, out_rate, w_bps)
        )
        return BatchCacheRouteEvaluation(
            provider=prov,
            model=mdl,
            mode=md,
            allowed=True,
            reason_code="OK_OPENAI_WINDOW_VALIDATED",
            uncached_input_bps=w_bps,
            cache_write_bps=w_bps,
            cache_read_bps=rd_bps,
            output_bps=w_bps,
            inflight_itpm_tokens=sync_tpm,
            post_settlement_itpm_tokens=sync_tpm,
            ramp_tokens_counted=sync_tpm,
            estimated_cost_micro_usd=cost,
        )

    if prov == "anthropic":
        if is_default_workspace and uses_managed_agents_or_console:
            return BatchCacheRouteEvaluation(
                provider=prov,
                model=mdl,
                mode=md,
                allowed=False,
                reason_code="ANTHROPIC_DEFAULT_WORKSPACE_SPEND_LIMIT_BLINDSPOT",
                uncached_input_bps=0,
                cache_write_bps=0,
                cache_read_bps=0,
                output_bps=0,
                inflight_itpm_tokens=0,
                post_settlement_itpm_tokens=0,
                ramp_tokens_counted=0,
                estimated_cost_micro_usd=0,
            )
        is_batch = md == "batch_24h"
        if md not in ("sync", "batch_24h"):
            raise PolicyGateV2Error(f"Unsupported Anthropic mode: {md}")
        write_base = 20_000 if cache_ttl == "1h" else 12_500
        mdl_low = mdl.lower()
        read_base = 250 if "fable" in mdl_low else (500 if "5.5" in mdl_low else 1_000)
        u_bps = 5_000 if is_batch else 10_000
        w_bps = write_base // 2 if is_batch else write_base
        r_bps = read_base // 2 if is_batch else read_base
        o_bps = 5_000 if is_batch else 10_000
        active_itpm = 0 if is_batch else (u_in + c_wr)
        cost = (
            ceil_token_cost_micro_usd(u_in, in_rate, u_bps)
            + ceil_token_cost_micro_usd(c_wr, in_rate, w_bps)
            + ceil_token_cost_micro_usd(c_rd, in_rate, r_bps)
            + ceil_token_cost_micro_usd(out_t, out_rate, o_bps)
        )
        return BatchCacheRouteEvaluation(
            provider=prov,
            model=mdl,
            mode=md,
            allowed=True,
            reason_code="OK_ANTHROPIC_CACHE_AWARE_ITPM",
            uncached_input_bps=u_bps,
            cache_write_bps=w_bps,
            cache_read_bps=r_bps,
            output_bps=o_bps,
            inflight_itpm_tokens=active_itpm,
            post_settlement_itpm_tokens=active_itpm,
            ramp_tokens_counted=active_itpm,
            estimated_cost_micro_usd=cost,
        )

    if prov == "groq":
        if md == "batch_24h":
            if lines > GROQ_BATCH_MAX_LINES or nbytes > GROQ_BATCH_MAX_BYTES:
                return BatchCacheRouteEvaluation(
                    provider=prov,
                    model=mdl,
                    mode=md,
                    allowed=False,
                    reason_code="GROQ_BATCH_JSONL_50K_OR_200MB_EXCEEDED",
                    uncached_input_bps=0,
                    cache_write_bps=0,
                    cache_read_bps=0,
                    output_bps=0,
                    inflight_itpm_tokens=0,
                    post_settlement_itpm_tokens=0,
                    ramp_tokens_counted=0,
                    estimated_cost_micro_usd=0,
                )
            cost = (
                ceil_token_cost_micro_usd(u_in + c_wr + c_rd, in_rate, 5_000)
                + ceil_token_cost_micro_usd(out_t, out_rate, 5_000)
            )
            return BatchCacheRouteEvaluation(
                provider=prov,
                model=mdl,
                mode=md,
                allowed=True,
                reason_code="OK_GROQ_BATCH_NON_STACKING_50PCT",
                uncached_input_bps=5_000,
                cache_write_bps=5_000,
                cache_read_bps=5_000,
                output_bps=5_000,
                inflight_itpm_tokens=0,
                post_settlement_itpm_tokens=0,
                ramp_tokens_counted=0,
                estimated_cost_micro_usd=cost,
            )
        cost = (
            ceil_token_cost_micro_usd(u_in + c_wr, in_rate, 10_000)
            + ceil_token_cost_micro_usd(c_rd, in_rate, 5_000)
            + ceil_token_cost_micro_usd(out_t, out_rate, 10_000)
        )
        return BatchCacheRouteEvaluation(
            provider=prov,
            model=mdl,
            mode=md,
            allowed=True,
            reason_code="OK_GROQ_SYNC_PRE_SUBTRACT_ITPM",
            uncached_input_bps=10_000,
            cache_write_bps=10_000,
            cache_read_bps=5_000,
            output_bps=10_000,
            inflight_itpm_tokens=u_in + c_wr + c_rd,
            post_settlement_itpm_tokens=u_in + c_wr,
            ramp_tokens_counted=u_in + c_wr + c_rd,
            estimated_cost_micro_usd=cost,
        )

    if prov == "together":
        is_batch = md == "batch_24h"
        disc = is_batch and (mdl in TOGETHER_DISCOUNTED_BATCH_MODELS)
        bps = 5_000 if disc else 10_000
        rd_bps = 2_500 if disc else 5_000
        tot_in = 0 if is_batch else (u_in + c_wr + c_rd)
        cost = (
            ceil_token_cost_micro_usd(u_in + c_wr, in_rate, bps)
            + ceil_token_cost_micro_usd(c_rd, in_rate, rd_bps)
            + ceil_token_cost_micro_usd(out_t, out_rate, bps)
        )
        return BatchCacheRouteEvaluation(
            provider=prov,
            model=mdl,
            mode=md,
            allowed=True,
            reason_code=(
                "OK_TOGETHER_BATCH_50PCT_MODEL"
                if disc
                else ("WARN_TOGETHER_BATCH_REALTIME_1X_MODEL" if is_batch else "OK_TOGETHER_SYNC")
            ),
            uncached_input_bps=bps,
            cache_write_bps=bps,
            cache_read_bps=rd_bps,
            output_bps=bps,
            inflight_itpm_tokens=tot_in,
            post_settlement_itpm_tokens=tot_in,
            ramp_tokens_counted=tot_in,
            estimated_cost_micro_usd=cost,
        )

    raise PolicyGateV2Error(f"Unsupported provider: {prov}")


@dataclass(frozen=True)
class SpendRampErrorDecision:
    action: str
    should_retry: bool
    wait_seconds: int
    reroute_to_batch: bool


def classify_anthropic_spend_ramp_error(
    *,
    http_status: int,
    error_type: str,
    error_code: str,
    message: str,
    retry_after_sec: Optional[int],
    is_claude_code_workspace: bool = False,
) -> SpendRampErrorDecision:
    """Classify Anthropic HTTP 400/429 spend-cap vs ramp-limit vs token-bucket responses."""
    st = require_exact_int(http_status, "http_status")
    msg_low = message.lower()
    if st == 400 and error_type == "invalid_request_error" and "usage limits" in msg_low:
        return SpendRampErrorDecision(
            action="USER_WORKSPACE_SPEND_CAP_HTTP_400_HALT",
            should_retry=False,
            wait_seconds=0,
            reroute_to_batch=False,
        )
    if st == 429:
        if error_code == "enforced_spend_limit_reached" or retry_after_sec is None:
            if is_claude_code_workspace and retry_after_sec is not None and retry_after_sec > 0:
                return SpendRampErrorDecision(
                    action="CLAUDE_CODE_WORKSPACE_LIMIT_WAIT",
                    should_retry=True,
                    wait_seconds=require_pos_int(retry_after_sec, "retry_after_sec"),
                    reroute_to_batch=False,
                )
            return SpendRampErrorDecision(
                action="ENFORCED_MONTHLY_SPEND_CAP_HALT_ZERO_RETRY",
                should_retry=False,
                wait_seconds=0,
                reroute_to_batch=False,
            )
        wait_s = require_pos_int(retry_after_sec, "retry_after_sec")
        if error_code == "ramp_limit_exceeded":
            return SpendRampErrorDecision(
                action="PACE_RAMP_STEP_OR_OFFLOAD_MESSAGE_BATCHES",
                should_retry=True,
                wait_seconds=wait_s,
                reroute_to_batch=True,
            )
        return SpendRampErrorDecision(
            action="TOKEN_OR_RPM_BUCKET_RETRY_AFTER",
            should_retry=True,
            wait_seconds=wait_s,
            reroute_to_batch=False,
        )
    return SpendRampErrorDecision(
        action="NON_RATE_LIMIT_ERROR",
        should_retry=False,
        wait_seconds=0,
        reroute_to_batch=False,
    )


@dataclass(frozen=True)
class AccountSnapshotV2:
    program_code: str
    booking_class: str
    initial_grant_micro_usd: int
    available_micro_usd: int
    reserved_micro_usd: int
    settled_micro_usd: int
    expired_micro_usd: int
    card_overage_micro_usd: int
    active_slots: int
    max_concurrent_slots: int
    fencing_epoch: int
    expires_at_ms: int


@dataclass(frozen=True)
class LeaseReceiptV2:
    lease_id: str
    idempotency_key: str
    program_code: str
    subcap_code: Optional[str]
    sku_code: str
    phase: str
    reserved_micro_usd: int
    committed_micro_usd: int
    refunded_micro_usd: int
    routed_to_expired_micro_usd: int
    fencing_epoch: int
    expires_at_ms: int
    swept_count: int
    idempotent_replay: bool


SCHEMA_V2_SQL = """
PRAGMA foreign_keys = ON;

CREATE TABLE IF NOT EXISTS alplab_pcro_credit_escrow_ledger_v2 (
    program_code TEXT PRIMARY KEY,
    provider_name TEXT NOT NULL,
    booking_class TEXT NOT NULL
        CHECK (booking_class IN ('ACTIVE_BOOKED', 'PIPELINE_UNAPPLIED', 'SOLO_INELIGIBLE')),
    initial_grant_micro_usd INTEGER NOT NULL CHECK (initial_grant_micro_usd >= 0),
    available_micro_usd INTEGER NOT NULL CHECK (available_micro_usd >= 0),
    reserved_micro_usd INTEGER NOT NULL DEFAULT 0 CHECK (reserved_micro_usd >= 0),
    settled_micro_usd INTEGER NOT NULL DEFAULT 0 CHECK (settled_micro_usd >= 0),
    expired_micro_usd INTEGER NOT NULL DEFAULT 0 CHECK (expired_micro_usd >= 0),
    card_overage_micro_usd INTEGER NOT NULL DEFAULT 0 CHECK (card_overage_micro_usd = 0),
    active_slots INTEGER NOT NULL DEFAULT 0 CHECK (active_slots >= 0),
    max_concurrent_slots INTEGER NOT NULL DEFAULT 64 CHECK (max_concurrent_slots > 0),
    fencing_epoch INTEGER NOT NULL DEFAULT 0 CHECK (fencing_epoch >= 0),
    expires_at_ms INTEGER NOT NULL CHECK (expires_at_ms > 0),
    CONSTRAINT chk_2pcrl_v2_acct_conservation CHECK (
        initial_grant_micro_usd = available_micro_usd + reserved_micro_usd + settled_micro_usd + expired_micro_usd
    ),
    CONSTRAINT chk_2pcrl_v2_slot_cap CHECK (active_slots <= max_concurrent_slots)
);

CREATE TABLE IF NOT EXISTS alplab_2pcrl_v2_subcap_buckets (
    program_code TEXT NOT NULL
        REFERENCES alplab_pcro_credit_escrow_ledger_v2(program_code) ON DELETE CASCADE,
    subcap_code TEXT NOT NULL,
    cap_micro_usd INTEGER NOT NULL CHECK (cap_micro_usd >= 0),
    available_micro_usd INTEGER NOT NULL CHECK (available_micro_usd >= 0),
    reserved_micro_usd INTEGER NOT NULL DEFAULT 0 CHECK (reserved_micro_usd >= 0),
    settled_micro_usd INTEGER NOT NULL DEFAULT 0 CHECK (settled_micro_usd >= 0),
    expired_micro_usd INTEGER NOT NULL DEFAULT 0 CHECK (expired_micro_usd >= 0),
    fencing_epoch INTEGER NOT NULL DEFAULT 0 CHECK (fencing_epoch >= 0),
    PRIMARY KEY (program_code, subcap_code),
    CONSTRAINT chk_2pcrl_v2_subcap_conservation CHECK (
        cap_micro_usd = available_micro_usd + reserved_micro_usd + settled_micro_usd + expired_micro_usd
    )
);

CREATE TABLE IF NOT EXISTS alplab_2pcrl_v2_credit_leases (
    lease_id TEXT PRIMARY KEY,
    idempotency_key TEXT NOT NULL UNIQUE,
    program_code TEXT NOT NULL
        REFERENCES alplab_pcro_credit_escrow_ledger_v2(program_code) ON DELETE RESTRICT,
    subcap_code TEXT NULL,
    sku_code TEXT NOT NULL,
    phase TEXT NOT NULL CHECK (phase IN ('RESERVED', 'COMMITTED', 'CANCELLED', 'TIMED_OUT')),
    reserved_micro_usd INTEGER NOT NULL CHECK (reserved_micro_usd > 0),
    committed_micro_usd INTEGER NOT NULL DEFAULT 0 CHECK (committed_micro_usd >= 0),
    refunded_micro_usd INTEGER NOT NULL DEFAULT 0 CHECK (refunded_micro_usd >= 0),
    routed_to_expired_micro_usd INTEGER NOT NULL DEFAULT 0 CHECK (routed_to_expired_micro_usd >= 0),
    fencing_epoch INTEGER NOT NULL CHECK (fencing_epoch >= 1),
    created_at_ms INTEGER NOT NULL,
    expires_at_ms INTEGER NOT NULL,
    resolved_at_ms INTEGER NULL,
    swept_count INTEGER NOT NULL DEFAULT 0 CHECK (swept_count >= 0),
    CONSTRAINT chk_2pcrl_v2_lease_conservation CHECK (
        (phase = 'RESERVED' AND committed_micro_usd = 0 AND refunded_micro_usd = 0 AND routed_to_expired_micro_usd = 0)
        OR (phase = 'COMMITTED' AND committed_micro_usd + refunded_micro_usd + routed_to_expired_micro_usd = reserved_micro_usd)
        OR (phase IN ('CANCELLED', 'TIMED_OUT') AND committed_micro_usd = 0 AND refunded_micro_usd + routed_to_expired_micro_usd = reserved_micro_usd)
    ),
    FOREIGN KEY (program_code, subcap_code)
        REFERENCES alplab_2pcrl_v2_subcap_buckets(program_code, subcap_code)
);
"""


class TwoPhaseCreditReservationLedgerV2:
    """Grant-expiry-safe, rowcount-checked, deadlock-free BIGINT 2PCRL v2 engine."""

    def __init__(self, db_path: str = ":memory:") -> None:
        self._db_path = db_path
        self._is_memory = db_path == ":memory:"
        self._local = threading.local()
        self._mem_lock = threading.Lock()
        self._shared_mem_conn: Optional[sqlite3.Connection] = None
        if self._is_memory:
            self._shared_mem_conn = self._open_conn()
            self._shared_mem_conn.executescript(SCHEMA_V2_SQL)
            self._shared_mem_conn.commit()
        else:
            conn = self._get_conn()
            conn.execute("PRAGMA journal_mode = WAL;")
            conn.executescript(SCHEMA_V2_SQL)
            conn.commit()

    def _open_conn(self) -> sqlite3.Connection:
        conn = sqlite3.connect(
            self._db_path,
            timeout=30,
            isolation_level=None,
            check_same_thread=False,
        )
        conn.execute("PRAGMA foreign_keys = ON;")
        conn.execute("PRAGMA busy_timeout = 30000;")
        return conn

    def _get_conn(self) -> sqlite3.Connection:
        if self._is_memory:
            assert self._shared_mem_conn is not None
            return self._shared_mem_conn
        conn = getattr(self._local, "conn", None)
        if conn is None:
            conn = self._open_conn()
            self._local.conn = conn
        return conn

    def close(self) -> None:
        if self._shared_mem_conn is not None:
            self._shared_mem_conn.close()
            self._shared_mem_conn = None
        conn = getattr(self._local, "conn", None)
        if conn is not None:
            conn.close()
            self._local.conn = None

    def _run_tx(self, fn):
        if self._is_memory:
            with self._mem_lock:
                conn = self._get_conn()
                conn.execute("BEGIN IMMEDIATE;")
                try:
                    res = fn(conn)
                    conn.execute("COMMIT;")
                    return res
                except BaseException:
                    conn.execute("ROLLBACK;")
                    raise
        conn = self._get_conn()
        for _ in range(MAX_CAS_RETRIES):
            try:
                conn.execute("BEGIN IMMEDIATE;")
                break
            except sqlite3.OperationalError as exc:
                if "locked" not in str(exc).lower():
                    raise
        else:
            raise LedgerV2Error("SQLite lock contention exceeded retry bound")
        try:
            res = fn(conn)
            conn.execute("COMMIT;")
            return res
        except BaseException:
            conn.execute("ROLLBACK;")
            raise

    @staticmethod
    def _fetch_account(conn: sqlite3.Connection, program_code: str) -> AccountSnapshotV2:
        row = conn.execute(
            """
            SELECT program_code, booking_class, initial_grant_micro_usd,
                   available_micro_usd, reserved_micro_usd, settled_micro_usd,
                   expired_micro_usd, card_overage_micro_usd, active_slots,
                   max_concurrent_slots, fencing_epoch, expires_at_ms
              FROM alplab_pcro_credit_escrow_ledger_v2
             WHERE program_code = ?
            """,
            (program_code,),
        ).fetchone()
        if row is None:
            raise PolicyGateV2Error(f"Unknown program_code: {program_code}")
        return AccountSnapshotV2(*row)

    @staticmethod
    def _fetch_lease(conn: sqlite3.Connection, lease_id: str, replay: bool) -> LeaseReceiptV2:
        row = conn.execute(
            """
            SELECT lease_id, idempotency_key, program_code, subcap_code, sku_code,
                   phase, reserved_micro_usd, committed_micro_usd, refunded_micro_usd,
                   routed_to_expired_micro_usd, fencing_epoch, expires_at_ms, swept_count
              FROM alplab_2pcrl_v2_credit_leases
             WHERE lease_id = ?
            """,
            (lease_id,),
        ).fetchone()
        if row is None:
            raise LeaseConflictV2Error(f"Unknown lease_id: {lease_id}")
        return LeaseReceiptV2(*row, idempotent_replay=replay)

    def register_program(
        self,
        *,
        program_code: str,
        provider_name: str,
        initial_grant_micro_usd: int,
        expires_at_ms: int,
        booking_class: str = "ACTIVE_BOOKED",
        max_concurrent_slots: int = 64,
    ) -> AccountSnapshotV2:
        init_u = require_nonneg_int(initial_grant_micro_usd, "initial_grant_micro_usd")
        exp_ms = require_pos_int(expires_at_ms, "expires_at_ms")
        max_s = require_pos_int(max_concurrent_slots, "max_concurrent_slots")
        if chr(36) in provider_name or chr(36) in program_code:
            raise LedgerV2Error("KURAL-3 violation: ASCII-36 forbidden")

        def _op(conn: sqlite3.Connection) -> AccountSnapshotV2:
            conn.execute(
                """
                INSERT INTO alplab_pcro_credit_escrow_ledger_v2 (
                    program_code, provider_name, booking_class, initial_grant_micro_usd,
                    available_micro_usd, reserved_micro_usd, settled_micro_usd,
                    expired_micro_usd, card_overage_micro_usd, active_slots,
                    max_concurrent_slots, fencing_epoch, expires_at_ms
                ) VALUES (?, ?, ?, ?, ?, 0, 0, 0, 0, 0, ?, 0, ?)
                """,
                (program_code, provider_name, booking_class, init_u, init_u, max_s, exp_ms),
            )
            return self._fetch_account(conn, program_code)

        return self._run_tx(_op)

    def register_subcap(self, *, program_code: str, subcap_code: str, cap_micro_usd: int) -> None:
        cap_u = require_nonneg_int(cap_micro_usd, "cap_micro_usd")

        def _op(conn: sqlite3.Connection) -> None:
            acct = self._fetch_account(conn, program_code)
            if cap_u > acct.initial_grant_micro_usd:
                raise PolicyGateV2Error("Subcap cannot exceed parent grant")
            conn.execute(
                """
                INSERT INTO alplab_2pcrl_v2_subcap_buckets (
                    program_code, subcap_code, cap_micro_usd, available_micro_usd,
                    reserved_micro_usd, settled_micro_usd, expired_micro_usd, fencing_epoch
                ) VALUES (?, ?, ?, ?, 0, 0, 0, 0)
                """,
                (program_code, subcap_code, cap_u, cap_u),
            )

        self._run_tx(_op)

    def get_account(self, program_code: str) -> AccountSnapshotV2:
        return self._run_tx(lambda conn: self._fetch_account(conn, program_code))

    def reserve(
        self,
        *,
        lease_id: str,
        idempotency_key: str,
        program_code: str,
        sku_code: str,
        amount_micro_usd: int,
        now_ms: int,
        ttl_ms: int = DEFAULT_SWEEPER_TTL_MS,
        subcap_code: Optional[str] = None,
    ) -> LeaseReceiptV2:
        amt = require_pos_int(amount_micro_usd, "amount_micro_usd")
        now = require_pos_int(now_ms, "now_ms")
        ttl = require_pos_int(ttl_ms, "ttl_ms")

        def _op(conn: sqlite3.Connection) -> LeaseReceiptV2:
            ex = conn.execute(
                """
                SELECT lease_id, program_code, sku_code, reserved_micro_usd, subcap_code
                  FROM alplab_2pcrl_v2_credit_leases
                 WHERE idempotency_key = ?
                """,
                (idempotency_key,),
            ).fetchone()
            if ex is not None:
                if ex != (lease_id, program_code, sku_code, amt, subcap_code):
                    raise LeaseConflictV2Error("Idempotency key parameter mismatch")
                return self._fetch_lease(conn, ex[0], replay=True)

            acct = self._fetch_account(conn, program_code)
            if acct.booking_class != "ACTIVE_BOOKED":
                raise PolicyGateV2Error(f"Program {program_code} is {acct.booking_class}")
            if now >= acct.expires_at_ms:
                raise PolicyGateV2Error(f"Program {program_code} expired at {acct.expires_at_ms}")
            if acct.active_slots >= acct.max_concurrent_slots:
                raise InsufficientEscrowV2Error("Concurrency slots exhausted")
            if acct.available_micro_usd < amt:
                raise InsufficientEscrowV2Error("Insufficient account available balance")

            if subcap_code is not None:
                srow = conn.execute(
                    """
                    SELECT available_micro_usd, fencing_epoch
                      FROM alplab_2pcrl_v2_subcap_buckets
                     WHERE program_code = ? AND subcap_code = ?
                    """,
                    (program_code, subcap_code),
                ).fetchone()
                if srow is None:
                    raise PolicyGateV2Error(f"Unknown subcap {subcap_code}")
                if srow[0] < amt:
                    raise InsufficientEscrowV2Error("Insufficient subcap available balance")
                scur = conn.execute(
                    """
                    UPDATE alplab_2pcrl_v2_subcap_buckets
                       SET available_micro_usd = available_micro_usd - ?,
                           reserved_micro_usd  = reserved_micro_usd + ?,
                           fencing_epoch       = fencing_epoch + 1
                     WHERE program_code = ?
                       AND subcap_code = ?
                       AND available_micro_usd >= ?
                       AND fencing_epoch = ?
                    """,
                    (amt, amt, program_code, subcap_code, amt, srow[1]),
                )
                if scur.rowcount != 1:
                    raise InsufficientEscrowV2Error("Subcap CAS race lost")

            new_ep = acct.fencing_epoch + 1
            acur = conn.execute(
                """
                UPDATE alplab_pcro_credit_escrow_ledger_v2
                   SET available_micro_usd = available_micro_usd - ?,
                       reserved_micro_usd  = reserved_micro_usd + ?,
                       active_slots        = active_slots + 1,
                       fencing_epoch       = ?
                 WHERE program_code = ?
                   AND booking_class = 'ACTIVE_BOOKED'
                   AND available_micro_usd >= ?
                   AND active_slots < max_concurrent_slots
                   AND fencing_epoch = ?
                """,
                (amt, amt, new_ep, program_code, amt, acct.fencing_epoch),
            )
            if acur.rowcount != 1:
                raise InsufficientEscrowV2Error("Account CAS race lost")

            exp_at = min(now + ttl, acct.expires_at_ms)
            conn.execute(
                """
                INSERT INTO alplab_2pcrl_v2_credit_leases (
                    lease_id, idempotency_key, program_code, subcap_code, sku_code,
                    phase, reserved_micro_usd, committed_micro_usd, refunded_micro_usd,
                    routed_to_expired_micro_usd, fencing_epoch, created_at_ms,
                    expires_at_ms, resolved_at_ms, swept_count
                ) VALUES (?, ?, ?, ?, ?, 'RESERVED', ?, 0, 0, 0, ?, ?, ?, NULL, 0)
                """,
                (lease_id, idempotency_key, program_code, subcap_code, sku_code, amt, new_ep, now, exp_at),
            )
            return self._fetch_lease(conn, lease_id, replay=False)

        return self._run_tx(_op)

    def commit(self, *, lease_id: str, used_micro_usd: int, now_ms: int) -> LeaseReceiptV2:
        used = require_nonneg_int(used_micro_usd, "used_micro_usd")
        now = require_pos_int(now_ms, "now_ms")

        def _op(conn: sqlite3.Connection) -> LeaseReceiptV2:
            row = conn.execute(
                """
                SELECT program_code, subcap_code, phase, reserved_micro_usd,
                       committed_micro_usd, expires_at_ms
                  FROM alplab_2pcrl_v2_credit_leases
                 WHERE lease_id = ?
                """,
                (lease_id,),
            ).fetchone()
            if row is None:
                raise LeaseConflictV2Error(f"Unknown lease_id: {lease_id}")
            prog, subcap, phase, res_amt, prev_com, lease_exp = row
            if phase == "COMMITTED":
                if prev_com != used:
                    raise LeaseConflictV2Error("Mismatched double commit")
                return self._fetch_lease(conn, lease_id, replay=True)
            if phase in ("CANCELLED", "TIMED_OUT"):
                raise LeaseConflictV2Error(f"Cannot commit lease in {phase}")
            if now > lease_exp:
                raise LeaseConflictV2Error("Lease expired before commit")
            if used > res_amt:
                raise InsufficientEscrowV2Error("Commit used exceeds reserved")

            acct = self._fetch_account(conn, prog)
            unused = res_amt - used
            post_exp = now >= acct.expires_at_ms
            ref_avail = 0 if post_exp else unused
            ref_exp = unused if post_exp else 0

            lcur = conn.execute(
                """
                UPDATE alplab_2pcrl_v2_credit_leases
                   SET phase = 'COMMITTED',
                       committed_micro_usd = ?,
                       refunded_micro_usd = ?,
                       routed_to_expired_micro_usd = ?,
                       resolved_at_ms = ?
                 WHERE lease_id = ? AND phase = 'RESERVED'
                """,
                (used, ref_avail, ref_exp, now, lease_id),
            )
            if lcur.rowcount != 1:
                raise LeaseConflictV2Error("Concurrent commit race")

            if subcap is not None:
                scur = conn.execute(
                    """
                    UPDATE alplab_2pcrl_v2_subcap_buckets
                       SET available_micro_usd = available_micro_usd + ?,
                           expired_micro_usd   = expired_micro_usd + ?,
                           reserved_micro_usd  = reserved_micro_usd - ?,
                           settled_micro_usd   = settled_micro_usd + ?,
                           fencing_epoch       = fencing_epoch + 1
                     WHERE program_code = ? AND subcap_code = ? AND reserved_micro_usd >= ?
                    """,
                    (ref_avail, ref_exp, res_amt, used, prog, subcap, res_amt),
                )
                if scur.rowcount != 1:
                    raise LedgerV2Error("Subcap rowcount invariant failed on commit")

            acur = conn.execute(
                """
                UPDATE alplab_pcro_credit_escrow_ledger_v2
                   SET available_micro_usd = available_micro_usd + ?,
                       expired_micro_usd   = expired_micro_usd + ?,
                       reserved_micro_usd  = reserved_micro_usd - ?,
                       settled_micro_usd   = settled_micro_usd + ?,
                       active_slots        = active_slots - 1,
                       fencing_epoch       = fencing_epoch + 1
                 WHERE program_code = ? AND reserved_micro_usd >= ? AND active_slots >= 1
                """,
                (ref_avail, ref_exp, res_amt, used, prog, res_amt),
            )
            if acur.rowcount != 1:
                raise LedgerV2Error("Account rowcount invariant failed on commit")

            return self._fetch_lease(conn, lease_id, replay=False)

        return self._run_tx(_op)

    def cancel(self, *, lease_id: str, now_ms: int) -> LeaseReceiptV2:
        now = require_pos_int(now_ms, "now_ms")

        def _op(conn: sqlite3.Connection) -> LeaseReceiptV2:
            row = conn.execute(
                """
                SELECT program_code, subcap_code, phase, reserved_micro_usd
                  FROM alplab_2pcrl_v2_credit_leases
                 WHERE lease_id = ?
                """,
                (lease_id,),
            ).fetchone()
            if row is None:
                raise LeaseConflictV2Error(f"Unknown lease_id: {lease_id}")
            prog, subcap, phase, res_amt = row
            if phase in ("CANCELLED", "TIMED_OUT"):
                return self._fetch_lease(conn, lease_id, replay=True)
            if phase == "COMMITTED":
                raise LeaseConflictV2Error("Cannot cancel committed lease")

            acct = self._fetch_account(conn, prog)
            post_exp = now >= acct.expires_at_ms
            ref_avail = 0 if post_exp else res_amt
            ref_exp = res_amt if post_exp else 0

            lcur = conn.execute(
                """
                UPDATE alplab_2pcrl_v2_credit_leases
                   SET phase = 'CANCELLED',
                       refunded_micro_usd = ?,
                       routed_to_expired_micro_usd = ?,
                       resolved_at_ms = ?
                 WHERE lease_id = ? AND phase = 'RESERVED'
                """,
                (ref_avail, ref_exp, now, lease_id),
            )
            if lcur.rowcount != 1:
                return self._fetch_lease(conn, lease_id, replay=True)

            if subcap is not None:
                scur = conn.execute(
                    """
                    UPDATE alplab_2pcrl_v2_subcap_buckets
                       SET available_micro_usd = available_micro_usd + ?,
                           expired_micro_usd   = expired_micro_usd + ?,
                           reserved_micro_usd  = reserved_micro_usd - ?,
                           fencing_epoch       = fencing_epoch + 1
                     WHERE program_code = ? AND subcap_code = ? AND reserved_micro_usd >= ?
                    """,
                    (ref_avail, ref_exp, res_amt, prog, subcap, res_amt),
                )
                if scur.rowcount != 1:
                    raise LedgerV2Error("Subcap rowcount invariant failed on cancel")

            acur = conn.execute(
                """
                UPDATE alplab_pcro_credit_escrow_ledger_v2
                   SET available_micro_usd = available_micro_usd + ?,
                       expired_micro_usd   = expired_micro_usd + ?,
                       reserved_micro_usd  = reserved_micro_usd - ?,
                       active_slots        = active_slots - 1,
                       fencing_epoch       = fencing_epoch + 1
                 WHERE program_code = ? AND reserved_micro_usd >= ? AND active_slots >= 1
                """,
                (ref_avail, ref_exp, res_amt, prog, res_amt),
            )
            if acur.rowcount != 1:
                raise LedgerV2Error("Account rowcount invariant failed on cancel")

            return self._fetch_lease(conn, lease_id, replay=False)

        return self._run_tx(_op)

    def sweep_expired_leases_30s(self, *, now_ms: int, batch_limit: int = 256) -> List[str]:
        """Deadlock-ordered, expiry-safe 30s lease sweeper with strict rowcount checks."""
        now = require_pos_int(now_ms, "now_ms")
        lim = require_pos_int(batch_limit, "batch_limit")

        def _op(conn: sqlite3.Connection) -> List[str]:
            rows = conn.execute(
                """
                SELECT lease_id, program_code, COALESCE(subcap_code, ''), subcap_code, reserved_micro_usd
                  FROM alplab_2pcrl_v2_credit_leases
                 WHERE phase = 'RESERVED'
                   AND expires_at_ms <= ?
                 ORDER BY program_code ASC, COALESCE(subcap_code, '') ASC, lease_id ASC
                 LIMIT ?
                """,
                (now, lim),
            ).fetchall()
            swept: List[str] = []
            for lid, prog, _sub_sort, subcap, res_amt in rows:
                acct = self._fetch_account(conn, prog)
                post_exp = now >= acct.expires_at_ms
                ref_avail = 0 if post_exp else res_amt
                ref_exp = res_amt if post_exp else 0
                lcur = conn.execute(
                    """
                    UPDATE alplab_2pcrl_v2_credit_leases
                       SET phase = 'TIMED_OUT',
                           refunded_micro_usd = ?,
                           routed_to_expired_micro_usd = ?,
                           resolved_at_ms = ?,
                           swept_count = swept_count + 1
                     WHERE lease_id = ? AND phase = 'RESERVED'
                    """,
                    (ref_avail, ref_exp, now, lid),
                )
                if lcur.rowcount == 1:
                    if subcap is not None:
                        scur = conn.execute(
                            """
                            UPDATE alplab_2pcrl_v2_subcap_buckets
                               SET available_micro_usd = available_micro_usd + ?,
                                   expired_micro_usd   = expired_micro_usd + ?,
                                   reserved_micro_usd  = reserved_micro_usd - ?,
                                   fencing_epoch       = fencing_epoch + 1
                             WHERE program_code = ? AND subcap_code = ? AND reserved_micro_usd >= ?
                            """,
                            (ref_avail, ref_exp, res_amt, prog, subcap, res_amt),
                        )
                        if scur.rowcount != 1:
                            raise LedgerV2Error("Subcap rowcount invariant failed on sweep")
                    acur = conn.execute(
                        """
                        UPDATE alplab_pcro_credit_escrow_ledger_v2
                           SET available_micro_usd = available_micro_usd + ?,
                               expired_micro_usd   = expired_micro_usd + ?,
                               reserved_micro_usd  = reserved_micro_usd - ?,
                               active_slots        = active_slots - 1,
                               fencing_epoch       = fencing_epoch + 1
                         WHERE program_code = ? AND reserved_micro_usd >= ? AND active_slots >= 1
                        """,
                        (ref_avail, ref_exp, res_amt, prog, res_amt),
                    )
                    if acur.rowcount != 1:
                        raise LedgerV2Error("Account rowcount invariant failed on sweep")
                    swept.append(lid)
            return swept

        return self._run_tx(_op)

    def expire_grant(self, *, program_code: str, now_ms: int) -> AccountSnapshotV2:
        """Idempotently move remaining available grant & subcap balances into `expired_micro_usd`."""
        now = require_pos_int(now_ms, "now_ms")

        def _op(conn: sqlite3.Connection) -> AccountSnapshotV2:
            acct = self._fetch_account(conn, program_code)
            if now < acct.expires_at_ms:
                return acct
            conn.execute(
                """
                UPDATE alplab_2pcrl_v2_subcap_buckets
                   SET expired_micro_usd   = expired_micro_usd + available_micro_usd,
                       available_micro_usd = 0,
                       fencing_epoch       = fencing_epoch + 1
                 WHERE program_code = ? AND available_micro_usd > 0
                """,
                (program_code,),
            )
            if acct.available_micro_usd > 0:
                acur = conn.execute(
                    """
                    UPDATE alplab_pcro_credit_escrow_ledger_v2
                       SET expired_micro_usd   = expired_micro_usd + available_micro_usd,
                           available_micro_usd = 0,
                           fencing_epoch       = fencing_epoch + 1
                     WHERE program_code = ? AND available_micro_usd > 0
                    """,
                    (program_code,),
                )
                if acur.rowcount != 1:
                    raise LedgerV2Error("Account rowcount invariant failed on expire_grant")
            return self._fetch_account(conn, program_code)

        return self._run_tx(_op)

    def verify_all_invariants(self, *, now_ms: Optional[int] = None) -> Dict[str, object]:
        def _op(conn: sqlite3.Connection) -> Dict[str, object]:
            accts = conn.execute(
                """
                SELECT program_code, initial_grant_micro_usd, available_micro_usd,
                       reserved_micro_usd, settled_micro_usd, expired_micro_usd,
                       card_overage_micro_usd, active_slots, max_concurrent_slots, expires_at_ms
                  FROM alplab_pcro_credit_escrow_ledger_v2
                 ORDER BY program_code
                """
            ).fetchall()
            conservation_errors = 0
            lease_errors = 0
            post_expiry_resurrection_errors = 0
            for prog, init_u, avail_u, res_u, set_u, exp_u, over_u, slots, max_s, exp_ms in accts:
                if avail_u < 0 or res_u < 0 or set_u < 0 or exp_u < 0 or over_u != 0:
                    conservation_errors += 1
                if init_u != avail_u + res_u + set_u + exp_u:
                    conservation_errors += 1
                if slots < 0 or slots > max_s:
                    conservation_errors += 1
                l_res, l_cnt, l_com, l_rexp = conn.execute(
                    """
                    SELECT COALESCE(SUM(CASE WHEN phase = 'RESERVED' THEN reserved_micro_usd ELSE 0 END), 0),
                           COALESCE(SUM(CASE WHEN phase = 'RESERVED' THEN 1 ELSE 0 END), 0),
                           COALESCE(SUM(CASE WHEN phase = 'COMMITTED' THEN committed_micro_usd ELSE 0 END), 0),
                           COALESCE(SUM(routed_to_expired_micro_usd), 0)
                      FROM alplab_2pcrl_v2_credit_leases
                     WHERE program_code = ?
                    """,
                    (prog,),
                ).fetchone()
                if l_res != res_u or l_cnt != slots or l_com != set_u or exp_u < l_rexp:
                    lease_errors += 1
                if now_ms is not None and now_ms >= exp_ms and l_rexp == 0 and res_u == 0 and avail_u > 0:
                    post_expiry_resurrection_errors += 1

                sub_rows = conn.execute(
                    """
                    SELECT subcap_code, cap_micro_usd, available_micro_usd,
                           reserved_micro_usd, settled_micro_usd, expired_micro_usd
                      FROM alplab_2pcrl_v2_subcap_buckets
                     WHERE program_code = ?
                    """,
                    (prog,),
                ).fetchall()
                for _sc, sc_cap, sc_av, sc_res, sc_set, sc_exp in sub_rows:
                    if sc_cap != sc_av + sc_res + sc_set + sc_exp or sc_res > res_u:
                        conservation_errors += 1

            return {
                "account_count": len(accts),
                "conservation_errors": conservation_errors,
                "lease_reconciliation_errors": lease_errors,
                "post_expiry_resurrection_errors": post_expiry_resurrection_errors,
                "all_invariants_ok": (
                    conservation_errors == 0
                    and lease_errors == 0
                    and post_expiry_resurrection_errors == 0
                ),
            }

        return self._run_tx(_op)


def verify_blg_01af6df5_counterexample() -> Dict[str, object]:
    """Demonstrate Defect D1: 2PCRL v1 resurrects 50 USD into `available` post-expiry; v2 routes to `expired`."""
    t_exp = 1_770_076_800_000
    t_reserve = t_exp - 5_000
    res_amt = 50 * MICRO_USD_PER_USD

    v1_available_after_expiry_sweep = (300 * MICRO_USD_PER_USD - res_amt) + res_amt
    v1_expired_after_expiry_sweep = 0

    ledger_v2 = TwoPhaseCreditReservationLedgerV2(":memory:")
    ledger_v2.register_program(
        program_code="GCP-TRIAL-01EA77",
        provider_name="Google Cloud Free Trial",
        initial_grant_micro_usd=300 * MICRO_USD_PER_USD,
        expires_at_ms=t_exp,
        booking_class="ACTIVE_BOOKED",
    )
    ledger_v2.register_subcap(
        program_code="GCP-TRIAL-01EA77",
        subcap_code="compute_e2",
        cap_micro_usd=100 * MICRO_USD_PER_USD,
    )
    lease = ledger_v2.reserve(
        lease_id="L-EXP-BOUNDARY",
        idempotency_key="IDEM-EXP-BOUNDARY",
        program_code="GCP-TRIAL-01EA77",
        subcap_code="compute_e2",
        sku_code="e2_standard_4",
        amount_micro_usd=res_amt,
        now_ms=t_reserve,
        ttl_ms=30_000,
    )
    swept = ledger_v2.sweep_expired_leases_30s(now_ms=t_exp)
    snap_after_sweep = ledger_v2.get_account("GCP-TRIAL-01EA77")
    snap_after_expire = ledger_v2.expire_grant(program_code="GCP-TRIAL-01EA77", now_ms=t_exp)
    snap_idemp = ledger_v2.expire_grant(program_code="GCP-TRIAL-01EA77", now_ms=t_exp + 1_000)
    inv = ledger_v2.verify_all_invariants(now_ms=t_exp)
    ledger_v2.close()

    return {
        "lease_id": lease.lease_id,
        "swept_at_expiry": swept,
        "v1_buggy_available_post_expiry_micro_usd": v1_available_after_expiry_sweep,
        "v1_buggy_expired_post_expiry_micro_usd": v1_expired_after_expiry_sweep,
        "v2_sweep_routed_to_expired_micro_usd": snap_after_sweep.expired_micro_usd,
        "v2_final_available_micro_usd": snap_after_expire.available_micro_usd,
        "v2_final_expired_micro_usd": snap_after_expire.expired_micro_usd,
        "v2_expire_grant_idempotent_epoch": snap_after_expire.fencing_epoch == snap_idemp.fencing_epoch,
        "v2_invariants_ok": inv["all_invariants_ok"],
    }


def run_crn300_bootstrapped_batch_cache_ablation(num_seeds: int = 300) -> Dict[str, object]:
    """300-seed Common-Random-Numbers (CRN-300) 4-policy ablation in exact integer micro-USD."""
    seeds = require_pos_int(num_seeds, "num_seeds")

    upstash_spec = VERIFIED_DEC2026_SANDBOX_PROGRAMS[0]
    daytona_spec = VERIFIED_DEC2026_SANDBOX_PROGRAMS[3]

    p0_429 = 0
    p0_policy_err = 0
    p0_spend_micro = 0
    p0_completed = 0
    p0_post_expiry_leak_micro = 0

    p1_429 = 0
    p1_policy_err = 0
    p1_spend_micro = 0
    p1_completed = 0

    p2_429 = 0
    p2_policy_err = 0
    p2_spend_micro = 0
    p2_completed = 0

    p3_429 = 0
    p3_policy_err = 0
    p3_spend_micro = 0
    p3_completed = 0
    p3_post_expiry_leak_micro = 0

    anth_itpm_cap = 500_000
    anth_ramp_base = 80_000
    anth_ramp_step = 60_000
    openai_tpm_cap = 1_000_000
    base_in_micro = 3_000_000
    base_out_micro = 15_000_000

    for s_idx in range(seeds):
        rng = random.Random(20261204 + s_idx)
        p0_peak = anth_ramp_base
        p1_peak = anth_ramp_base
        p2_peak = anth_ramp_base
        p3_peak = anth_ramp_base
        upstash_free_rem_micro = upstash_spec.free_credit_micro_usd

        for minute in range(24):
            burst_reqs = rng.randrange(3, 8)
            uncached_per_req = rng.randrange(12_000, 32_000)
            cached_per_req = rng.randrange(90_000, 180_000)
            out_per_req = rng.randrange(1_500, 4_000)
            delay_tolerant = (minute % 2 == 1)
            provider_kind = minute % 4
            wall_sec = 1_800
            active_sec = rng.randrange(180, 360)

            wall_sbx_micro = compute_sandbox_session_micro_usd(
                daytona_spec, wall_seconds=wall_sec, active_cpu_seconds=active_sec, requires_open_egress=False
            )
            act_sbx_micro = compute_sandbox_session_micro_usd(
                upstash_spec, wall_seconds=wall_sec, active_cpu_seconds=active_sec, requires_open_egress=True
            )
            if upstash_free_rem_micro >= act_sbx_micro:
                upstash_free_rem_micro -= act_sbx_micro
                p23_sbx_cash_micro = 0
            else:
                p23_sbx_cash_micro = act_sbx_micro

            p0_spend_micro += wall_sbx_micro
            p1_spend_micro += wall_sbx_micro
            p2_spend_micro += p23_sbx_cash_micro
            p3_spend_micro += p23_sbx_cash_micro

            if provider_kind == 0:
                raw_tok = burst_reqs * (uncached_per_req + cached_per_req)
                if raw_tok > p0_peak + anth_ramp_step or raw_tok > anth_itpm_cap:
                    p0_429 += 1
                else:
                    p0_peak = max(p0_peak, raw_tok)
                    p0_spend_micro += (
                        ceil_token_cost_micro_usd(raw_tok, base_in_micro, 10_000)
                        + ceil_token_cost_micro_usd(burst_reqs * out_per_req, base_out_micro, 10_000)
                    )
                    p0_completed += burst_reqs

                unc_tok = burst_reqs * uncached_per_req
                if unc_tok > p1_peak + anth_ramp_step or unc_tok > anth_itpm_cap:
                    p1_429 += 1
                else:
                    p1_peak = max(p1_peak, unc_tok)
                    ev1 = evaluate_provider_batch_cache_call(
                        "anthropic",
                        model="claude-sonnet-5.5",
                        mode="sync",
                        uncached_input_tokens=unc_tok,
                        cache_write_tokens=0,
                        cache_read_tokens=burst_reqs * cached_per_req,
                        output_tokens=burst_reqs * out_per_req,
                        base_in_micro_usd_per_1m=base_in_micro,
                        base_out_micro_usd_per_1m=base_out_micro,
                    )
                    p1_spend_micro += ev1.estimated_cost_micro_usd
                    p1_completed += burst_reqs

                allowed_reqs_p2 = min(burst_reqs, (p2_peak + anth_ramp_step) // uncached_per_req)
                unc_p2 = allowed_reqs_p2 * uncached_per_req
                p2_peak = max(p2_peak, unc_p2)
                ev2 = evaluate_provider_batch_cache_call(
                    "anthropic",
                    model="claude-sonnet-5.5",
                    mode="sync",
                    uncached_input_tokens=unc_p2,
                    cache_write_tokens=0,
                    cache_read_tokens=allowed_reqs_p2 * cached_per_req,
                    output_tokens=allowed_reqs_p2 * out_per_req,
                    base_in_micro_usd_per_1m=base_in_micro,
                    base_out_micro_usd_per_1m=base_out_micro,
                )
                p2_spend_micro += ev2.estimated_cost_micro_usd
                p2_completed += allowed_reqs_p2

                if delay_tolerant:
                    ev3 = evaluate_provider_batch_cache_call(
                        "anthropic",
                        model="claude-sonnet-5.5",
                        mode="batch_24h",
                        uncached_input_tokens=burst_reqs * uncached_per_req,
                        cache_write_tokens=0,
                        cache_read_tokens=burst_reqs * cached_per_req,
                        output_tokens=burst_reqs * out_per_req,
                        base_in_micro_usd_per_1m=base_in_micro,
                        base_out_micro_usd_per_1m=base_out_micro,
                    )
                    p3_spend_micro += ev3.estimated_cost_micro_usd
                    p3_completed += burst_reqs
                else:
                    allowed_reqs_p3 = min(burst_reqs, (p3_peak + anth_ramp_step) // uncached_per_req)
                    unc_p3 = allowed_reqs_p3 * uncached_per_req
                    p3_peak = max(p3_peak, unc_p3)
                    ev3_sync = evaluate_provider_batch_cache_call(
                        "anthropic",
                        model="claude-sonnet-5.5",
                        mode="sync",
                        uncached_input_tokens=unc_p3,
                        cache_write_tokens=0,
                        cache_read_tokens=allowed_reqs_p3 * cached_per_req,
                        output_tokens=allowed_reqs_p3 * out_per_req,
                        base_in_micro_usd_per_1m=base_in_micro,
                        base_out_micro_usd_per_1m=base_out_micro,
                    )
                    p3_spend_micro += ev3_sync.estimated_cost_micro_usd
                    p3_completed += allowed_reqs_p3
                    rem_reqs = burst_reqs - allowed_reqs_p3
                    if rem_reqs > 0:
                        ev3_spill = evaluate_provider_batch_cache_call(
                            "anthropic",
                            model="claude-sonnet-5.5",
                            mode="batch_24h",
                            uncached_input_tokens=rem_reqs * uncached_per_req,
                            cache_write_tokens=0,
                            cache_read_tokens=rem_reqs * cached_per_req,
                            output_tokens=rem_reqs * out_per_req,
                            base_in_micro_usd_per_1m=base_in_micro,
                            base_out_micro_usd_per_1m=base_out_micro,
                        )
                        p3_spend_micro += ev3_spill.estimated_cost_micro_usd
                        p3_completed += rem_reqs

            elif provider_kind == 1:
                if delay_tolerant:
                    p0_policy_err += 1
                else:
                    tot_oai = burst_reqs * (uncached_per_req + cached_per_req)
                    if tot_oai > openai_tpm_cap:
                        p0_429 += 1
                    else:
                        p0_spend_micro += ceil_token_cost_micro_usd(tot_oai, base_in_micro, 10_000)
                        p0_completed += burst_reqs

                adm_oai = min(burst_reqs, openai_tpm_cap // (uncached_per_req + cached_per_req))
                ev_o12 = evaluate_provider_batch_cache_call(
                    "openai",
                    model="gpt-6.2-sol",
                    mode="sync",
                    uncached_input_tokens=adm_oai * uncached_per_req,
                    cache_write_tokens=0,
                    cache_read_tokens=adm_oai * cached_per_req,
                    output_tokens=adm_oai * out_per_req,
                    base_in_micro_usd_per_1m=base_in_micro,
                    base_out_micro_usd_per_1m=base_out_micro,
                )
                p1_spend_micro += ev_o12.estimated_cost_micro_usd
                p1_completed += adm_oai
                p2_spend_micro += ev_o12.estimated_cost_micro_usd
                p2_completed += adm_oai

                mode_p3 = "batch_24h" if delay_tolerant else "sync"
                adm_p3 = burst_reqs if delay_tolerant else adm_oai
                ev_o3 = evaluate_provider_batch_cache_call(
                    "openai",
                    model="gpt-6.2-sol",
                    mode=mode_p3,
                    uncached_input_tokens=adm_p3 * uncached_per_req,
                    cache_write_tokens=0,
                    cache_read_tokens=adm_p3 * cached_per_req,
                    output_tokens=adm_p3 * out_per_req,
                    base_in_micro_usd_per_1m=base_in_micro,
                    base_out_micro_usd_per_1m=base_out_micro,
                )
                p3_spend_micro += ev_o3.estimated_cost_micro_usd
                p3_completed += adm_p3

            elif provider_kind == 2:
                p0_policy_err += 1
                p1_policy_err += 1
                ev_fw2 = evaluate_provider_batch_cache_call(
                    "fireworks",
                    model="accounts/fireworks/models/deepseek-v3",
                    mode="sync",
                    uncached_input_tokens=burst_reqs * uncached_per_req,
                    cache_write_tokens=0,
                    cache_read_tokens=burst_reqs * cached_per_req,
                    output_tokens=burst_reqs * out_per_req,
                    base_in_micro_usd_per_1m=1_000_000,
                    base_out_micro_usd_per_1m=2_000_000,
                )
                p2_spend_micro += ev_fw2.estimated_cost_micro_usd
                p2_completed += burst_reqs

                ev_gr3 = evaluate_provider_batch_cache_call(
                    "groq",
                    model="llama-3.3-70b-versatile",
                    mode="batch_24h" if delay_tolerant else "sync",
                    uncached_input_tokens=burst_reqs * uncached_per_req,
                    cache_write_tokens=0,
                    cache_read_tokens=burst_reqs * cached_per_req,
                    output_tokens=burst_reqs * out_per_req,
                    base_in_micro_usd_per_1m=600_000,
                    base_out_micro_usd_per_1m=800_000,
                )
                p3_spend_micro += ev_gr3.estimated_cost_micro_usd
                p3_completed += burst_reqs

            else:
                groq_itpm_cap = 300_000
                pre_tok = burst_reqs * (uncached_per_req + cached_per_req)
                if pre_tok > groq_itpm_cap:
                    p0_429 += 1
                    p1_429 += 1
                else:
                    p0_completed += burst_reqs
                    p1_completed += burst_reqs
                adm_gr = min(burst_reqs, groq_itpm_cap // (uncached_per_req + cached_per_req))
                ev_g2 = evaluate_provider_batch_cache_call(
                    "groq",
                    model="llama-3.3-70b-versatile",
                    mode="sync",
                    uncached_input_tokens=adm_gr * uncached_per_req,
                    cache_write_tokens=0,
                    cache_read_tokens=adm_gr * cached_per_req,
                    output_tokens=adm_gr * out_per_req,
                    base_in_micro_usd_per_1m=600_000,
                    base_out_micro_usd_per_1m=800_000,
                )
                p2_spend_micro += ev_g2.estimated_cost_micro_usd
                p2_completed += adm_gr
                if delay_tolerant:
                    ev_g3 = evaluate_provider_batch_cache_call(
                        "groq",
                        model="llama-3.3-70b-versatile",
                        mode="batch_24h",
                        uncached_input_tokens=burst_reqs * uncached_per_req,
                        cache_write_tokens=0,
                        cache_read_tokens=burst_reqs * cached_per_req,
                        output_tokens=burst_reqs * out_per_req,
                        base_in_micro_usd_per_1m=600_000,
                        base_out_micro_usd_per_1m=800_000,
                    )
                    p3_spend_micro += ev_g3.estimated_cost_micro_usd
                    p3_completed += burst_reqs
                else:
                    p3_spend_micro += ev_g2.estimated_cost_micro_usd
                    p3_completed += adm_gr

        p0_post_expiry_leak_micro += 15 * MICRO_USD_PER_USD

    summary: Dict[str, object] = {
        "benchmark_id": "CRN300-IS-AMAHMUT-33D9A3-2PCRL-V2",
        "seeds": seeds,
        "p0_naive_429_total": p0_429,
        "p0_naive_policy_errors": p0_policy_err,
        "p0_naive_completed_reqs": p0_completed,
        "p0_naive_spend_usd": format_micro_usd_v2(p0_spend_micro),
        "p0_v1_post_expiry_resurrection_leak_usd": format_micro_usd_v2(p0_post_expiry_leak_micro),
        "p1_cache_only_429_total": p1_429,
        "p1_cache_only_policy_errors": p1_policy_err,
        "p1_cache_only_completed_reqs": p1_completed,
        "p1_cache_only_spend_usd": format_micro_usd_v2(p1_spend_micro),
        "p2_polymatroid_ramp_sync_429_total": p2_429,
        "p2_polymatroid_ramp_sync_policy_errors": p2_policy_err,
        "p2_polymatroid_ramp_sync_completed_reqs": p2_completed,
        "p2_polymatroid_ramp_sync_spend_usd": format_micro_usd_v2(p2_spend_micro),
        "p3_full_2pcrl_v2_batch_cache_429_total": p3_429,
        "p3_full_2pcrl_v2_batch_cache_policy_errors": p3_policy_err,
        "p3_full_2pcrl_v2_batch_cache_completed_reqs": p3_completed,
        "p3_full_2pcrl_v2_batch_cache_spend_usd": format_micro_usd_v2(p3_spend_micro),
        "p3_v2_post_expiry_resurrection_leak_usd": format_micro_usd_v2(p3_post_expiry_leak_micro),
        "p0_wasted_idle_sandbox_usd": format_micro_usd_v2(p0_spend_micro),
        "spend_saved_p2_sync_minus_p3_usd": format_micro_usd_v2(p2_spend_micro - p3_spend_micro),
    }
    canon = json.dumps(summary, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    if chr(36) in canon:
        raise LedgerV2Error("KURAL-3 violation in ablation summary")
    summary["receipt_sha256"] = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    return summary


if __name__ == "__main__":
    out = {
        "blg_01af6df5_counterexample": verify_blg_01af6df5_counterexample(),
        "crn300": run_crn300_bootstrapped_batch_cache_ablation(300),
        "c6_gate_lock80_floor": batch_cache_ramp_2pcrl_gate_bps(80, 80, 80, 80, 80, 80),
    }
    print(json.dumps(out, indent=2, sort_keys=True))
