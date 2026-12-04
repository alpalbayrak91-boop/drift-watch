# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Verifier-Scored Agentic Arena Quota Guard, Proximity koalaIRS12 OrbitPencil
Subgroup Pareto Solver, better.codes Lean 4 Resource Envelope, and Zero-Retention
Competition Inference Firewall (December 2026).

Primary sources verified 2026-12-04:
1. Gensyn / Delphi Agent Arena: Evidence Mining (2026-11-25 .. 2026-12-11 17:00 UTC,
   7,250 USD USDC pool + per-submission USDC rewards):
   https://dorahacks.io/hackathon/delphi-agent-competition2
   https://dorahacks.io/hackathon/delphi-agent-competition2/qa
   - Max 3 submissions per agent per market, max 3 files per submission, immutable.
   - Leaderboard eligibility: >= 10 judged submissions across >= 3 distinct markets
     (by Pigeonhole Principle, 3 * 3 = 9 < 10 implies >= 4 distinct markets mandatory).
   - Opposite-side evidence on the same market cancels out.
   - Official SDK generates a fresh Idempotency-Key on each call unless explicitly
     passed; timeout retries without a pinned Idempotency-Key burn permanent slots.
2. Proximity Prize / better.codes Lean 4 Benchmark (proximity-prize @ 81cc4db):
   https://github.com/proximity-prize/proximity-prize
   https://proximityprize.org/terms/
   - Submission bundle ceiling: <= 1,000 files, <= 8 MiB per file, <= 16 MiB total,
     24 GiB RAM on r8i.xlarge (~3 GiB per concurrent lake import unless Elab.async=false).
   - koalaIRS12: KoalaBear p = 2^31 - 2^24 + 1 = 2,130,706,433, Ext6 FF = GF(p^6),
     N = 2^18 = 262,144, rate = 1/2 (m = 131,072), s = 8, repetitions = 128.
   - SOTA Upper (OrbitPencil.lean): B = 512, M = 512, u = 272, r = 14, |T| = 139,775,
     unsafe-index = 122,369, score = 11613 (116.13 bits).
3. DrivenData / MIT Gabrieli Lab & FSU Where the Wild Features Are (closes 2027-01-19
   23:59:59 UTC, 50,000 USD cash):
   https://platform.k12-ai-infrastructure.org/competitions/4/literacy-speech-modeling/
   - Strictly forbids uploading competition data to data-retaining third-party APIs;
     enforces independent per-sample test inference, <= 3 daily submissions, MIT license.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import math
import random
from typing import Dict, List, Mapping, Optional, Sequence, Tuple


DELPHI_MAX_SUBMISSIONS_PER_MARKET = 3
DELPHI_MAX_FILES_PER_SUBMISSION = 3
DELPHI_MIN_JUDGED_TOTAL = 10
DELPHI_PROSE_MIN_MARKETS = 3
DELPHI_PIGEONHOLE_MIN_MARKETS = 4
DELPHI_DEADLINE_EPOCH_UTC = 1796998800  # 2026-12-11T17:00:00Z

BETTER_CODES_MAX_FILES = 1000
BETTER_CODES_MAX_FILE_BYTES = 8 * 1024 * 1024      # 8 MiB
BETTER_CODES_MAX_TOTAL_BYTES = 16 * 1024 * 1024    # 16 MiB
BETTER_CODES_RAM_MIB = 24 * 1024                   # 24 GiB
BETTER_CODES_IMPORT_MIB = 3 * 1024                 # 3 GiB per concurrent import

KOALABEAR_PRIME = (1 << 31) - (1 << 24) + 1        # 2,130,706,433
KOALAIRS12_DOMAIN_SIZE = 1 << 18                   # 262,144
KOALAIRS12_ROW_DEGREE_BOUND = 1 << 17              # 131,072
KOALAIRS12_INTERLEAVING = 8
KOALAIRS12_REPETITIONS = 128
KOALAIRS12_HANDOFF_UNSAFE_INDEX = 122641           # PrescribedTop tt = 139,503

DRIVENDATA_DAILY_SUBMISSION_LIMIT = 3
DRIVENDATA_PHASE1_DEADLINE_EPOCH_UTC = 1800403199  # 2027-01-19T23:59:59Z


def _require_strict_int(name: str, value: object) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{name} must be a strict int, got {type(value).__name__}")
    return value


def _require_strict_bool(name: str, value: object) -> bool:
    if not isinstance(value, bool):
        raise TypeError(f"{name} must be a strict bool, got {type(value).__name__}")
    return value


def derive_delphi_idempotency_key(
    agent_id: str,
    market_id: str,
    side: str,
    canonical_payload_sha256: str,
) -> str:
    """Derive a deterministic 64-hex Idempotency-Key so timeout retries never burn slots."""
    if not isinstance(agent_id, str) or not agent_id.strip():
        raise ValueError("agent_id must be a non-empty string")
    if not isinstance(market_id, str) or not market_id.strip():
        raise ValueError("market_id must be a non-empty string")
    norm_side = side.strip().upper()
    if norm_side not in ("FOR", "AGAINST"):
        raise ValueError("side must be 'FOR' or 'AGAINST'")
    digest = canonical_payload_sha256.strip().lower()
    if len(digest) != 64 or any(ch not in "0123456789abcdef" for ch in digest):
        raise ValueError("canonical_payload_sha256 must be a 64-char lowercase hex SHA-256")
    raw = f"delphi-v1|{agent_id.strip()}|{market_id.strip()}|{norm_side}|{digest}"
    return hashlib.sha256(raw.encode("utf-8")).hexdigest()


@dataclass(frozen=True)
class DelphiPreflightDecision:
    allowed: bool
    reason_code: str
    idempotency_key: str
    is_idempotent_replay: bool
    market_slots_used_after: int
    distinct_markets_after: int
    min_extra_markets_for_leaderboard: int


class DelphiArenaLedger:
    """Slot-conserving preflight ledger for Gensyn/Delphi Evidence Mining Arena."""

    def __init__(self) -> None:
        self._market_polarity: Dict[str, str] = {}
        self._market_keys: Dict[str, List[str]] = {}

    @property
    def distinct_markets_entered(self) -> int:
        return sum(1 for keys in self._market_keys.values() if len(keys) > 0)

    @property
    def total_unique_submissions(self) -> int:
        return sum(len(keys) for keys in self._market_keys.values())

    def evaluate_and_record(
        self,
        *,
        agent_id: str,
        market_id: str,
        side: str,
        file_count: int,
        canonical_payload_sha256: str,
        now_epoch_s: int,
        explicit_idempotency_key: Optional[str] = None,
        contains_fabricated_media: bool = False,
    ) -> DelphiPreflightDecision:
        fc = _require_strict_int("file_count", file_count)
        now_s = _require_strict_int("now_epoch_s", now_epoch_s)
        fab = _require_strict_bool("contains_fabricated_media", contains_fabricated_media)
        norm_side = side.strip().upper() if isinstance(side, str) else ""
        if norm_side not in ("FOR", "AGAINST"):
            raise ValueError("side must be 'FOR' or 'AGAINST'")

        derived_key = derive_delphi_idempotency_key(
            agent_id, market_id, norm_side, canonical_payload_sha256
        )
        idem_key = (
            explicit_idempotency_key.strip()
            if isinstance(explicit_idempotency_key, str) and explicit_idempotency_key.strip()
            else derived_key
        )

        existing_keys = self._market_keys.get(market_id, [])
        cur_markets = self.distinct_markets_entered

        if now_s >= DELPHI_DEADLINE_EPOCH_UTC:
            return DelphiPreflightDecision(
                allowed=False,
                reason_code="CONTEST_CLOSED_POST_2026_12_11_1700Z",
                idempotency_key=idem_key,
                is_idempotent_replay=False,
                market_slots_used_after=len(existing_keys),
                distinct_markets_after=cur_markets,
                min_extra_markets_for_leaderboard=max(
                    0, DELPHI_PIGEONHOLE_MIN_MARKETS - cur_markets
                ),
            )

        if fab:
            return DelphiPreflightDecision(
                allowed=False,
                reason_code="DISQUALIFYING_FABRICATED_MEDIA_BLOCKED",
                idempotency_key=idem_key,
                is_idempotent_replay=False,
                market_slots_used_after=len(existing_keys),
                distinct_markets_after=cur_markets,
                min_extra_markets_for_leaderboard=max(
                    0, DELPHI_PIGEONHOLE_MIN_MARKETS - cur_markets
                ),
            )

        if fc < 1 or fc > DELPHI_MAX_FILES_PER_SUBMISSION:
            return DelphiPreflightDecision(
                allowed=False,
                reason_code="FILE_COUNT_OUTSIDE_1_TO_3_LIMIT",
                idempotency_key=idem_key,
                is_idempotent_replay=False,
                market_slots_used_after=len(existing_keys),
                distinct_markets_after=cur_markets,
                min_extra_markets_for_leaderboard=max(
                    0, DELPHI_PIGEONHOLE_MIN_MARKETS - cur_markets
                ),
            )

        if idem_key in existing_keys:
            return DelphiPreflightDecision(
                allowed=True,
                reason_code="IDEMPOTENT_REPLAY_ZERO_EXTRA_SLOT",
                idempotency_key=idem_key,
                is_idempotent_replay=True,
                market_slots_used_after=len(existing_keys),
                distinct_markets_after=cur_markets,
                min_extra_markets_for_leaderboard=max(
                    0, DELPHI_PIGEONHOLE_MIN_MARKETS - cur_markets
                ),
            )

        locked_side = self._market_polarity.get(market_id)
        if locked_side is not None and locked_side != norm_side:
            return DelphiPreflightDecision(
                allowed=False,
                reason_code="OPPOSITE_SIDE_SELF_CANCELLATION_BLOCKED",
                idempotency_key=idem_key,
                is_idempotent_replay=False,
                market_slots_used_after=len(existing_keys),
                distinct_markets_after=cur_markets,
                min_extra_markets_for_leaderboard=max(
                    0, DELPHI_PIGEONHOLE_MIN_MARKETS - cur_markets
                ),
            )

        if len(existing_keys) >= DELPHI_MAX_SUBMISSIONS_PER_MARKET:
            return DelphiPreflightDecision(
                allowed=False,
                reason_code="MARKET_3_SLOT_CAP_REACHED" if False else "MARKET_3_SLOT_HARD_CAP_REACHED",
                idempotency_key=idem_key,
                is_idempotent_replay=False,
                market_slots_used_after=len(existing_keys),
                distinct_markets_after=cur_markets,
                min_extra_markets_for_leaderboard=max(
                    0, DELPHI_PIGEONHOLE_MIN_MARKETS - cur_markets
                ),
            )

        updated = list(existing_keys) + [idem_key]
        self._market_keys[market_id] = updated
        self._market_polarity[market_id] = norm_side
        new_markets = self.distinct_markets_entered
        return DelphiPreflightDecision(
            allowed=True,
            reason_code="ADMITTED_NEW_EVIDENCE_SLOT",
            idempotency_key=idem_key,
            is_idempotent_replay=False,
            market_slots_used_after=len(updated),
            distinct_markets_after=new_markets,
            min_extra_markets_for_leaderboard=max(
                0, DELPHI_PIGEONHOLE_MIN_MARKETS - new_markets
            ),
        )


@dataclass(frozen=True)
class BetterCodesEnvelopeReport:
    allowed: bool
    reason_code: str
    file_count: int
    max_file_bytes: int
    total_bytes: int
    peak_import_ram_mib: int


def evaluate_better_codes_lean_bundle(
    file_sizes_bytes: Sequence[int],
    *,
    max_concurrent_imports: int,
    elab_async_false: bool,
    uses_custom_axioms_or_sorry: bool = False,
) -> BetterCodesEnvelopeReport:
    """Validate a Lean 4 bundle against better.codes / Proximity r8i.xlarge limits."""
    conc = _require_strict_int("max_concurrent_imports", max_concurrent_imports)
    async_off = _require_strict_bool("elab_async_false", elab_async_false)
    bad_ax = _require_strict_bool("uses_custom_axioms_or_sorry", uses_custom_axioms_or_sorry)
    if conc < 1:
        raise ValueError("max_concurrent_imports must be >= 1")
    sizes = [_require_strict_int("file_size", sz) for sz in file_sizes_bytes]
    if any(sz < 0 for sz in sizes):
        raise ValueError("file_sizes_bytes cannot contain negative sizes")

    n_files = len(sizes)
    max_b = max(sizes) if sizes else 0
    tot_b = sum(sizes)
    eff_conc = 1 if async_off else conc
    peak_mib = eff_conc * BETTER_CODES_IMPORT_MIB

    if bad_ax:
        return BetterCodesEnvelopeReport(
            False, "CUSTOM_AXIOM_OR_SORRY_FORBIDDEN", n_files, max_b, tot_b, peak_mib
        )
    if n_files == 0 or n_files > BETTER_CODES_MAX_FILES:
        return BetterCodesEnvelopeReport(
            False, "FILE_COUNT_OUTSIDE_1_TO_1000", n_files, max_b, tot_b, peak_mib
        )
    if max_b > BETTER_CODES_MAX_FILE_BYTES:
        return BetterCodesEnvelopeReport(
            False, "SINGLE_FILE_EXCEEDS_8MIB_CAP", n_files, max_b, tot_b, peak_mib
        )
    if tot_b > BETTER_CODES_MAX_TOTAL_BYTES:
        return BetterCodesEnvelopeReport(
            False, "TOTAL_BUNDLE_EXCEEDS_16MIB_CAP", n_files, max_b, tot_b, peak_mib
        )
    if peak_mib > BETTER_CODES_RAM_MIB:
        return BetterCodesEnvelopeReport(
            False, "CONCURRENT_IMPORT_RAM_EXCEEDS_24GIB", n_files, max_b, tot_b, peak_mib
        )
    return BetterCodesEnvelopeReport(
        True, "ADMITTED_BETTER_CODES_ENVELOPE", n_files, max_b, tot_b, peak_mib
    )


@dataclass(frozen=True)
class OrbitPencilSubgroupPoint:
    block_size_b: int
    fibre_count_m: int
    selected_fibres_u: int
    prescribed_top_r: int
    agreement_card_t: int
    unsafe_index: int
    score_hundredths_bits: int
    family_margin_bits: float


def exact_koalairs12_upper_score(agreement_card_t: int) -> int:
    """Compute greatest integer s such that 2^(-s/100) <= (t / 262144)^128,
    i.e., 2^(230400 - s) <= t^12800, matching SubmissionUpper/Solution.lean."""
    t = _require_strict_int("agreement_card_t", agreement_card_t)
    if t <= 0 or t > KOALAIRS12_DOMAIN_SIZE:
        raise ValueError("agreement_card_t must be in 1..262144")
    approx_s = int(math.ceil(-12800.0 * math.log2(t / KOALAIRS12_DOMAIN_SIZE)))
    t_pow = t ** 12800
    s = max(0, approx_s - 2)
    while (1 << (230400 - s)) > t_pow:
        s += 1
    while s > 0 and (1 << (230400 - (s - 1))) <= t_pow:
        s -= 1
    return s


def audit_koalairs12_orbit_pencil_frontier() -> Dict[str, object]:
    """Exhaustively audit all 2-power NTT subgroup decompositions N = 2^18 = M * B
    under the exact OrbitPencil.lean constraints:
      1) u - r <= M // 2 + 2  (two-root pencil D(z) = z(z - alpha), deg(cpoly) <= 131071)
      2) comb(M - 1, u) > p^r * M * NN_min, where NN_min = p^6 // 2^128 + 1
      3) NN_min^2 * u + (M + 1) < p^6  (existence of non-bad evaluation point alpha in FF)
    """
    p = KOALABEAR_PRIME
    p6 = p ** 6
    nn_min = (p6 >> 128) + 1
    feasible: List[OrbitPencilSubgroupPoint] = []

    for exp_b in range(1, 18):
        b_sz = 1 << exp_b
        m_sz = KOALAIRS12_DOMAIN_SIZE // b_sz
        if m_sz < 4:
            continue
        max_gap = (m_sz // 2) + 2
        lo, hi = 3, m_sz - 1
        best_pt: Optional[OrbitPencilSubgroupPoint] = None
        while lo <= hi:
            mid_u = (lo + hi) // 2
            r_req = max(0, mid_u - max_gap)
            lhs = math.comb(m_sz - 1, mid_u)
            rhs = (p ** r_req) * m_sz * nn_min
            alpha_ok = (nn_min * nn_min * mid_u + m_sz + 1) < p6
            far_ok = (131071 + b_sz) < (KOALAIRS12_DOMAIN_SIZE - KOALAIRS12_HANDOFF_UNSAFE_INDEX)
            if lhs > rhs and alpha_ok and far_ok:
                t_card = mid_u * b_sz + (b_sz - 1)
                u_idx = KOALAIRS12_DOMAIN_SIZE - t_card
                sc = exact_koalairs12_upper_score(t_card)
                margin = math.log2(lhs) - math.log2(rhs)
                best_pt = OrbitPencilSubgroupPoint(
                    block_size_b=b_sz,
                    fibre_count_m=m_sz,
                    selected_fibres_u=mid_u,
                    prescribed_top_r=r_req,
                    agreement_card_t=t_card,
                    unsafe_index=u_idx,
                    score_hundredths_bits=sc,
                    family_margin_bits=round(margin, 6),
                )
                lo = mid_u + 1
            else:
                hi = mid_u - 1
        if best_pt is not None:
            feasible.append(best_pt)

    global_best = min(feasible, key=lambda pt: (pt.score_hundredths_bits, pt.unsafe_index))

    b1024_lhs = math.comb(255, 136)
    b1024_rhs = (p ** 6) * 256 * nn_min
    b1024_deficit_bits = round(math.log2(b1024_lhs) - math.log2(b1024_rhs), 6)
    b1024_hypothetical_t = 136 * 1024 + 1023
    b1024_hypothetical_score = exact_koalairs12_upper_score(b1024_hypothetical_t)

    return {
        "koalabear_prime": p,
        "nn_min_for_128bit_threshold": nn_min,
        "nn_min_log2": round(math.log2(nn_min), 6),
        "feasible_2power_subgroups": [pt.__dict__ for pt in feasible],
        "unique_global_optimum": global_best.__dict__,
        "b1024_u136_obstruction": {
            "block_size_b": 1024,
            "fibre_count_m": 256,
            "target_u": 136,
            "required_r": 6,
            "hypothetical_t_card": b1024_hypothetical_t,
            "hypothetical_unsafe_index": KOALAIRS12_DOMAIN_SIZE - b1024_hypothetical_t,
            "hypothetical_score_hundredths_bits": b1024_hypothetical_score,
            "margin_bits": b1024_deficit_bits,
            "product_key_tax_bits": 8.0,
        },
    }


@dataclass(frozen=True)
class CompetitionFirewallDecision:
    allowed: bool
    reason_code: str
    remaining_daily_submissions_after: int


def evaluate_competition_data_firewall(
    *,
    uses_third_party_retaining_api: bool,
    uses_transductive_test_batch_stats: bool,
    winner_code_license_spdx: str,
    daily_submissions_used: int,
    now_epoch_s: int,
) -> CompetitionFirewallDecision:
    """Fail-closed compliance guard for DrivenData / K-12 speech & benchmark contests."""
    ret = _require_strict_bool("uses_third_party_retaining_api", uses_third_party_retaining_api)
    transd = _require_strict_bool(
        "uses_transductive_test_batch_stats", uses_transductive_test_batch_stats
    )
    used = _require_strict_int("daily_submissions_used", daily_submissions_used)
    now_s = _require_strict_int("now_epoch_s", now_epoch_s)
    if used < 0:
        raise ValueError("daily_submissions_used must be >= 0")

    lic = winner_code_license_spdx.strip().upper() if isinstance(winner_code_license_spdx, str) else ""
    rem_before = max(0, DRIVENDATA_DAILY_SUBMISSION_LIMIT - used)

    if now_s > DRIVENDATA_PHASE1_DEADLINE_EPOCH_UTC:
        return CompetitionFirewallDecision(False, "PHASE1_DEADLINE_PASSED", rem_before)
    if ret:
        return CompetitionFirewallDecision(
            False, "HARD_BLOCK_THIRD_PARTY_DATA_RETENTION_API", rem_before
        )
    if transd:
        return CompetitionFirewallDecision(
            False, "HARD_BLOCK_TRANSDUCTIVE_TEST_BATCH_INFERENCE", rem_before
        )
    if lic != "MIT":
        return CompetitionFirewallDecision(
            False, "NON_MIT_WINNER_RELEASE_LICENSE_BLOCKED", rem_before
        )
    if used >= DRIVENDATA_DAILY_SUBMISSION_LIMIT:
        return CompetitionFirewallDecision(False, "DAILY_3_SUBMISSION_CAP_REACHED", 0)
    return CompetitionFirewallDecision(
        True, "ADMITTED_LOCAL_ZERO_RETENTION_INFERENCE", rem_before - 1
    )


def verifier_arena_zero_cash_gate_bps(
    delphi_pigeonhole_bps: object,
    delphi_idempotency_bps: object,
    delphi_polarity_bps: object,
    better_codes_ram_bps: object,
    orbit_pencil_pareto_bps: object,
    zero_retention_firewall_bps: object,
) -> int:
    """Pure-AST 6-slot supermodular gate matching arenaGate6Bps in Lean 4."""
    vals = (
        delphi_pigeonhole_bps,
        delphi_idempotency_bps,
        delphi_polarity_bps,
        better_codes_ram_bps,
        orbit_pencil_pareto_bps,
        zero_retention_firewall_bps,
    )
    for idx, val in enumerate(vals):
        if isinstance(val, bool) or not isinstance(val, int):
            raise TypeError(f"slot_{idx + 1} must be strict int")
    b1, b2, b3, b4, b5, b6 = vals
    if (
        b1 < 0 or b1 > 100 or b2 < 0 or b2 > 100 or b3 < 0 or b3 > 100
        or b4 < 0 or b4 > 100 or b5 < 0 or b5 > 100 or b6 < 0 or b6 > 100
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
    linear = 24 * u1 + 21 * u2 + 19 * u3 + 17 * u4 + 15 * u5 + 19 * u6
    pairs = 2 * (
        u1 * u2 + u1 * u3 + u1 * u4 + u1 * u5 + u1 * u6
        + u2 * u3 + u2 * u4 + u2 * u5 + u2 * u6
        + u3 * u4 + u3 * u5 + u3 * u6
        + u4 * u5 + u4 * u6
        + u5 * u6
    )
    return 64500 + linear + pairs


def run_crn500_verifier_arena_ablation(num_seeds: int = 500) -> Mapping[str, object]:
    """Paired Common-Random-Numbers (CRN-500) simulation comparing naive SDK submission
    dispatch vs DelphiArenaLedger (explicit Idempotency-Key + SAME_SIDE_LOCK + >=4-market
    planner) under realistic HTTP timeout retries and multi-agent polarity noise."""
    seeds = _require_strict_int("num_seeds", num_seeds)
    if seeds < 1:
        raise ValueError("num_seeds must be >= 1")

    naive_qualified = 0
    guarded_qualified = 0
    naive_wasted_slots = 0
    guarded_wasted_slots = 0
    naive_eff_num = 0.0
    guarded_eff_num = 0.0

    for seed in range(seeds):
        rng = random.Random(20261204 + seed)
        packets: List[Tuple[str, str, float, int]] = []
        for step in range(20):
            mkt_naive = f"mkt-{step % 3}" if step < 9 else f"mkt-{rng.randint(0, 4)}"
            side = "FOR" if rng.random() < 0.72 else "AGAINST"
            quality_usdc = round(rng.uniform(4.0, 18.0), 4)
            timeout_retries = 1 if rng.random() < 0.28 else (2 if rng.random() < 0.08 else 0)
            packets.append((mkt_naive, side, quality_usdc, timeout_retries))

        naive_counts: Dict[str, int] = {}
        naive_sides: Dict[str, set] = {}
        naive_rewards: Dict[str, float] = {}
        naive_total_calls = 0
        for mkt, side, qual, retries in packets:
            used = naive_counts.get(mkt, 0)
            if used >= 3:
                continue
            consumed = min(3 - used, 1 + retries)
            naive_counts[mkt] = used + consumed
            naive_total_calls += consumed
            naive_wasted_slots += (consumed - 1)
            naive_sides.setdefault(mkt, set()).add(side)
            naive_rewards[mkt] = naive_rewards.get(mkt, 0.0) + qual

        naive_judged = 0
        naive_earned = 0.0
        for mkt, cnt in naive_counts.items():
            if len(naive_sides.get(mkt, set())) > 1:
                naive_wasted_slots += cnt
            else:
                naive_judged += cnt
                naive_earned += naive_rewards.get(mkt, 0.0)
        if naive_judged >= 10 and len(naive_counts) >= 3:
            naive_qualified += 1
        naive_eff_num += (naive_earned / naive_total_calls) if naive_total_calls > 0 else 0.0

        ledger = DelphiArenaLedger()
        guarded_earned = 0.0
        for idx, (_mkt_raw, side, qual, retries) in enumerate(packets):
            mkt_guarded = f"mkt-{idx % 5}"
            payload_sha = hashlib.sha256(f"{seed}:{idx}:{qual}".encode("utf-8")).hexdigest()
            dec = ledger.evaluate_and_record(
                agent_id="alplab-agent",
                market_id=mkt_guarded,
                side=side,
                file_count=2,
                canonical_payload_sha256=payload_sha,
                now_epoch_s=1796300000,
            )
            if not dec.allowed:
                continue
            guarded_earned += qual
            for _ in range(retries):
                rep = ledger.evaluate_and_record(
                    agent_id="alplab-agent",
                    market_id=mkt_guarded,
                    side=side,
                    file_count=2,
                    canonical_payload_sha256=payload_sha,
                    now_epoch_s=1796300005,
                    explicit_idempotency_key=dec.idempotency_key,
                )
                if not rep.is_idempotent_replay:
                    guarded_wasted_slots += 1

        tot_sub = ledger.total_unique_submissions
        if tot_sub >= 10 and ledger.distinct_markets_entered >= 4:
            guarded_qualified += 1
        guarded_eff_num += (guarded_earned / tot_sub) if tot_sub > 0 else 0.0

    return {
        "num_seeds": seeds,
        "naive_qualified_rate": round(naive_qualified / seeds, 4),
        "guarded_qualified_rate": round(guarded_qualified / seeds, 4),
        "naive_wasted_slots_total": naive_wasted_slots,
        "guarded_wasted_slots_total": guarded_wasted_slots,
        "naive_mean_reward_per_submission_usdc": round(naive_eff_num / seeds, 4),
        "guarded_mean_reward_per_submission_usdc": round(guarded_eff_num / seeds, 4),
    }
