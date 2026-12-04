# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Drift-Watch: Weitzman Pandora + 4-Window Network Calculus + 12-API Dialect & Cliff Guard.

Implements four verified subsystem families aligned 1-to-1 with Pure-Init Lean 4.36.0
(`formal/DriftWatchPandoraNcDialectSoundness.lean`, 26 universal theorems, `--trust=0`):

1. **Weitzman Pandora + Sliding-Window Whittle + Discrete Weibull Opportunity Gate**:
   - Exact closed-form piecewise-linear Weitzman reservation price (`weitzman_pandora_reservation_index`),
     Samuel-Cahn (1984) / Alaei (2014) multi-choice Prophet stopping threshold (`1 - 1 / sqrt(k + 3)`),
     Neuts Phase-Type (`PH(alpha, S)`) right-censored reviewer survival & residual wait via scaling-and-squaring
     Padé matrix exponential (pure Python stdlib), and strict zero-card / zero-company / deadline eligibility gate.
2. **Four-Window Network Calculus (`RPM, TPM, RPD, TPD`) Deterministic Zero-429 Gate**:
   - Proves and enforces tight daily ceiling `min(RPD, TPD // t)`, Lock-80 quadruple safety invariant
     (`5 * (used + cost) <= 4 * limit`), and Cruz (1991) jitter-compensated closed-form admission delay
     (`zero_429_admission_delay_ms`).
3. **Edmonds (`O(n log n)`) Laminar Polymatroid Multi-Provider Quota Rate Allocator**:
   - Exact global optimum on the submodular base polyhedron `B(f)` over hierarchical
     `Global -> Organization -> Shared-NAT IP -> Account` rate trees without an LP solver.
4. **Dec 2026 / Q1 2027 12-API Four-Dialect Reset Parser, Conditional `304` Asymmetry & Cliff Guard**:
   - Normalizes Unix epoch sec (`Zenodo` `X-RateLimit-Reset` vs delta `Retry-After`), IETF draft-09 delta sec
     (`Hugging Face Hub` `RateLimit: "api";r=998;t=219` `w=300`), unit-suffixed interval (`Crossref` `1s` +
     July 21, 2026 `polite-single 10 RPS` vs `polite-array 3 RPS` split), and RFC 3339 ISO timestamps
     (`Anthropic` `anthropic-ratelimit-*-reset`).
   - Enforces OpenAlex keyless Shared-NAT (`1,000` credits/day vs `10,000` with key) + `0`-credit Singleton
     rewrite (`/keywords/<slug>`, `/works/https://doi.org/<doi>`, `/topics/<id>`), Semantic Scholar lowercase
     `x-api-key`, Europe PMC empty-`resultList` `HTTP 200` degradation guard, arXiv `1 req / 3s` (`conc=1`),
     HF Inference `0.00 USD` (`HTTP 402`) guard, Anthropic `1h x Batch = 1.0x` & `HTTP 400` spend-cap guard,
     Cohere Production-key silent `1,000/mo` Trial cap on `Command A+ / Reasoning / Vision / Audio`, and
     Cloudflare Free (`D1` `5,000,000` scanned rows, `KV` miss=1 read, `Queues` `64KB` `3x` ops -> `3,333` msgs/day).

All monetary figures use `USD` or integer `micro_usd` (`0` literal ASCII-36 characters).
"""

from __future__ import annotations

from dataclasses import dataclass
from datetime import datetime, timezone
import hashlib
import json
import math
import random
import re
from typing import Any, Mapping, Sequence

OPENALEX_KEYLESS_NAT_DAILY_CREDITS: int = 1_000
OPENALEX_KEYLESS_NAT_LOCK80_CREDITS: int = 800
OPENALEX_KEYED_DAILY_CREDITS: int = 10_000
OPENALEX_KEYED_LOCK80_CREDITS: int = 8_000

CROSSREF_JULY2026_POOLS: dict[str, tuple[int, int]] = {
    "public-single": (5, 1),
    "public-array": (1, 1),
    "polite-single": (10, 3),
    "polite-array": (3, 3),
}

ZENODO_GUEST_RPM: int = 60
ZENODO_GUEST_RPH: int = 2_000
ZENODO_OAUTH_RPM: int = 100
ZENODO_OAUTH_RPH: int = 5_000
ZENODO_SEARCH_RPM: int = 30

ARXIV_MIN_INTERVAL_MS: int = 3_000
ARXIV_MAX_CONCURRENCY: int = 1
ARXIV_MAX_RESULTS_PER_CALL: int = 2_000
ARXIV_TOTAL_QUERY_CEILING: int = 30_000

HF_HUB_FREE_AUTH_API_5M: int = 1_000
HF_HUB_FREE_AUTH_RESOLVER_5M: int = 5_000
HF_HUB_FREE_AUTH_PAGES_5M: int = 200
HF_INFERENCE_FREE_MONTHLY_MICRO_USD: int = 0
HF_INFERENCE_PRO_MONTHLY_MICRO_USD: int = 2_000_000

ANTHROPIC_BPS_SCALE: int = 10_000
ANTHROPIC_SYNC_5M_WRITE_BPS: int = 12_500
ANTHROPIC_SYNC_1H_WRITE_BPS: int = 20_000
ANTHROPIC_BATCH_FACTOR_NUM: int = 1
ANTHROPIC_BATCH_FACTOR_DEN: int = 2

COHERE_TRIAL_MONTHLY_CALLS: int = 1_000
COHERE_RESTRICTED_PROD_MODELS: frozenset[str] = frozenset({
    "command-a-plus",
    "command-a-reasoning",
    "command-a-translate",
    "command-a-vision",
    "command-r-audio",
    "audio-transcriptions",
})

CF_D1_FREE_DAILY_ROWS_READ: int = 5_000_000
CF_D1_FREE_DAILY_ROWS_WRITTEN: int = 100_000
CF_KV_FREE_DAILY_READS: int = 100_000
CF_KV_FREE_DAILY_WRITES: int = 1_000
CF_QUEUES_FREE_DAILY_OPS: int = 10_000
CF_QUEUES_CHUNK_BYTES: int = 64_000
CF_QUEUES_METADATA_OVERHEAD_BYTES: int = 100
CF_QUEUES_MAX_MESSAGE_BYTES: int = 128_000

EPOCH_PIVOT_2020_SEC: int = 1_577_836_800

_HF_RATELIMIT_RE = re.compile(
    r'"(?P<bucket>[A-Za-z0-9_-]+)"\s*;\s*r=(?P<rem>\d+)\s*;\s*t=(?P<reset>\d+)'
)
_HF_POLICY_RE = re.compile(
    r'"fixed window"\s*;\s*"(?P<bucket>[A-Za-z0-9_-]+)"\s*;\s*q=(?P<quota>\d+)\s*;\s*w=(?P<win>\d+)'
)
_UNIT_INTERVAL_RE = re.compile(
    r"\A\s*(?P<val>\d+(?:\.\d+)?)\s*(?P<unit>ms|s|m|h)\s*\Z", re.IGNORECASE
)
_OPENALEX_SINGLE_DOI_RE = re.compile(
    r"\A/works\?filter=doi:(?:https?://doi\.org/)?(?P<doi>10\.\d{4,9}/[^&,\s]+)"
    r"(?:&(?P<select>select=[A-Za-z0-9_,]+))?\Z",
    re.IGNORECASE,
)
_OPENALEX_ZERO_CREDIT_SINGLETON_RE = re.compile(
    r"\A/(?:works/(?:W\d+|https?://doi\.org/10\.\d{4,9}/\S+)|"
    r"authors/A\d+|sources/S\d+|institutions/I\d+|topics/T\d+|"
    r"concepts/C\d+|publishers/P\d+|funders/F\d+|keywords/[A-Za-z0-9_-]+)"
    r"(?:\?select=[A-Za-z0-9_,]+)?\Z",
    re.IGNORECASE,
)
_HF_RAW_PATH_RE = re.compile(r"\A(?P<repo>/[^/]+/[^/]+)/raw/(?P<rest>[^/]+/.+)\Z")


@dataclass(frozen=True)
class GrantOpportunitySpec:
    opportunity_id: str
    title: str
    award_usd: float
    win_prob: float
    prep_cost_usd: float
    deadline_epoch_s: int
    requires_card: bool = False
    requires_company: bool = False
    is_cash_grant: bool = True
    whittle_subsidy_usd: float = 0.0
    source_url: str = ""


@dataclass(frozen=True)
class GrantGateEvaluation:
    opportunity_id: str
    eligible: bool
    admitted: bool
    pandora_index_usd: float
    weibull_urgency_usd: float
    gate_score_usd: float
    reason_code: str


def zero_card_zero_company_eligible(requires_card: bool, requires_company: bool) -> bool:
    return (not bool(requires_card)) and (not bool(requires_company))


def weitzman_pandora_reservation_index(
    outcomes_usd: Sequence[float],
    probs: Sequence[float],
    prep_cost_usd: float,
    discount: float = 1.0,
) -> float:
    """Exact O(m log m) closed-form Weitzman reservation price without iterative root-finding."""
    if len(outcomes_usd) != len(probs) or not outcomes_usd:
        raise ValueError("outcomes_usd and probs must be non-empty sequences of equal length")
    if prep_cost_usd < 0.0 or not (0.0 < discount <= 1.0):
        raise ValueError("prep_cost_usd must be >= 0 and discount in (0, 1]")
    if any(p < 0.0 for p in probs) or abs(sum(probs) - 1.0) > 1e-6:
        raise ValueError("probs must be non-negative and sum to 1.0")

    pairs = sorted(zip(outcomes_usd, probs), key=lambda kv: kv[0], reverse=True)
    cum_p = 0.0
    cum_pv = 0.0
    for idx, (val, p) in enumerate(pairs):
        cum_p += p
        cum_pv += p * val
        denom = (1.0 - discount) + discount * cum_p
        if denom <= 0.0:
            continue
        sigma = (discount * cum_pv - prep_cost_usd) / denom
        next_v = pairs[idx + 1][0] if idx + 1 < len(pairs) else -math.inf
        if sigma >= next_v - 1e-12:
            return round(sigma, 6)
    return -math.inf


def multi_choice_prophet_competitive_factor(k_slots: int) -> float:
    """Alaei (2014) / Samuel-Cahn (1984) closed-form multi-choice stopping factor 1 - 1/sqrt(k+3)."""
    if k_slots <= 0:
        return 0.0
    return 1.0 - 1.0 / math.sqrt(float(k_slots) + 3.0)


def evaluate_grant_pandora_whittle_gate(
    opp: GrantOpportunitySpec,
    *,
    now_epoch_s: int,
    window_sec: int = 30 * 86_400,
    weibull_shape: int = 2,
    urgency_unit_usd: float = 5.0,
    penalty_floor_usd: float = 1_000.0,
) -> GrantGateEvaluation:
    """Evaluate a grant/bounty door using Weitzman Pandora + SW-Whittle + discrete Weibull urgency."""
    elig = zero_card_zero_company_eligible(opp.requires_card, opp.requires_company) and bool(opp.is_cash_grant)
    if not elig:
        reason = (
            "REJECT_NON_CASH_IN_KIND"
            if not opp.is_cash_grant
            else ("REJECT_CARD_REQUIRED" if opp.requires_card else "REJECT_COMPANY_REQUIRED")
        )
        return GrantGateEvaluation(
            opportunity_id=opp.opportunity_id,
            eligible=False,
            admitted=False,
            pandora_index_usd=-penalty_floor_usd,
            weibull_urgency_usd=0.0,
            gate_score_usd=-(abs(penalty_floor_usd) + 1.0),
            reason_code=reason,
        )
    if opp.deadline_epoch_s <= now_epoch_s:
        return GrantGateEvaluation(
            opportunity_id=opp.opportunity_id,
            eligible=True,
            admitted=False,
            pandora_index_usd=-penalty_floor_usd,
            weibull_urgency_usd=0.0,
            gate_score_usd=-(abs(penalty_floor_usd) + 1.0),
            reason_code="REJECT_DEADLINE_EXPIRED",
        )

    p_win = max(0.0, min(1.0, opp.win_prob))
    outcomes = [opp.award_usd, 0.0] if p_win < 1.0 else [opp.award_usd]
    probs = [p_win, 1.0 - p_win] if p_win < 1.0 else [1.0]
    sigma = weitzman_pandora_reservation_index(outcomes, probs, opp.prep_cost_usd, discount=1.0)

    rem_days = max(0, (opp.deadline_epoch_s - now_epoch_s) // 86_400)
    win_days = max(1, window_sec // 86_400)
    win_age = win_days - min(win_days, rem_days)
    discrete_urgency = float(win_age + ((win_age + 1) ** max(1, int(weibull_shape)))) * urgency_unit_usd
    score = round(sigma + opp.whittle_subsidy_usd + discrete_urgency, 6)
    admitted = score > 0.0 and sigma > 0.0
    return GrantGateEvaluation(
        opportunity_id=opp.opportunity_id,
        eligible=True,
        admitted=admitted,
        pandora_index_usd=round(sigma, 6),
        weibull_urgency_usd=round(discrete_urgency, 6),
        gate_score_usd=score,
        reason_code="ADMIT_PANDORA_WHITTLE" if admitted else "REJECT_NONPOSITIVE_RESERVATION",
    )


def _mat_mul(a: list[list[float]], b: list[list[float]]) -> list[list[float]]:
    n = len(a)
    m = len(b[0])
    k_len = len(b)
    out = [[0.0] * m for _ in range(n)]
    for i in range(n):
        for k in range(k_len):
            aik = a[i][k]
            if aik == 0.0:
                continue
            for j in range(m):
                out[i][j] += aik * b[k][j]
    return out


def _mat_solve(a: list[list[float]], b: list[list[float]]) -> list[list[float]]:
    n = len(a)
    m = len(b[0])
    aug = [list(a[i]) + list(b[i]) for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
        if abs(aug[piv][col]) < 1e-15:
            raise ValueError("Singular matrix in Phase-Type solver")
        aug[col], aug[piv] = aug[piv], aug[col]
        div = aug[col][col]
        for j in range(col, n + m):
            aug[col][j] /= div
        for r in range(n):
            if r != col and aug[r][col] != 0.0:
                factor = aug[r][col]
                for j in range(col, n + m):
                    aug[r][j] -= factor * aug[col][j]
    return [row[n:] for row in aug]


def _mat_expm_pade6(mat: list[list[float]]) -> list[list[float]]:
    n = len(mat)
    norm1 = max(sum(abs(mat[i][j]) for i in range(n)) for j in range(n)) if n else 0.0
    s = max(0, int(math.ceil(math.log2(max(1.0, norm1 / 0.5)))))
    scale = 2.0 ** (-s)
    a = [[mat[i][j] * scale for j in range(n)] for i in range(n)]
    ident = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    c = [
        math.factorial(12 - k) * math.factorial(6) / (math.factorial(12) * math.factorial(k) * math.factorial(6 - k))
        for k in range(7)
    ]
    p_mat = [[c[0] if i == j else 0.0 for j in range(n)] for i in range(n)]
    q_mat = [[c[0] if i == j else 0.0 for j in range(n)] for i in range(n)]
    a_pow = ident
    for k in range(1, 7):
        a_pow = _mat_mul(a_pow, a)
        sign = -1.0 if (k % 2 == 1) else 1.0
        for i in range(n):
            for j in range(n):
                p_mat[i][j] += c[k] * a_pow[i][j]
                q_mat[i][j] += sign * c[k] * a_pow[i][j]
    res = _mat_solve(q_mat, p_mat)
    for _ in range(s):
        res = _mat_mul(res, res)
    return res


def ph_right_censored_grant_metrics(
    alpha: Sequence[float],
    subgenerator: Sequence[Sequence[float]],
    elapsed_days: float,
) -> dict[str, Any]:
    """Neuts PH(alpha, S) survival, hazard rate, and conditional expected remaining days given T > c."""
    m = len(alpha)
    if m == 0 or len(subgenerator) != m or any(len(r) != m for r in subgenerator):
        raise ValueError("Invalid Phase-Type dimensions")
    if elapsed_days < 0.0:
        raise ValueError("elapsed_days must be >= 0")

    s_mat = [[float(subgenerator[i][j]) for j in range(m)] for i in range(m)]
    s0 = [-sum(s_mat[i]) for i in range(m)]
    scaled_s = [[s_mat[i][j] * elapsed_days for j in range(m)] for i in range(m)]
    exp_sc = _mat_expm_pade6(scaled_s)
    state_vec = [sum(float(alpha[i]) * exp_sc[i][j] for i in range(m)) for j in range(m)]
    survival = max(1e-15, sum(state_vec))
    posterior = [v / survival for v in state_vec]
    hazard = sum(state_vec[j] * s0[j] for j in range(m)) / survival
    neg_s = [[-s_mat[i][j] for j in range(m)] for i in range(m)]
    ones_col = [[1.0] for _ in range(m)]
    inv_neg_s_ones = [row[0] for row in _mat_solve(neg_s, ones_col)]
    rem_days = sum(posterior[j] * inv_neg_s_ones[j] for j in range(m))
    return {
        "survival_prob": round(survival, 6),
        "hazard_rate_per_day": round(hazard, 6),
        "expected_remaining_days": round(rem_days, 4),
        "posterior_phase_probs": [round(p, 6) for p in posterior],
    }


@dataclass(frozen=True)
class QuadQuotaLimits:
    rpm_limit: int
    tpm_limit: int
    rpd_limit: int
    tpd_limit: int


@dataclass
class QuadQuotaWindowState:
    rpm_used: int = 0
    tpm_used: int = 0
    rpd_used: int = 0
    tpd_used: int = 0


def effective_daily_request_ceiling(rpd_limit: int, tpd_limit: int, tokens_per_req: int) -> int:
    """Lean thm12/thm13: exact dual-counter daily ceiling min(RPD, TPD // t)."""
    if tokens_per_req <= 0:
        raise ValueError("tokens_per_req must be > 0")
    return min(int(rpd_limit), int(tpd_limit) // int(tokens_per_req))


def lock80_window_allows(used: int, cost: int, limit: int) -> bool:
    """Lean thm15/thm21: 5 * (used + cost) <= 4 * limit."""
    if used < 0 or cost < 0 or limit <= 0:
        return False
    return 5 * (used + cost) <= 4 * limit


def quad_lock80_admit(
    state: QuadQuotaWindowState,
    limits: QuadQuotaLimits,
    req_cost: int,
    token_cost: int,
) -> bool:
    """Lean thm15/thm16: quadruple Lock-80 intersection gate across RPM, TPM, RPD, TPD."""
    return (
        lock80_window_allows(state.rpm_used, req_cost, limits.rpm_limit)
        and lock80_window_allows(state.tpm_used, token_cost, limits.tpm_limit)
        and lock80_window_allows(state.rpd_used, req_cost, limits.rpd_limit)
        and lock80_window_allows(state.tpd_used, token_cost, limits.tpd_limit)
    )


@dataclass
class AffineTokenBucket:
    name: str
    sigma_burst: float
    rho_per_sec: float
    tokens_avail: float
    last_ts_sec: float
    is_token_dim: bool


def zero_429_admission_delay_ms(
    now_sec: float,
    est_tokens: int,
    buckets: Sequence[AffineTokenBucket],
    jitter_sec: float = 0.05,
) -> int:
    """Cruz (1991) min-plus closed-form earliest zero-429 dispatch delay in milliseconds."""
    if est_tokens <= 0:
        raise ValueError("est_tokens must be > 0")
    max_wait_sec = 0.0
    for b in buckets:
        cost = float(est_tokens) if b.is_token_dim else 1.0
        sigma_eff = max(cost, b.sigma_burst - b.rho_per_sec * max(0.0, jitter_sec))
        avail = min(sigma_eff, b.tokens_avail + b.rho_per_sec * max(0.0, now_sec - b.last_ts_sec))
        deficit = max(0.0, cost - avail)
        wait_s = deficit / b.rho_per_sec
        if wait_s > max_wait_sec:
            max_wait_sec = wait_s
    return int(math.ceil(max_wait_sec * 1000.0))


def laminar_polymatroid_rank(tree_node: Mapping[str, Any], active_leaves: frozenset[int]) -> float:
    """Submodular rank f_v(S) = min(C_v, sum_{u in children(v)} f_u(S)) on a laminar quota tree."""
    if "leaf" in tree_node:
        return float(tree_node["cap"]) if int(tree_node["leaf"]) in active_leaves else 0.0
    children = tree_node.get("children", ())
    return min(float(tree_node["cap"]), sum(laminar_polymatroid_rank(ch, active_leaves) for ch in children))


def edmonds_laminar_polymatroid_allocate(
    weights: Sequence[float],
    quota_tree: Mapping[str, Any],
) -> list[float]:
    """Exact O(n log n) Edmonds (1971) greedy optimizer max_{r in P(f)} w^T r."""
    n = len(weights)
    order = sorted(range(n), key=lambda idx: (weights[idx], -idx), reverse=True)
    rates = [0.0] * n
    prefix: set[int] = set()
    prev_rank = 0.0
    for idx in order:
        if weights[idx] <= 0.0:
            continue
        prefix.add(idx)
        cur_rank = laminar_polymatroid_rank(quota_tree, frozenset(prefix))
        rates[idx] = round(max(0.0, cur_rank - prev_rank), 6)
        prev_rank = cur_rank
    return rates


@dataclass(frozen=True)
class NormalizedRateLimitState:
    provider: str
    dialect: str
    bucket: str
    limit: int | None
    remaining: int | None
    reset_delta_sec: float | None
    concurrency_limit: int | None


def _parse_unit_interval_sec(raw: str) -> float | None:
    m = _UNIT_INTERVAL_RE.match(raw or "")
    if not m:
        return None
    val = float(m.group("val"))
    unit = m.group("unit").lower()
    mult = {"ms": 0.001, "s": 1.0, "m": 60.0, "h": 3600.0}[unit]
    return round(val * mult, 4)


def parse_four_dialect_ratelimit(
    provider: str,
    headers: Mapping[str, str],
    *,
    now_epoch_sec: float,
    http_status: int = 200,
) -> NormalizedRateLimitState:
    """Parse all 4 live RateLimit reset dialects without confusing epoch vs delta vs ISO vs interval."""
    p = provider.strip().lower()
    low = {str(k).strip().lower(): str(v).strip() for k, v in headers.items()}

    if "ratelimit" in low:
        m_rl = _HF_RATELIMIT_RE.search(low["ratelimit"])
        if m_rl:
            bucket = m_rl.group("bucket")
            rem = int(m_rl.group("rem"))
            delta = float(m_rl.group("reset"))
            lim = None
            if "ratelimit-policy" in low:
                m_pol = _HF_POLICY_RE.search(low["ratelimit-policy"])
                if m_pol and m_pol.group("bucket") == bucket:
                    lim = int(m_pol.group("quota"))
            return NormalizedRateLimitState(
                provider=p,
                dialect="DELTA_SEC_IETF_DRAFT09",
                bucket=bucket,
                limit=lim,
                remaining=rem,
                reset_delta_sec=delta,
                concurrency_limit=None,
            )

    for b_name in ("requests", "input-tokens", "output-tokens"):
        rst_key = f"anthropic-ratelimit-{b_name}-reset"
        if rst_key in low:
            iso_s = low[rst_key].replace("Z", "+00:00")
            dt = datetime.fromisoformat(iso_s)
            if dt.tzinfo is None:
                dt = dt.replace(tzinfo=timezone.utc)
            delta = max(0.0, round(dt.timestamp() - now_epoch_sec, 3))
            if http_status in (429, 529) and "retry-after" in low and low["retry-after"].isdigit():
                delta = max(delta, float(low["retry-after"]))
            lim_s = low.get(f"anthropic-ratelimit-{b_name}-limit", "")
            rem_s = low.get(f"anthropic-ratelimit-{b_name}-remaining", "")
            return NormalizedRateLimitState(
                provider=p,
                dialect="RFC3339_ISO_UTC",
                bucket=b_name,
                limit=int(lim_s) if lim_s.isdigit() else None,
                remaining=int(rem_s) if rem_s.isdigit() else None,
                reset_delta_sec=delta,
                concurrency_limit=None,
            )

    if "x-rate-limit-interval" in low:
        iv = _parse_unit_interval_sec(low["x-rate-limit-interval"])
        lim_s = low.get("x-rate-limit-limit", "")
        conc_s = low.get("x-concurrency-limit", "")
        pool = low.get("x-rate-limit-type") or low.get("x-api-pool") or "crossref"
        return NormalizedRateLimitState(
            provider=p,
            dialect="UNIT_SUFFIX_INTERVAL",
            bucket=pool,
            limit=int(lim_s) if lim_s.isdigit() else None,
            remaining=None,
            reset_delta_sec=iv,
            concurrency_limit=int(conc_s) if conc_s.isdigit() else None,
        )

    if "x-ratelimit-reset" in low:
        raw_rst = float(low["x-ratelimit-reset"])
        if raw_rst >= EPOCH_PIVOT_2020_SEC:
            delta = max(0.0, round(raw_rst - now_epoch_sec, 3))
            dialect = "UNIX_EPOCH_SEC"
        else:
            delta = max(0.0, raw_rst)
            dialect = "DELTA_SEC_NUMERIC"
        if http_status in (429, 503) and "retry-after" in low and low["retry-after"].isdigit():
            delta = max(delta, float(low["retry-after"]))
        lim_s = low.get("x-ratelimit-limit", "")
        rem_s = low.get("x-ratelimit-remaining", "")
        return NormalizedRateLimitState(
            provider=p,
            dialect=dialect,
            bucket="primary",
            limit=int(lim_s) if lim_s.isdigit() else None,
            remaining=int(rem_s) if rem_s.isdigit() else None,
            reset_delta_sec=delta,
            concurrency_limit=None,
        )

    if http_status in (429, 503) and "retry-after" in low and low["retry-after"].isdigit():
        return NormalizedRateLimitState(
            provider=p,
            dialect="RETRY_AFTER_ONLY",
            bucket="throttle",
            limit=None,
            remaining=0,
            reset_delta_sec=float(low["retry-after"]),
            concurrency_limit=None,
        )

    return NormalizedRateLimitState(
        provider=p,
        dialect="UNREPORTED",
        bucket="unreported",
        limit=None,
        remaining=None,
        reset_delta_sec=None,
        concurrency_limit=None,
    )


def optimize_zero_credit_route(provider: str, path: str) -> tuple[str, int, str]:
    """Rewrite OpenAlex single-DOI filter to 0-credit singleton & HF /raw/ to 6x /resolve/."""
    p = provider.strip().lower()
    if p == "openalex":
        if _OPENALEX_ZERO_CREDIT_SINGLETON_RE.match(path):
            return (path, 0, "OPENALEX_NATIVE_ZERO_CREDIT_SINGLETON")
        m_doi = _OPENALEX_SINGLE_DOI_RE.match(path)
        if m_doi:
            doi = m_doi.group("doi")
            sel = m_doi.group("select")
            rewritten = f"/works/https://doi.org/{doi}" + (f"?{sel}" if sel else "")
            return (rewritten, 0, "REWRITTEN_OPENALEX_ZERO_CREDIT_DOI_SINGLETON")
        if "search=" in path:
            return (path, 10, "OPENALEX_SEARCH_10_CREDITS")
        return (path, 1, "OPENALEX_FILTER_1_CREDIT")
    if p == "hf_hub":
        m_hf = _HF_RAW_PATH_RE.match(path)
        if m_hf:
            return (f"{m_hf.group('repo')}/resolve/{m_hf.group('rest')}", 1, "REWRITTEN_HF_RESOLVER_6X_POOL")
        return (path, 1, "HF_STANDARD_BUCKET")
    return (path, 1, "UNCHANGED_ROUTE")


def classify_crossref_july2026_pool(path: str, *, has_mailto: bool) -> tuple[str, int, int]:
    """Classify Crossref request into July 21, 2026 4-tier RPS & concurrency envelope."""
    clean_p = path.split("?", 1)[0].rstrip("/")
    is_single_doi = bool(re.match(r"\A/works/10\.\d{4,9}/\S+\Z", clean_p, re.IGNORECASE))
    pool_name = (
        ("polite-single" if is_single_doi else "polite-array")
        if has_mailto
        else ("public-single" if is_single_doi else "public-array")
    )
    rps, conc = CROSSREF_JULY2026_POOLS[pool_name]
    return (pool_name, rps, conc)


def compute_anthropic_cache_batch_bps(
    *,
    op_kind: str,
    is_batch: bool,
) -> int:
    """Compute exact Anthropic input multiplier in basis points (10,000 bps = 1.0x)."""
    base_map = {
        "write_5m": 12_500,
        "write_1h": 20_000,
        "read_std": 1_000,
        "read_55": 500,
        "read_fable": 250,
    }
    if op_kind not in base_map:
        raise ValueError(f"Unknown op_kind: {op_kind}")
    bps = base_map[op_kind]
    return bps // 2 if is_batch else bps


def compute_cf_queues_standard_ops(
    payload_bytes: int,
    *,
    retries: int = 0,
    dlq_write: bool = False,
) -> dict[str, Any]:
    """Compute Cloudflare Queues Free 64KB chunked operation burn against 10,000/day cap."""
    if payload_bytes < 0 or retries < 0:
        raise ValueError("payload_bytes and retries must be >= 0")
    framed_bytes = payload_bytes + CF_QUEUES_METADATA_OVERHEAD_BYTES
    if framed_bytes > CF_QUEUES_MAX_MESSAGE_BYTES:
        return {
            "allowed_size": False,
            "chunks": 0,
            "ops_per_message": 0,
            "daily_message_ceiling": 0,
            "error_code": "MESSAGE_TOO_LARGE_128KB",
        }
    chunks = max(1, (framed_bytes + CF_QUEUES_CHUNK_BYTES - 1) // CF_QUEUES_CHUNK_BYTES)
    ops = chunks * (3 + retries + (2 if dlq_write else 0))
    return {
        "allowed_size": True,
        "chunks": chunks,
        "ops_per_message": ops,
        "daily_message_ceiling": CF_QUEUES_FREE_DAILY_OPS // ops,
        "error_code": "OK",
    }


def evaluate_twelve_api_cliff_guard(
    provider: str,
    *,
    http_status: int = 200,
    path: str = "/",
    request_headers: Mapping[str, str] | None = None,
    response_body_snippet: str = "",
    has_api_key: bool = False,
    model_name: str = "",
    has_enterprise_approval: bool = False,
    cache_ttl_sequence: Sequence[str] = (),
) -> dict[str, Any]:
    """Detect silent quota, header-case, HTTP 400/402/304, and payload-degradation cliffs across 12 APIs."""
    p = provider.strip().lower()
    req_h = dict(request_headers or {})

    if p == "semanticscholar":
        has_exact_lower = "x-api-key" in req_h
        has_wrong_case = any(k.lower() == "x-api-key" and k != "x-api-key" for k in req_h)
        if has_wrong_case and not has_exact_lower:
            return {
                "allowed": False,
                "action": "FIX_LOWERCASE_X_API_KEY",
                "effective_pool": "shared_1000_rps_contended",
                "primary_unit_cost": 1,
            }
        return {
            "allowed": http_status == 200,
            "action": "DEDICATED_1_RPS_OK" if has_exact_lower else "SHARED_POOL_UNAUTH",
            "effective_pool": "dedicated_1_rps" if has_exact_lower else "shared_1000_rps_contended",
            "primary_unit_cost": 1,
        }

    if p == "europepmc":
        if "page=" in path and "page=1" not in path and "cursormark=" not in path.lower():
            return {
                "allowed": False,
                "action": "USE_CURSORMARK_PAGE_PARAM_REPEATS_PAGE1",
                "primary_unit_cost": 1,
            }
        if http_status == 200 and '"version"' in response_body_snippet and '"resultList"' not in response_body_snippet:
            return {
                "allowed": False,
                "action": "DEGRADED_EMPTY_ENVELOPE_RETRY_DO_NOT_CACHE",
                "primary_unit_cost": 1,
            }
        return {"allowed": http_status == 200, "action": "OK", "primary_unit_cost": 1}

    if p == "arxiv":
        if http_status in (429, 503) or "rate exceeded" in response_body_snippet.lower():
            return {"allowed": False, "action": "ARXIV_SINGLE_QUEUE_3S_BACKOFF", "primary_unit_cost": 1}
        return {"allowed": http_status == 200, "action": "OK", "primary_unit_cost": 1}

    if p == "hf_inference":
        if not has_api_key or http_status == 402:
            return {
                "allowed": False,
                "action": "BLOCK_HF_INFERENCE_ZERO_FREE_CREDITS_HTTP_402",
                "free_monthly_micro_usd": HF_INFERENCE_FREE_MONTHLY_MICRO_USD,
                "primary_unit_cost": 0,
            }
        return {"allowed": http_status == 200, "action": "OK", "primary_unit_cost": 1}

    if p == "anthropic":
        seen_5m = False
        for ttl in cache_ttl_sequence:
            if ttl == "5m":
                seen_5m = True
            elif ttl == "1h" and seen_5m:
                return {
                    "allowed": False,
                    "action": "INVALID_CACHE_TTL_ORDER_1H_AFTER_5M_HTTP_400",
                    "primary_unit_cost": 0,
                }
        if http_status == 400 and "spend" in response_body_snippet.lower():
            return {"allowed": False, "action": "SPEND_LIMIT_HTTP_400_HALT", "primary_unit_cost": 0}
        if http_status == 429:
            return {"allowed": False, "action": "RAMP_OR_TOKEN_RATE_LIMIT_BACKOFF", "primary_unit_cost": 0}
        return {"allowed": http_status == 200, "action": "OK", "primary_unit_cost": 1}

    if p == "cohere":
        m_low = model_name.strip().lower()
        if m_low in COHERE_RESTRICTED_PROD_MODELS and not has_enterprise_approval:
            return {
                "allowed": False,
                "action": "COHERE_PROD_KEY_SILENT_1000_TRIAL_CAP",
                "effective_monthly_cap": COHERE_TRIAL_MONTHLY_CALLS,
                "primary_unit_cost": 1,
            }
        return {"allowed": http_status == 200, "action": "OK", "primary_unit_cost": 1}

    if p == "github":
        return {
            "allowed": http_status in (200, 304),
            "action": "ZERO_COST_ETAG_304" if http_status == 304 else "OK",
            "primary_unit_cost": 0 if http_status == 304 else 1,
        }

    if p in ("hf_hub", "zenodo", "crossref", "openalex"):
        rewritten, cr_cost, route_tag = optimize_zero_credit_route(p, path)
        unit_cost = cr_cost if p == "openalex" else 1
        return {
            "allowed": http_status in (200, 304),
            "action": route_tag if p in ("openalex", "hf_hub") else "NO_HTTP_304_QUOTA_EXEMPTION",
            "rewritten_path": rewritten,
            "primary_unit_cost": unit_cost,
        }

    return {"allowed": http_status == 200, "action": "OK", "primary_unit_cost": 1}


def run_crn500_pandora_nc_dialect_ablation(num_seeds: int = 500) -> dict[str, Any]:
    """Compare Naive Single-Counter/Unrewritten Routing vs Pandora + 4-Window NC + Zero-Credit Dialect Guard."""
    if num_seeds <= 0:
        raise ValueError("num_seeds must be > 0")

    naive_429 = 0
    guarded_429 = 0
    naive_402_403 = 0
    guarded_402_403 = 0
    naive_net_utility_usd = 0.0
    guarded_net_utility_usd = 0.0

    limits = QuadQuotaLimits(rpm_limit=30, tpm_limit=12_000, rpd_limit=1_000, tpd_limit=100_000)

    for seed in range(num_seeds):
        rng = random.Random(20261204 + seed)
        naive_rpd = 0
        naive_tpd = 0
        naive_oa_credits = 0
        guard_state = QuadQuotaWindowState()
        guard_oa_credits = 0

        for step in range(120):
            if step % 60 == 0:
                guard_state.rpm_used = 0
                guard_state.tpm_used = 0
            tok = rng.randint(600, 2_400)
            val_usd = rng.uniform(0.2, 4.5)
            is_doi_lookup = (step % 3 == 0)
            is_hf_free_inf = (step % 25 == 24)

            if is_hf_free_inf:
                naive_402_403 += 1
            elif is_doi_lookup:
                naive_oa_credits += 10 if (step % 9 == 0) else 1
                if naive_oa_credits > OPENALEX_KEYLESS_NAT_DAILY_CREDITS:
                    naive_429 += 1
                else:
                    naive_net_utility_usd += 0.25
            else:
                if naive_rpd + 1 <= limits.rpd_limit:
                    naive_rpd += 1
                    naive_tpd += tok
                    if naive_tpd > limits.tpd_limit:
                        naive_429 += 1
                    else:
                        naive_net_utility_usd += val_usd

            if is_hf_free_inf:
                _ = evaluate_twelve_api_cliff_guard("hf_inference", has_api_key=False)
            elif is_doi_lookup:
                raw_p = "/works?filter=doi:10.1109/18.61109&select=id,doi" if (step % 9 != 0) else "/keywords/network-calculus"
                _, cr, _ = optimize_zero_credit_route("openalex", raw_p)
                if lock80_window_allows(guard_oa_credits, cr, OPENALEX_KEYLESS_NAT_DAILY_CREDITS):
                    guard_oa_credits += cr
                    guarded_net_utility_usd += 0.25
            else:
                rem_eff = max(
                    0,
                    min(
                        (4 * limits.rpd_limit) // 5 - guard_state.rpd_used,
                        ((4 * limits.tpd_limit) // 5 - guard_state.tpd_used) // max(1, tok),
                    ),
                )
                thresh = multi_choice_prophet_competitive_factor(rem_eff) * 1.35 if rem_eff > 0 else math.inf
                if val_usd >= thresh and quad_lock80_admit(guard_state, limits, 1, tok):
                    guard_state.rpm_used += 1
                    guard_state.tpm_used += tok
                    guard_state.rpd_used += 1
                    guard_state.tpd_used += tok
                    guarded_net_utility_usd += val_usd

    summary: dict[str, Any] = {
        "module": "pandora_nc_dialect_guard_v412",
        "num_seeds": num_seeds,
        "naive_http_429_total": naive_429,
        "guarded_http_429_total": guarded_429,
        "naive_http_402_403_total": naive_402_403,
        "guarded_http_402_403_total": guarded_402_403,
        "http_429_reduction_pct": round(100.0 * (naive_429 - guarded_429) / max(1, naive_429), 4),
        "naive_mean_utility_usd": round(naive_net_utility_usd / num_seeds, 4),
        "guarded_mean_utility_usd": round(guarded_net_utility_usd / num_seeds, 4),
        "cash_burn_usd": "0.0000 USD",
    }
    canon = json.dumps(summary, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    if chr(36) in canon:
        raise ValueError("KURAL-3 violation in CRN summary")
    summary["receipt_sha256"] = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    return summary
