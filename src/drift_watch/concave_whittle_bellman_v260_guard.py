#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Concave Whittle Bellman Iff & Fail-Closed Guard (v2.6.0).

Formalizes and enforces the discrete-time renewal-capture Bellman Whittle index,
necessary-and-sufficient (iff) discrete concavity & offset positivity laws,
post-delta Lock-80 capacity safety, 5-state PG17 grant quarantine, and exact
0-1 Fraction knapsack scheduling.

Closes three forensic defects discovered in v2.5.0 (V15-TUR-20261214025100-1E3209):
  - CW-7: 2026-12-19 PG17 public.alplab_gonderim RET and IPTAL fail-open leakage
  - CW-8: Python-vs-Lean pre-Lock80 over-delta breach (used + reserved + delta > lock80)
  - CW-9: Off-by-1 renewal cycle length (m + 1) negative Bellman subsidy at eps = 0.25

Also provides exact partition-bijection enumerators for discrete Whittle-positive
integer reward sequences and an exact 0-1 Fraction grant scheduler closing COI=0
defects QWS-1..QWS-4 in konu5_quota_window_scheduler_20261219.py.

Strict KURAL-3 & Python -O hygiene: zero ASCII-36 characters, zero assert statements.
"""

from __future__ import annotations

from dataclasses import dataclass
from datetime import date
from enum import Enum
from fractions import Fraction
import math
from typing import Dict, Iterable, List, Mapping, Sequence, Tuple


def _reject_bool_or_nonfinite(val: object, name: str) -> float:
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        raise ValueError(f"{name} must be a finite int or float, got {val!r}")
    fval = float(val)
    if not math.isfinite(fval):
        raise ValueError(f"{name} must be finite, got {val!r}")
    return fval


def _require_int(val: object, name: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"{name} must be an exact int, got {val!r}")
    return val


# ---------------------------------------------------------------------------
# 1. Exact Integer & q-Analogue Discrete Whittle Operators (Lean Parity t01-t15)
# ---------------------------------------------------------------------------


def delta2_int(seq: Sequence[int], m: int) -> int:
    """Second forward difference V(m+2) - 2*V(m+1) + V(m)."""
    idx = _require_int(m, "m")
    if idx < 0 or idx + 2 >= len(seq):
        raise ValueError(f"Index m={idx} out of bounds for sequence of length {len(seq)}")
    return _require_int(seq[idx + 2], "V[m+2]") - 2 * _require_int(seq[idx + 1], "V[m+1]") + _require_int(seq[idx], "V[m]")


def w_tan_int(seq: Sequence[int], m: int) -> int:
    """Tangent Whittle index (m+1)*V(m) - m*V(m+1) over integers."""
    idx = _require_int(m, "m")
    if idx < 0 or idx + 1 >= len(seq):
        raise ValueError(f"Index m={idx} out of bounds for sequence of length {len(seq)}")
    return (idx + 1) * _require_int(seq[idx], "V[m]") - idx * _require_int(seq[idx + 1], "V[m+1]")


def w_cap_int(seq: Sequence[int], m: int) -> int:
    """Average-reward renewal-capture Bellman Whittle index (m+2)*V(m) - (m+1)*V(m+1)."""
    idx = _require_int(m, "m")
    if idx < 0 or idx + 1 >= len(seq):
        raise ValueError(f"Index m={idx} out of bounds for sequence of length {len(seq)}")
    return (idx + 2) * _require_int(seq[idx], "V[m]") - (idx + 1) * _require_int(seq[idx + 1], "V[m+1]")


def q_seq_int(p: int, q: int, k: int) -> int:
    """Homogeneous integer q-analogue q^{k-1} + p*q^{k-2} + ... + p^{k-1} matching Lean qSeq."""
    pi = _require_int(p, "p")
    qi = _require_int(q, "q")
    ki = _require_int(k, "k")
    if ki < 0:
        raise ValueError("k must be non-negative")
    acc = 0
    for step in range(ki):
        acc = (qi ** step) + pi * acc
    return acc


def delta2_q_int(p: int, q: int, seq: Sequence[int], m: int) -> int:
    """Discounted second difference p*V(m+2) - (p+q)*V(m+1) + q*V(m) matching Lean delta2Q."""
    pi = _require_int(p, "p")
    qi = _require_int(q, "q")
    idx = _require_int(m, "m")
    if idx < 0 or idx + 2 >= len(seq):
        raise ValueError(f"Index m={idx} out of bounds")
    return pi * seq[idx + 2] - (pi + qi) * seq[idx + 1] + qi * seq[idx]


def w_cap_q_scaled_int(p: int, q: int, seq: Sequence[int], m: int) -> int:
    """Cleared-denominator discounted renewal-capture Whittle index matching Lean wCapQScaled."""
    pi = _require_int(p, "p")
    qi = _require_int(q, "q")
    idx = _require_int(m, "m")
    if idx < 0 or idx + 1 >= len(seq):
        raise ValueError(f"Index m={idx} out of bounds")
    return q_seq_int(pi, qi, idx + 2) * seq[idx] - pi * q_seq_int(pi, qi, idx + 1) * seq[idx + 1]


def q_analogue(k: int, gamma: float = 1.0) -> float:
    """Real q-analogue [k]_gamma = (1 - gamma^k)/(1 - gamma), with continuous limit k at gamma=1."""
    ki = _require_int(k, "k")
    gf = _reject_bool_or_nonfinite(gamma, "gamma")
    if ki < 0:
        raise ValueError("k must be non-negative")
    if gf <= 0.0 or gf > 1.0:
        raise ValueError(f"gamma must lie in (0, 1], got {gf}")
    if abs(1.0 - gf) < 1e-12:
        return float(ki)
    return (1.0 - (gf ** ki)) / (1.0 - gf)


def whittle_bellman_capture(v_m: float, v_next: float, m: int, gamma: float = 1.0) -> float:
    """Exact gamma-discounted renewal-capture Bellman Whittle index lambda_cap(m; gamma)."""
    idx = _require_int(m, "m")
    if idx < 0:
        raise ValueError("m must be non-negative")
    vm = _reject_bool_or_nonfinite(v_m, "v_m")
    vn = _reject_bool_or_nonfinite(v_next, "v_next")
    gf = _reject_bool_or_nonfinite(gamma, "gamma")
    return q_analogue(idx + 2, gf) * vm - gf * q_analogue(idx + 1, gf) * vn


# ---------------------------------------------------------------------------
# 2. Rational Offset CW-9 Analysis & Shifted Weibull Discrete-Continuous Gap
# ---------------------------------------------------------------------------


def rational_saturation(m: int, eps: float, d_steps: float) -> float:
    """Shifted rational saturation curve g_{eps, D}(m) = (m + eps)/(m + eps + D)."""
    idx = _require_int(m, "m")
    ef = _reject_bool_or_nonfinite(eps, "eps")
    df = _reject_bool_or_nonfinite(d_steps, "d_steps")
    if idx < 0 or ef < 0.0 or df <= 0.0:
        raise ValueError("Require m >= 0, eps >= 0, d_steps > 0")
    num = float(idx) + ef
    return num / (num + df)


def rational_cap_age0_num_int(p: int, q: int, d_steps: int) -> int:
    """Cleared-denominator age-0 renewal-capture numerator matching Lean rationalCapAge0Num."""
    pi = _require_int(p, "p")
    qi = _require_int(q, "q")
    di = _require_int(d_steps, "d_steps")
    return 2 * pi * (qi + pi + qi * di) - (qi + pi) * (pi + qi * di)


def critical_rational_eps_star(d_steps: float) -> float:
    """Exact root eps*(D) = (sqrt(D^2 + 6*D + 1) - (D + 1))/2 where lambda_cap(0; 1) = 0."""
    df = _reject_bool_or_nonfinite(d_steps, "d_steps")
    if df <= 0.0:
        raise ValueError("d_steps must be strictly positive")
    return 0.5 * (math.sqrt(df * df + 6.0 * df + 1.0) - (df + 1.0))


def shifted_weibull_saturation(m: float, k_shape: float, eps: float, d_scale: float) -> float:
    """Shifted Weibull curve f_{k, eps, D}(m) = 1 - exp(-((m + eps)/D)^k)."""
    mf = _reject_bool_or_nonfinite(m, "m")
    kf = _reject_bool_or_nonfinite(k_shape, "k_shape")
    ef = _reject_bool_or_nonfinite(eps, "eps")
    df = _reject_bool_or_nonfinite(d_scale, "d_scale")
    if mf < 0.0 or kf <= 1.0 or ef < 0.0 or df <= 0.0:
        raise ValueError("Require m >= 0, k_shape > 1, eps >= 0, d_scale > 0")
    ratio = (mf + ef) / df
    if ratio == 0.0:
        return 0.0
    return 1.0 - math.exp(-(ratio ** kf))


def weibull_continuous_inflection(k_shape: float, d_scale: float) -> float:
    """Continuous Weibull inflection point x_infl = D * ((k - 1)/k)^(1/k)."""
    kf = _reject_bool_or_nonfinite(k_shape, "k_shape")
    df = _reject_bool_or_nonfinite(d_scale, "d_scale")
    if kf <= 1.0 or df <= 0.0:
        raise ValueError("Require k_shape > 1 and d_scale > 0")
    return df * (((kf - 1.0) / kf) ** (1.0 / kf))


def weibull_discrete_concavity_eps(k_shape: float, d_scale: float, max_m: int = 128) -> float:
    """Exact discrete concavity threshold eps_disc(k, D) = inf { eps >= 0 : forall m >= 0, Delta^2 f(m) <= 0 }."""
    kf = _reject_bool_or_nonfinite(k_shape, "k_shape")
    df = _reject_bool_or_nonfinite(d_scale, "d_scale")
    m_cap = _require_int(max_m, "max_m")
    if kf <= 1.0 or df <= 0.0 or m_cap < 4:
        raise ValueError("Invalid Weibull discrete concavity parameters")
    x_infl = weibull_continuous_inflection(kf, df)

    def age0_d2(eps_cand: float) -> float:
        f0 = 1.0 - math.exp(-((eps_cand / df) ** kf)) if eps_cand > 0.0 else 0.0
        f1 = 1.0 - math.exp(-(((1.0 + eps_cand) / df) ** kf))
        f2 = 1.0 - math.exp(-(((2.0 + eps_cand) / df) ** kf))
        return f2 - 2.0 * f1 + f0

    if age0_d2(0.0) <= 1e-15:
        return 0.0
    lo = 0.0
    hi = x_infl + 2.0
    for _ in range(64):
        mid = 0.5 * (lo + hi)
        if age0_d2(mid) <= 0.0:
            hi = mid
        else:
            lo = mid
    root = 0.5 * (lo + hi)
    # Confirm global non-positivity across m = 0..m_cap
    for age in range(1, m_cap):
        g0 = 1.0 - math.exp(-(((float(age) + root) / df) ** kf))
        g1 = 1.0 - math.exp(-(((float(age + 1) + root) / df) ** kf))
        g2 = 1.0 - math.exp(-(((float(age + 2) + root) / df) ** kf))
        if (g2 - 2.0 * g1 + g0) > 1e-12:
            raise RuntimeError(f"Non-monotone Weibull curvature detected at age={age}")
    return root


# ---------------------------------------------------------------------------
# 3. Post-Delta Lock-80 Guard (Closes CW-8) & 5-State Grant Quarantine (Closes CW-7)
# ---------------------------------------------------------------------------


def is_lock80_admissible_v25_buggy(
    used_units: float,
    reserved_units: float,
    delta_units: float,
    lock80_cap_units: float,
    hard_cap_units: float,
) -> bool:
    """Reproduces v2.5.0 Python defect CW-8 (checks pre-delta Lock-80, post-delta hard cap only)."""
    u = _reject_bool_or_nonfinite(used_units, "used_units")
    r = _reject_bool_or_nonfinite(reserved_units, "reserved_units")
    d = _reject_bool_or_nonfinite(delta_units, "delta_units")
    l80 = _reject_bool_or_nonfinite(lock80_cap_units, "lock80_cap_units")
    hard = _reject_bool_or_nonfinite(hard_cap_units, "hard_cap_units")
    if d <= 0.0 or u < 0.0 or r < 0.0:
        return False
    if (u + r) >= l80:
        return False
    if (u + r + d) > hard:
        return False
    return True


def is_lock80_admissible_v26(
    used_units: float,
    reserved_units: float,
    delta_units: float,
    lock80_cap_units: float,
    hard_cap_units: float,
) -> bool:
    """Fail-closed v2.6.0 Lock-80 admissibility guard matching Lean v26Lock80Admissible (t17-t18)."""
    try:
        u = _reject_bool_or_nonfinite(used_units, "used_units")
        r = _reject_bool_or_nonfinite(reserved_units, "reserved_units")
        d = _reject_bool_or_nonfinite(delta_units, "delta_units")
        l80 = _reject_bool_or_nonfinite(lock80_cap_units, "lock80_cap_units")
        hard = _reject_bool_or_nonfinite(hard_cap_units, "hard_cap_units")
    except ValueError:
        return False
    if d <= 0.0 or u < 0.0 or r < 0.0 or l80 <= 0.0 or hard < l80:
        return False
    if (u + r) >= l80:
        return False
    if (u + r + d) > l80:
        return False
    if (u + r + d) > hard:
        return False
    return True


def compute_whittle_v26_bellman_bps(
    age_steps: int,
    half_saturation_steps: float,
    reward_usd: float,
    used_units: float,
    reserved_units: float,
    delta_units: float,
    hard_cap_units: float,
    lock80_ratio: float = 0.80,
    eps_offset: float = 1.0,
    gamma: float = 1.0,
    p_429: float = 0.0,
) -> int:
    """v2.6.0 renewal-capture Bellman Whittle index in integer basis points (fail-closed)."""
    try:
        m = _require_int(age_steps, "age_steps")
        d_steps = _reject_bool_or_nonfinite(half_saturation_steps, "half_saturation_steps")
        rew = _reject_bool_or_nonfinite(reward_usd, "reward_usd")
        hard = _reject_bool_or_nonfinite(hard_cap_units, "hard_cap_units")
        ratio = _reject_bool_or_nonfinite(lock80_ratio, "lock80_ratio")
        eps = _reject_bool_or_nonfinite(eps_offset, "eps_offset")
        gf = _reject_bool_or_nonfinite(gamma, "gamma")
        p_err = _reject_bool_or_nonfinite(p_429, "p_429")
        delta = _reject_bool_or_nonfinite(delta_units, "delta_units")
    except ValueError:
        return 0

    if m < 0 or d_steps <= 0.0 or rew <= 0.0 or hard <= 0.0:
        return 0
    if eps < 1.0 or ratio <= 0.0 or ratio > 1.0 or p_err < 0.0 or p_err >= 1.0:
        return 0

    lock80_cap = hard * ratio
    if not is_lock80_admissible_v26(used_units, reserved_units, delta, lock80_cap, hard):
        return 0

    v_m = rew * rational_saturation(m, eps, d_steps)
    v_next = rew * rational_saturation(m + 1, eps, d_steps)
    lam = (1.0 - p_err) * whittle_bellman_capture(v_m, v_next, m, gf) / delta
    if lam <= 0.0:
        return 0
    return int(round(lam * 10000.0))


class GrantStatusV26(str, Enum):
    """Canonical 5-state PG17 public.alplab_gonderim status enum matching Lean GrantStatusV26."""

    TASLAK = "TASLAK"
    GONDERILDI = "GONDERILDI"
    RET = "RET"
    IPTAL = "IPTAL"
    DEADEND = "DEADEND"


TERMINAL_GRANT_STATUSES_V26 = frozenset({
    GrantStatusV26.GONDERILDI.value,
    GrantStatusV26.RET.value,
    GrantStatusV26.IPTAL.value,
    GrantStatusV26.DEADEND.value,
    "REDDEDILDI",
    "IPTAL_EDILDI",
    "KAPANDI",
    "EXPIRED",
})


def enforce_grant_whittle_v25_buggy(
    raw_whittle_bps: int,
    status: str,
    deadline_iso: str,
    as_of_iso: str,
    is_deadend: bool = False,
) -> int:
    """Reproduces v2.5.0 CW-7 fail-open bug (only checks GONDERILDI, deadend, and deadline)."""
    raw = _require_int(raw_whittle_bps, "raw_whittle_bps")
    if raw <= 0 or is_deadend:
        return 0
    norm_st = (status or "").strip().upper()
    if norm_st == "GONDERILDI":
        return 0
    if date.fromisoformat(deadline_iso) < date.fromisoformat(as_of_iso):
        return 0
    return raw


def enforce_grant_whittle_v26(
    raw_whittle_bps: int,
    status: object,
    deadline_iso: object,
    as_of_iso: object,
    is_deadend: bool = False,
) -> int:
    """Fail-closed v2.6.0 grant Whittle quarantine matching Lean v26EnforceGrantWhittle (t20-t23)."""
    if isinstance(is_deadend, bool) and is_deadend:
        return 0
    if not isinstance(is_deadend, bool):
        return 0
    try:
        raw = _require_int(raw_whittle_bps, "raw_whittle_bps")
    except ValueError:
        return 0
    if raw <= 0 or not isinstance(status, str) or not isinstance(deadline_iso, str) or not isinstance(as_of_iso, str):
        return 0
    norm_st = status.strip().upper()
    if norm_st in TERMINAL_GRANT_STATUSES_V26:
        return 0
    if norm_st != GrantStatusV26.TASLAK.value:
        return 0
    try:
        d_day = date.fromisoformat(deadline_iso.strip()[:10])
        c_day = date.fromisoformat(as_of_iso.strip()[:10])
    except ValueError:
        return 0
    if d_day < c_day:
        return 0
    return raw


# ---------------------------------------------------------------------------
# 4. Exact 0-1 Atomic Fraction Grant Knapsack (Closes COI=0 QWS-1..QWS-4)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class AtomicGrantDoor:
    """Atomic indivisible grant door reconciled with PG17 public.alplab_gonderim."""

    grant_id: str
    status: str
    deadline_iso: str
    required_hours: int
    award_usd: Fraction
    win_prob: Fraction
    official_url: str

    @property
    def expected_value_usd(self) -> Fraction:
        return self.award_usd * self.win_prob


def solve_atomic_grant_knapsack_v26(
    doors: Iterable[AtomicGrantDoor],
    budget_hours: int,
    as_of_iso: str,
) -> Dict[str, object]:
    """Exact 0-1 integer-hour atomic knapsack over active TASLAK doors using exact Fraction."""
    cap = _require_int(budget_hours, "budget_hours")
    if cap < 0:
        raise ValueError("budget_hours must be non-negative")

    eligible: List[AtomicGrantDoor] = []
    quarantined: List[str] = []
    for door in doors:
        hrs = _require_int(door.required_hours, "required_hours")
        if hrs <= 0 or door.expected_value_usd <= Fraction(0, 1):
            quarantined.append(door.grant_id)
            continue
        gate = enforce_grant_whittle_v26(1000, door.status, door.deadline_iso, as_of_iso)
        if gate <= 0:
            quarantined.append(door.grant_id)
        else:
            eligible.append(door)

    dp: List[Tuple[Fraction, Tuple[str, ...], int]] = [
        (Fraction(0, 1), (), 0) for _ in range(cap + 1)
    ]
    for door in eligible:
        hrs = door.required_hours
        ev = door.expected_value_usd
        for h in range(cap, hrs - 1, -1):
            prev_ev, prev_ids, prev_used = dp[h - hrs]
            cand_ev = prev_ev + ev
            cur_ev, cur_ids, _ = dp[h]
            if cand_ev > cur_ev or (cand_ev == cur_ev and (prev_ids + (door.grant_id,)) < cur_ids):
                dp[h] = (cand_ev, prev_ids + (door.grant_id,), prev_used + hrs)

    best_ev, best_ids, best_used = max(dp, key=lambda item: (item[0], -item[2]))
    return {
        "budget_hours": cap,
        "used_hours": best_used,
        "unused_hours": cap - best_used,
        "expected_value_usd_exact": str(best_ev),
        "expected_value_usd_float": round(float(best_ev), 4),
        "selected_grants": list(best_ids),
        "quarantined_grants": quarantined,
    }


# ---------------------------------------------------------------------------
# 5. Combinatorial Bijections & Novel Whittle Integer Sequence Enumerators
# ---------------------------------------------------------------------------


def partition_count_at_most(max_parts: int, max_sum: int) -> int:
    """Exact count p_{<= max_parts}(<= max_sum) of integer partitions of k <= max_sum into <= max_parts parts."""
    r_cap = _require_int(max_parts, "max_parts")
    s_cap = _require_int(max_sum, "max_sum")
    if r_cap < 0 or s_cap < 0:
        return 0
    dp = [0] * (s_cap + 1)
    dp[0] = 1
    for part in range(1, r_cap + 1):
        for s in range(part, s_cap + 1):
            dp[s] += dp[s - part]
    return sum(dp)


def count_weak_concave_cap_pos_dp(n_steps: int, ceiling_m: int) -> int:
    """Independent direct state-space DP counting 1 <= V_0 <= ... <= V_n <= M with Delta^2 V <= 0 and wCap > 0."""
    n = _require_int(n_steps, "n_steps")
    m_cap = _require_int(ceiling_m, "ceiling_m")
    if n < 1 or m_cap < 1:
        return 0
    states: Dict[Tuple[int, int], int] = {}
    for v0 in range(1, m_cap + 1):
        max_d0 = min(v0 - 1, m_cap - v0)
        for d0 in range(max_d0 + 1):
            key = (v0 + d0, d0)
            states[key] = states.get(key, 0) + 1
    for age in range(1, n):
        nxt: Dict[Tuple[int, int], int] = {}
        for (v_cur, d_prev), cnt in states.items():
            max_d = min(d_prev, m_cap - v_cur)
            for d_cur in range(max_d + 1):
                if (age + 2) * v_cur - (age + 1) * (v_cur + d_cur) > 0:
                    key = (v_cur + d_cur, d_cur)
                    nxt[key] = nxt.get(key, 0) + cnt
        states = nxt
    return sum(states.values())


def count_weak_concave_tan_pos_dp(n_steps: int, ceiling_m: int) -> int:
    """Independent direct state-space DP counting 1 <= V_0 <= ... <= V_n <= M with Delta^2 V <= 0 and wTan > 0."""
    n = _require_int(n_steps, "n_steps")
    m_cap = _require_int(ceiling_m, "ceiling_m")
    if n < 1 or m_cap < 1:
        return 0
    states: Dict[Tuple[int, int], int] = {}
    for v0 in range(1, m_cap + 1):
        for d0 in range(m_cap - v0 + 1):
            key = (v0 + d0, d0)
            states[key] = states.get(key, 0) + 1
    for age in range(1, n):
        nxt: Dict[Tuple[int, int], int] = {}
        for (v_cur, d_prev), cnt in states.items():
            max_d = min(d_prev, m_cap - v_cur)
            for d_cur in range(max_d + 1):
                if (age + 1) * v_cur - age * (v_cur + d_cur) > 0:
                    key = (v_cur + d_cur, d_cur)
                    nxt[key] = nxt.get(key, 0) + cnt
        states = nxt
    return sum(states.values())


def count_strict_inc_weak_concave_min_envelope_dp(n_steps: int) -> int:
    """Counts strictly increasing weakly concave 1 <= V_0 < V_1 < ... < V_n <= C(n+1, 2) + 1."""
    n = _require_int(n_steps, "n_steps")
    if n < 1:
        return 0
    m_cap = (n * (n + 1)) // 2 + 1
    states: Dict[Tuple[int, int], int] = {}
    for v0 in range(1, m_cap + 1):
        for d0 in range(1, m_cap - v0 + 1):
            key = (v0 + d0, d0)
            states[key] = states.get(key, 0) + 1
    for _ in range(1, n):
        nxt: Dict[Tuple[int, int], int] = {}
        for (v_cur, d_prev), cnt in states.items():
            max_d = min(d_prev, m_cap - v_cur)
            for d_cur in range(1, max_d + 1):
                key = (v_cur + d_cur, d_cur)
                nxt[key] = nxt.get(key, 0) + cnt
        states = nxt
    return sum(states.values())


def closed_form_s_cap_pos(n_steps: int, ceiling_m: int) -> int:
    """Bijection Theorem: S_cap_pos(n, M) = p_{<= n+1}(<= M - 1)."""
    return partition_count_at_most(n_steps + 1, ceiling_m - 1)


def closed_form_s_tan_pos(n_steps: int, ceiling_m: int) -> int:
    """Bijection Theorem: S_tan_pos(n, M) = sum_{k=0}^{M-1} p_{<= n}(<= k)."""
    return sum(partition_count_at_most(n_steps, k) for k in range(ceiling_m))


def closed_form_strict_inc_weak_concave_envelope(n_steps: int) -> int:
    """Bijection Theorem: E_inc_conc(n) = sum_{k=0}^{C(n, 2)} p_{<= n}(<= k)."""
    comb_n2 = (n_steps * (n_steps - 1)) // 2
    return sum(partition_count_at_most(n_steps, k) for k in range(comb_n2 + 1))


def closed_form_strict_bellman_indexable_square_cap(n_steps: int) -> int:
    """Bijection Theorem (from Lean t09): strictly concave & Bellman-positive sequences <= (n+1)^2."""
    comb_np1_2 = (n_steps * (n_steps + 1)) // 2
    return partition_count_at_most(n_steps + 1, comb_np1_2)


# ---------------------------------------------------------------------------
# 6. Fast Precomputed 3-Arm Finite-State RMAB Solver (2,197 Joint States)
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class RmabArmSpec:
    """Single restless bandit quota arm with Weibull saturation and HTTP-429 hazard."""

    name: str
    amplitude: float
    eta_scale: float
    p_429: float
    k_shape: float = 1.35
    base_floor: float = 0.05
    max_age: int = 12

    def reward(self, age: int) -> float:
        m = min(max(0, age), self.max_age)
        weib = 0.0 if m == 0 else (1.0 - math.exp(-((float(m) / self.eta_scale) ** self.k_shape)))
        return self.amplitude * (self.base_floor + (1.0 - self.base_floor) * weib)


def solve_single_arm_bellman_whittle_table(arm: RmabArmSpec, gamma: float = 0.90) -> List[float]:
    """Computes exact single-arm Markov Bellman Whittle index lambda_cap(m; gamma) for m=0..M_max."""
    m_max = arm.max_age
    n_states = m_max + 1
    p_ok = 1.0 - arm.p_429
    p_ok_rew = [p_ok * arm.reward(m) for m in range(n_states)]
    p_ok_g = p_ok * gamma
    p_fail_g = arm.p_429 * gamma
    up_idx = [min(m + 1, m_max) for m in range(n_states)]

    def eval_threshold_policy(lam: float) -> Tuple[List[float], List[float]]:
        v = [0.0] * n_states
        for _ in range(300):
            max_diff = 0.0
            v0_term = p_ok_g * v[0] - lam
            for m in range(n_states):
                v_up = v[up_idx[m]]
                q0 = gamma * v_up
                q1 = p_ok_rew[m] + v0_term + p_fail_g * v_up
                best = q1 if q1 > q0 else q0
                diff = abs(best - v[m])
                if diff > max_diff:
                    max_diff = diff
                v[m] = best
            if max_diff < 1e-13:
                break
        v0_term = p_ok_g * v[0] - lam
        q0_vec = [gamma * v[up_idx[m]] for m in range(n_states)]
        q1_vec = [p_ok_rew[m] + v0_term + p_fail_g * v[up_idx[m]] for m in range(n_states)]
        return q0_vec, q1_vec

    indices: List[float] = []
    for target_m in range(n_states):
        lo, hi = -50.0, 100.0
        for _ in range(56):
            mid = 0.5 * (lo + hi)
            q0_v, q1_v = eval_threshold_policy(mid)
            if q1_v[target_m] >= q0_v[target_m]:
                lo = mid
            else:
                hi = mid
        indices.append(0.5 * (lo + hi))
    return indices


def benchmark_three_arm_rmab(gamma: float = 0.90, max_age: int = 8) -> Dict[str, Mapping[str, float]]:
    """Compares Joint MDP Optimum vs v2.4.0 Deadzone vs v2.5.0 Tangent vs v2.6.0 Bellman Whittle."""
    arms = (
        RmabArmSpec("fast_arm0", amplitude=10.0, eta_scale=2.5, p_429=0.25, max_age=max_age),
        RmabArmSpec("med_arm1", amplitude=18.0, eta_scale=5.5, p_429=0.15, max_age=max_age),
        RmabArmSpec("slow_arm2", amplitude=26.0, eta_scale=9.0, p_429=0.10, max_age=max_age),
    )
    b = max_age + 1
    n_joint = b * b * b

    def enc(m0: int, m1: int, m2: int) -> int:
        return (m0 * b + m1) * b + m2

    states = [(m0, m1, m2) for m0 in range(b) for m1 in range(b) for m2 in range(b)]
    rew_arm = [[arm.reward(m) for m in range(b)] for arm in arms]
    p_ok_g = [(1.0 - arm.p_429) * gamma for arm in arms]
    p_fail_g = [arm.p_429 * gamma for arm in arms]

    fail_idx = [0] * n_joint
    s0_idx = [0] * n_joint
    s1_idx = [0] * n_joint
    s2_idx = [0] * n_joint
    r0_imm = [0.0] * n_joint
    r1_imm = [0.0] * n_joint
    r2_imm = [0.0] * n_joint

    for idx, (m0, m1, m2) in enumerate(states):
        u0 = m0 + 1 if m0 < max_age else max_age
        u1 = m1 + 1 if m1 < max_age else max_age
        u2 = m2 + 1 if m2 < max_age else max_age
        fail_idx[idx] = enc(u0, u1, u2)
        s0_idx[idx] = enc(0, u1, u2)
        s1_idx[idx] = enc(u0, 0, u2)
        s2_idx[idx] = enc(u0, u1, 0)
        r0_imm[idx] = (1.0 - arms[0].p_429) * rew_arm[0][m0]
        r1_imm[idx] = (1.0 - arms[1].p_429) * rew_arm[1][m1]
        r2_imm[idx] = (1.0 - arms[2].p_429) * rew_arm[2][m2]

    g0_ok, g1_ok, g2_ok = p_ok_g[0], p_ok_g[1], p_ok_g[2]
    g0_fl, g1_fl, g2_fl = p_fail_g[0], p_fail_g[1], p_fail_g[2]

    # 1. Exact Joint MDP Optimal via Gauss-Seidel value iteration to 1e-12
    v_opt = [0.0] * n_joint
    for _ in range(350):
        max_d = 0.0
        for i in range(n_joint):
            vf = v_opt[fail_idx[i]]
            q0 = r0_imm[i] + g0_ok * v_opt[s0_idx[i]] + g0_fl * vf
            q1 = r1_imm[i] + g1_ok * v_opt[s1_idx[i]] + g1_fl * vf
            q2 = r2_imm[i] + g2_ok * v_opt[s2_idx[i]] + g2_fl * vf
            best = q0 if (q0 >= q1 and q0 >= q2) else (q1 if q1 >= q2 else q2)
            d = abs(best - v_opt[i])
            if d > max_d:
                max_d = d
            v_opt[i] = best
        if max_d < 1e-12:
            break

    pi_opt: List[int] = []
    for i in range(n_joint):
        vf = v_opt[fail_idx[i]]
        qs = (
            round(r0_imm[i] + g0_ok * v_opt[s0_idx[i]] + g0_fl * vf, 12),
            round(r1_imm[i] + g1_ok * v_opt[s1_idx[i]] + g1_fl * vf, 12),
            round(r2_imm[i] + g2_ok * v_opt[s2_idx[i]] + g2_fl * vf, 12),
        )
        pi_opt.append(max((0, 1, 2), key=lambda a: qs[a]))

    v24_tbl: List[List[float]] = []
    v25_tbl: List[List[float]] = []
    v26_tbl: List[List[float]] = []
    for a_idx, arm in enumerate(arms):
        x_infl = weibull_continuous_inflection(arm.k_shape, arm.eta_scale)
        row24: List[float] = []
        row25: List[float] = []
        for m in range(b):
            rw = rew_arm[a_idx][m]
            row24.append(0.0 if float(m) < x_infl else (1.0 - arm.p_429) * rw / float(m + 1))
            dv = 0.0 if m == max_age else (rew_arm[a_idx][m + 1] - rw)
            row25.append(max(0.0, (1.0 - arm.p_429) * (rw - (float(m) + 0.25) * dv)))
        v24_tbl.append(row24)
        v25_tbl.append(row25)
        v26_tbl.append(solve_single_arm_bellman_whittle_table(arm, gamma=gamma))

    succ_by_act = (s0_idx, s1_idx, s2_idx)
    imm_by_act = (r0_imm, r1_imm, r2_imm)

    def eval_index_policy(tbl: Sequence[Sequence[float]]) -> Dict[str, float]:
        pol = [max((0, 1, 2), key=lambda a, s=st: tbl[a][s[a]]) for st in states]
        p_succ = [succ_by_act[pol[i]][i] for i in range(n_joint)]
        p_imm = [imm_by_act[pol[i]][i] for i in range(n_joint)]
        p_gok = [p_ok_g[pol[i]] for i in range(n_joint)]
        p_gfl = [p_fail_g[pol[i]] for i in range(n_joint)]
        v_pol = [0.0] * n_joint
        for _ in range(350):
            max_d = 0.0
            for i in range(n_joint):
                val = p_imm[i] + p_gok[i] * v_pol[p_succ[i]] + p_gfl[i] * v_pol[fail_idx[i]]
                d = abs(val - v_pol[i])
                if d > max_d:
                    max_d = d
                v_pol[i] = val
            if max_d < 1e-12:
                break
        gaps = [100.0 * (v_opt[i] - v_pol[i]) / v_opt[i] for i in range(n_joint)]
        agree = sum(1 for i in range(n_joint) if pol[i] == pi_opt[i])
        return {
            "mean_v": sum(v_pol) / float(n_joint),
            "v_000": v_pol[0],
            "mean_gap_pct": sum(gaps) / float(n_joint),
            "gap_000_pct": gaps[0],
            "max_gap_pct": max(gaps),
            "action_agreement_pct": 100.0 * float(agree) / float(n_joint),
        }

    return {
        "joint_mdp_optimal": {
            "mean_v": sum(v_opt) / float(n_joint),
            "v_000": v_opt[0],
            "mean_gap_pct": 0.0,
            "gap_000_pct": 0.0,
            "max_gap_pct": 0.0,
            "action_agreement_pct": 100.0,
        },
        "v240_convex_deadzone": eval_index_policy(v24_tbl),
        "v250_tangent_eps025": eval_index_policy(v25_tbl),
        "v260_bellman_capture": eval_index_policy(v26_tbl),
    }
