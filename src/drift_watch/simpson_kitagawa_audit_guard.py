# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Symmetric Simpson-Kitagawa Audit & Partial-Stratification Fallacy Guard.

Zero-dependency exact rational (`fractions.Fraction` and cross-multiplied `int`)
statistical drift and compositional-shift verifier corresponding to the Pure-Init
Lean 4.36.0 formal proof `formal/DriftWatchSimpsonKitagawaSoundness.lean`.

Detects four high-frequency bibliometric and production-telemetry errors:
1. Asymmetric Partial-Stratification Fallacy (filtering a low-rate nuisance stratum
   on Group A while comparing against an unfiltered pooled total on Group B).
2. Null-Denominator & Non-Article Volume Crossover Illusion (stuffing unevaluated
   records such as unindexed dissertations with `null` metric percentiles into
   raw volume and rate denominators).
3. One-Level Blyth (1972) Simpson's Paradox and Two-Level Nested Yule-Simpson
   Cascades across hierarchical partitions (e.g., Language -> Consortium Size).
4. Pre-rounding & broken tied-rank distortion in Spearman rank correlation and
   Theil-Sen median slope estimation, plus exact K-stratum Kitagawa (1955)
   bilinear rate-vs-composition decomposition with zero rational residual.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
from typing import Sequence, Tuple


def _require_nonneg_int(value: int, name: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{name} must be a non-boolean int")
    if value < 0:
        raise ValueError(f"{name} must be >= 0, got {value}")
    return value


def _require_pos_int(value: int, name: str) -> int:
    v = _require_nonneg_int(value, name)
    if v == 0:
        raise ValueError(f"{name} must be > 0")
    return v


def _require_bool(value: bool, name: str) -> bool:
    if not isinstance(value, bool):
        raise TypeError(f"{name} must be bool")
    return value


@dataclass(frozen=True)
class StratumCell:
    """Exact count triple `(hits, evaluated_total, null_unindexed)` for one stratum."""

    hits: int
    evaluated_total: int
    null_unindexed: int = 0

    def __post_init__(self) -> None:
        h = _require_nonneg_int(self.hits, "hits")
        ev = _require_nonneg_int(self.evaluated_total, "evaluated_total")
        nu = _require_nonneg_int(self.null_unindexed, "null_unindexed")
        if h > ev:
            raise ValueError(f"hits ({h}) cannot exceed evaluated_total ({ev})")
        if ev + nu == 0:
            raise ValueError("raw_total (evaluated_total + null_unindexed) must be > 0")

    @property
    def raw_total(self) -> int:
        return self.evaluated_total + self.null_unindexed

    @property
    def raw_rate(self) -> Fraction:
        return Fraction(self.hits, self.raw_total)

    @property
    def evaluated_rate(self) -> Fraction:
        if self.evaluated_total == 0:
            raise ValueError("evaluated_total must be > 0 to compute evaluated_rate")
        return Fraction(self.hits, self.evaluated_total)

    @property
    def null_share_bps(self) -> int:
        return (self.null_unindexed * 10000) // self.raw_total


def lt_rate_cross(t1: int, n1: int, t2: int, n2: int) -> bool:
    """Exact integer cross-multiplied strict inequality `t1 / n1 < t2 / n2`."""
    _require_nonneg_int(t1, "t1")
    _require_pos_int(n1, "n1")
    _require_nonneg_int(t2, "t2")
    _require_pos_int(n2, "n2")
    return t1 * n2 < t2 * n1


def simpson_audit_gate_admissible(
    symmetric_strata: bool,
    evaluated_denominator_normalized: bool,
    n_a1: int,
    n_a2: int,
    n_b1: int,
    n_b2: int,
    null_skew_bps: int,
    max_null_skew_bps: int = 500,
) -> bool:
    """Exact Python mirror of Lean `simpsonAuditGateAdmissible`."""
    sym = _require_bool(symmetric_strata, "symmetric_strata")
    norm = _require_bool(evaluated_denominator_normalized, "evaluated_denominator_normalized")
    a1 = _require_nonneg_int(n_a1, "n_a1")
    a2 = _require_nonneg_int(n_a2, "n_a2")
    b1 = _require_nonneg_int(n_b1, "n_b1")
    b2 = _require_nonneg_int(n_b2, "n_b2")
    skew = _require_nonneg_int(null_skew_bps, "null_skew_bps")
    cap = _require_nonneg_int(max_null_skew_bps, "max_null_skew_bps")
    return (
        sym
        and (a1 > 0)
        and (a2 > 0)
        and (b1 > 0)
        and (b2 > 0)
        and (norm or (skew <= cap))
    )


def audit_two_stratum_comparison(
    a_stratum1: StratumCell,
    a_stratum2: StratumCell,
    b_stratum1: StratumCell,
    b_stratum2: StratumCell,
    use_evaluated_denominator: bool = False,
) -> dict[str, object]:
    """Audits a 2-stratum comparison `(Stratum 1, Stratum 2)` between Group A and Group B.

    Exposes Asymmetric Partial-Stratification false positives (`A_2 > B_pooled` while
    `A_2 < B_2`) and certifies genuine Blyth (1972) Simpson reversals.
    """
    _require_bool(use_evaluated_denominator, "use_evaluated_denominator")
    if use_evaluated_denominator:
        n_a1 = _require_pos_int(a_stratum1.evaluated_total, "a_stratum1.evaluated_total")
        n_a2 = _require_pos_int(a_stratum2.evaluated_total, "a_stratum2.evaluated_total")
        n_b1 = _require_pos_int(b_stratum1.evaluated_total, "b_stratum1.evaluated_total")
        n_b2 = _require_pos_int(b_stratum2.evaluated_total, "b_stratum2.evaluated_total")
    else:
        n_a1 = a_stratum1.raw_total
        n_a2 = a_stratum2.raw_total
        n_b1 = b_stratum1.raw_total
        n_b2 = b_stratum2.raw_total

    t_a1, t_a2 = a_stratum1.hits, a_stratum2.hits
    t_b1, t_b2 = b_stratum1.hits, b_stratum2.hits
    t_a_pool, n_a_pool = t_a1 + t_a2, n_a1 + n_a2
    t_b_pool, n_b_pool = t_b1 + t_b2, n_b1 + n_b2

    a1_gt_b1 = lt_rate_cross(t_b1, n_b1, t_a1, n_a1)
    a2_gt_b2 = lt_rate_cross(t_b2, n_b2, t_a2, n_a2)
    b2_gt_a2 = lt_rate_cross(t_a2, n_a2, t_b2, n_b2)
    a_pool_gt_b_pool = lt_rate_cross(t_b_pool, n_b_pool, t_a_pool, n_a_pool)
    b_pool_gt_a_pool = lt_rate_cross(t_a_pool, n_a_pool, t_b_pool, n_b_pool)
    asym_a2_gt_b_pool = lt_rate_cross(t_b_pool, n_b_pool, t_a2, n_a2)

    return {
        "a_stratum1_rate": Fraction(t_a1, n_a1),
        "a_stratum2_rate": Fraction(t_a2, n_a2),
        "b_stratum1_rate": Fraction(t_b1, n_b1),
        "b_stratum2_rate": Fraction(t_b2, n_b2),
        "a_pooled_rate": Fraction(t_a_pool, n_a_pool),
        "b_pooled_rate": Fraction(t_b_pool, n_b_pool),
        "symmetric_a1_gt_b1": a1_gt_b1,
        "symmetric_a2_gt_b2": a2_gt_b2,
        "pooled_a_gt_b": a_pool_gt_b_pool,
        "asymmetric_a2_gt_b_pooled": asym_a2_gt_b_pool,
        "asymmetric_false_positive": asym_a2_gt_b_pool and b2_gt_a2,
        "strict_blyth_simpson_a_over_b": a1_gt_b1 and a2_gt_b2 and b_pool_gt_a_pool,
        "strict_blyth_simpson_b_over_a": (
            lt_rate_cross(t_a1, n_a1, t_b1, n_b1)
            and b2_gt_a2
            and a_pool_gt_b_pool
        ),
        "weight_asymmetry_verified": (n_a1 * n_b2) != (n_b1 * n_a2),
    }


def audit_nested_two_level_simpson(
    a_local: Tuple[int, int],
    a_global_c1: Tuple[int, int],
    a_global_c_gt1: Tuple[int, int],
    b_local: Tuple[int, int],
    b_global_c1: Tuple[int, int],
    b_global_c_gt1: Tuple[int, int],
) -> dict[str, object]:
    """Certifies a 2-Level Nested Yule-Simpson Cascade:
    Level 2 (Atomic cells): A > B in `local`, `global_c1`, AND `global_c_gt1`.
    Level 1 (Pooled global): A_global < B_global (reversal #1 via consortium share).
    Level 0 (Pooled country): A_total < B_total (reversal #2 via language share).
    """
    ta_loc, na_loc = _require_nonneg_int(a_local[0], "ta_loc"), _require_pos_int(a_local[1], "na_loc")
    ta_c1, na_c1 = _require_nonneg_int(a_global_c1[0], "ta_c1"), _require_pos_int(a_global_c1[1], "na_c1")
    ta_cg, na_cg = _require_nonneg_int(a_global_c_gt1[0], "ta_cg"), _require_pos_int(a_global_c_gt1[1], "na_cg")
    tb_loc, nb_loc = _require_nonneg_int(b_local[0], "tb_loc"), _require_pos_int(b_local[1], "nb_loc")
    tb_c1, nb_c1 = _require_nonneg_int(b_global_c1[0], "tb_c1"), _require_pos_int(b_global_c1[1], "nb_c1")
    tb_cg, nb_cg = _require_nonneg_int(b_global_c_gt1[0], "tb_cg"), _require_pos_int(b_global_c_gt1[1], "nb_cg")

    if ta_loc > na_loc or ta_c1 > na_c1 or ta_cg > na_cg:
        raise ValueError("Group A hits exceed total in one or more atomic cells")
    if tb_loc > nb_loc or tb_c1 > nb_c1 or tb_cg > nb_cg:
        raise ValueError("Group B hits exceed total in one or more atomic cells")

    ta_glob, na_glob = ta_c1 + ta_cg, na_c1 + na_cg
    tb_glob, nb_glob = tb_c1 + tb_cg, nb_c1 + nb_cg
    ta_tot, na_tot = ta_loc + ta_glob, na_loc + na_glob
    tb_tot, nb_tot = tb_loc + tb_glob, nb_loc + nb_glob

    a_gt_b_loc = lt_rate_cross(tb_loc, nb_loc, ta_loc, na_loc)
    a_gt_b_c1 = lt_rate_cross(tb_c1, nb_c1, ta_c1, na_c1)
    a_gt_b_cg = lt_rate_cross(tb_cg, nb_cg, ta_cg, na_cg)
    a_lt_b_glob = lt_rate_cross(ta_glob, na_glob, tb_glob, nb_glob)
    a_lt_b_tot = lt_rate_cross(ta_tot, na_tot, tb_tot, nb_tot)

    return {
        "level2_a_beats_b_all_three_cells": a_gt_b_loc and a_gt_b_c1 and a_gt_b_cg,
        "level1_global_reversal_a_lt_b": a_lt_b_glob,
        "level0_total_reversal_a_lt_b": a_lt_b_tot,
        "strict_nested_2level_cascade": (
            a_gt_b_loc and a_gt_b_c1 and a_gt_b_cg and a_lt_b_glob and a_lt_b_tot
        ),
        "a_global_consortium_share": Fraction(na_cg, na_glob),
        "b_global_consortium_share": Fraction(nb_cg, nb_glob),
        "a_local_share": Fraction(na_loc, na_tot),
        "b_local_share": Fraction(nb_loc, nb_tot),
    }


def audit_null_denominator_and_volume_crossover(
    a_article_hits: int,
    a_articles: int,
    a_non_articles: int,
    a_raw_hits: int,
    b_article_hits: int,
    b_articles: int,
    b_non_articles: int,
    b_raw_hits: int,
) -> dict[str, object]:
    """Detects volume-crossover illusions and rate-ranking inversions caused by
    stuffing non-article/dissertation records into raw volume and rate denominators.
    """
    tah = _require_nonneg_int(a_article_hits, "a_article_hits")
    na = _require_pos_int(a_articles, "a_articles")
    nna = _require_nonneg_int(a_non_articles, "a_non_articles")
    trh_a = _require_nonneg_int(a_raw_hits, "a_raw_hits")
    tbh = _require_nonneg_int(b_article_hits, "b_article_hits")
    nb = _require_pos_int(b_articles, "b_articles")
    nnb = _require_nonneg_int(b_non_articles, "b_non_articles")
    trh_b = _require_nonneg_int(b_raw_hits, "b_raw_hits")

    if tah > na or tbh > nb:
        raise ValueError("article_hits cannot exceed articles")
    raw_a = na + nna
    raw_b = nb + nnb
    if trh_a > raw_a or trh_b > raw_b:
        raise ValueError("raw_hits cannot exceed raw_total")

    volume_crossover_illusion = (na < nb) and (raw_a > raw_b)
    a_beats_b_on_articles = lt_rate_cross(tbh, nb, tah, na)
    a_loses_to_b_on_raw = lt_rate_cross(trh_a, raw_a, trh_b, raw_b)

    return {
        "a_articles": na,
        "b_articles": nb,
        "a_raw_total": raw_a,
        "b_raw_total": raw_b,
        "volume_crossover_illusion": volume_crossover_illusion,
        "excess_non_articles_a_minus_b": nna - nnb,
        "a_article_rate": Fraction(tah, na),
        "b_article_rate": Fraction(tbh, nb),
        "a_raw_rate": Fraction(trh_a, raw_a),
        "b_raw_rate": Fraction(trh_b, raw_b),
        "rate_ranking_flip_due_to_non_articles": a_beats_b_on_articles and a_loses_to_b_on_raw,
    }


def exact_kitagawa_k_strata(
    strata_t0: Sequence[Tuple[int, int]],
    strata_t1: Sequence[Tuple[int, int]],
) -> dict[str, object]:
    """Exact arbitrary-precision `Fraction` K-stratum Kitagawa (1955) decomposition.

    Each element of `strata_t0` and `strata_t1` is `(hits_s, total_s)` with `total_s > 0`.
    Guarantees exact rational conservation: `rate_effect + mix_effect == total_delta`.
    """
    if len(strata_t0) == 0 or len(strata_t0) != len(strata_t1):
        raise ValueError("strata_t0 and strata_t1 must have equal non-zero length")

    n0_tot = 0
    t0_tot = 0
    n1_tot = 0
    t1_tot = 0
    clean0: list[Tuple[int, int]] = []
    clean1: list[Tuple[int, int]] = []
    for idx, ((h0, d0), (h1, d1)) in enumerate(zip(strata_t0, strata_t1)):
        ch0 = _require_nonneg_int(h0, f"strata_t0[{idx}].hits")
        cd0 = _require_pos_int(d0, f"strata_t0[{idx}].total")
        ch1 = _require_nonneg_int(h1, f"strata_t1[{idx}].hits")
        cd1 = _require_pos_int(d1, f"strata_t1[{idx}].total")
        if ch0 > cd0 or ch1 > cd1:
            raise ValueError(f"hits exceed total in stratum {idx}")
        clean0.append((ch0, cd0))
        clean1.append((ch1, cd1))
        t0_tot += ch0
        n0_tot += cd0
        t1_tot += ch1
        n1_tot += cd1

    p0 = Fraction(t0_tot, n0_tot)
    p1 = Fraction(t1_tot, n1_tot)
    delta = p1 - p0

    rate_eff = Fraction(0, 1)
    mix_eff = Fraction(0, 1)
    per_stratum: list[dict[str, Fraction]] = []
    half = Fraction(1, 2)
    for (h0, d0), (h1, d1) in zip(clean0, clean1):
        w0 = Fraction(d0, n0_tot)
        w1 = Fraction(d1, n1_tot)
        r0 = Fraction(h0, d0)
        r1 = Fraction(h1, d1)
        s_rate = half * (w0 + w1) * (r1 - r0)
        s_mix = half * (r0 + r1) * (w1 - w0)
        rate_eff += s_rate
        mix_eff += s_mix
        per_stratum.append(
            {"w0": w0, "w1": w1, "r0": r0, "r1": r1, "rate_effect": s_rate, "mix_effect": s_mix}
        )

    residual = (rate_eff + mix_eff) - delta
    if residual != Fraction(0, 1):
        raise AssertionError(f"Kitagawa exact rational conservation violated: {residual}")

    return {
        "p0": p0,
        "p1": p1,
        "delta": delta,
        "rate_effect": rate_eff,
        "mix_effect": mix_eff,
        "residual": residual,
        "delta_pp": round(100.0 * float(delta), 6),
        "rate_effect_pp": round(100.0 * float(rate_eff), 6),
        "mix_effect_pp": round(100.0 * float(mix_eff), 6),
        "per_stratum": per_stratum,
    }


def exact_theil_sen_slope(
    xs: Sequence[Fraction | int],
    ys: Sequence[Fraction | int],
) -> Fraction:
    """Exact unrounded `Fraction` Theil-Sen median pairwise slope."""
    if len(xs) != len(ys) or len(xs) < 2:
        raise ValueError("xs and ys must have equal length >= 2")
    fx = [x if isinstance(x, Fraction) else Fraction(_require_nonneg_int(x, "x") if x >= 0 else int(x), 1) for x in xs]
    fy = [y if isinstance(y, Fraction) else Fraction(_require_nonneg_int(y, "y") if y >= 0 else int(y), 1) for y in ys]
    slopes: list[Fraction] = []
    n = len(fx)
    for i in range(n):
        if isinstance(xs[i], bool) or isinstance(ys[i], bool):
            raise TypeError("boolean inputs are not valid coordinates")
        for j in range(i + 1, n):
            if fx[j] != fx[i]:
                slopes.append((fy[j] - fy[i]) / (fx[j] - fx[i]))
    if not slopes:
        raise ValueError("all x coordinates are identical")
    slopes.sort()
    m = len(slopes)
    if m % 2 == 1:
        return slopes[m // 2]
    return Fraction(1, 2) * (slopes[m // 2 - 1] + slopes[m // 2])


def fractional_midranks(values: Sequence[Fraction | int | float]) -> list[Fraction]:
    """Tie-aware average fractional midranks (`1`-indexed), invariant to input permutation."""
    n = len(values)
    if n == 0:
        raise ValueError("values must be non-empty")
    for v in values:
        if isinstance(v, bool):
            raise TypeError("boolean values cannot be ranked")
    indexed = sorted(enumerate(values), key=lambda pair: pair[1])
    ranks = [Fraction(0, 1)] * n
    pos = 0
    while pos < n:
        end = pos + 1
        while end < n and indexed[end][1] == indexed[pos][1]:
            end += 1
        # 1-indexed positions run from (pos + 1) through end inclusive
        avg_rank = Fraction((pos + 1) + end, 2)
        for k in range(pos, end):
            ranks[indexed[k][0]] = avg_rank
        pos = end
    return ranks


def tie_aware_spearman_rho(
    xs: Sequence[Fraction | int | float],
    ys: Sequence[Fraction | int | float],
) -> float:
    """Permutation-invariant Spearman rank correlation with exact `Fraction` midranks."""
    if len(xs) != len(ys) or len(xs) < 2:
        raise ValueError("xs and ys must have equal length >= 2")
    rx = fractional_midranks(xs)
    ry = fractional_midranks(ys)
    n = Fraction(len(rx), 1)
    mx = sum(rx, Fraction(0, 1)) / n
    my = sum(ry, Fraction(0, 1)) / n
    sxx = sum(((x - mx) * (x - mx) for x in rx), Fraction(0, 1))
    syy = sum(((y - my) * (y - my) for y in ry), Fraction(0, 1))
    if sxx == 0 or syy == 0:
        raise ValueError("zero rank variance in xs or ys")
    sxy = sum(((x - mx) * (y - my) for x, y in zip(rx, ry)), Fraction(0, 1))
    return float(sxy) / math.sqrt(float(sxx * syy))
