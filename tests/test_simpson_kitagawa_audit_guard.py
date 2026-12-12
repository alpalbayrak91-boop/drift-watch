# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit & regression tests for `drift_watch.simpson_kitagawa_audit_guard`.

Covers:
1. CE-1: Asymmetric Partial-Stratification False Positive on live 2025 OpenAlex TR vs KR.
2. CE-2: Non-article (dissertation) volume crossover illusion & null-denominator rate flip.
3. Strict 1-Level Blyth-Simpson (2025 TR vs PL) and 2-Level Nested Yule-Simpson Cascade
   (2024 TR vs PL and 2024 TR vs KR across `{local, en_c1, en_c_gt1}`).
4. Exact `Fraction` K-stratum Kitagawa (1955) decomposition (`K=2` and `K=4` domains)
   with exact `Fraction(0, 1)` conservation residual.
5. CE-3/CE-4: Permutation-invariant fractional-midrank Spearman rho vs tied inputs,
   exact unrounded Theil-Sen median slope, fail-closed validation, CI Lean wiring, and zero ASCII-36.
"""

from __future__ import annotations

from fractions import Fraction
import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from drift_watch.simpson_kitagawa_audit_guard import (  # noqa: E402
    StratumCell,
    audit_nested_two_level_simpson,
    audit_null_denominator_and_volume_crossover,
    audit_two_stratum_comparison,
    exact_kitagawa_k_strata,
    exact_theil_sen_slope,
    fractional_midranks,
    lt_rate_cross,
    simpson_audit_gate_admissible,
    tie_aware_spearman_rho,
)


class TestSimpsonKitagawaAuditGuard(unittest.TestCase):
    def test_01_ce1_asymmetric_stratification_false_positive_2025_tr_vs_kr(self) -> None:
        # 2025 live OpenAlex counts: TR (local=tr, nonlocal=!tr) vs KR (local=ko, nonlocal=!ko)
        tr_local = StratumCell(hits=1984, evaluated_total=34579, null_unindexed=18417)
        tr_nonlocal = StratumCell(hits=16775, evaluated_total=124059, null_unindexed=12148)
        kr_local = StratumCell(hits=24, evaluated_total=24852, null_unindexed=2501)
        kr_nonlocal = StratumCell(hits=20124, evaluated_total=145232, null_unindexed=16607)

        res = audit_two_stratum_comparison(tr_local, tr_nonlocal, kr_local, kr_nonlocal)
        # Asymmetric comparison (TR nonlocal 12.32% vs KR pooled 10.65%) claims TR > KR
        self.assertTrue(res["asymmetric_a2_gt_b_pooled"])
        # Symmetric comparison (TR nonlocal 12.32% vs KR nonlocal 12.43%) proves TR < KR!
        self.assertFalse(res["symmetric_a2_gt_b2"])
        self.assertTrue(res["asymmetric_false_positive"])
        self.assertFalse(res["strict_blyth_simpson_a_over_b"])

    def test_02_ce2_dissertation_volume_crossover_and_article_rate_flip_2025(self) -> None:
        # 2025 TR articles=140,149 (top10=16,705), non-articles=49,054 (21,542 dissertations)
        # 2025 KR articles=149,571 (top10=17,051), non-articles=39,621 (3,821 dissertations)
        res = audit_null_denominator_and_volume_crossover(
            a_article_hits=16705,
            a_articles=140149,
            a_non_articles=189203 - 140149,
            a_raw_hits=18759,
            b_article_hits=17051,
            b_articles=149571,
            b_non_articles=189192 - 149571,
            b_raw_hits=20148,
        )
        self.assertTrue(res["volume_crossover_illusion"])
        self.assertEqual(res["a_raw_total"] - res["b_raw_total"], 11)
        self.assertEqual(res["a_articles"] - res["b_articles"], -9422)
        # TR beats KR on peer-reviewed articles (11.92% > 11.40%) yet loses on raw works (9.91% < 10.65%)
        self.assertTrue(res["rate_ranking_flip_due_to_non_articles"])

    def test_03_strict_blyth_simpson_2025_tr_vs_pl_and_equal_weight_impossibility(self) -> None:
        # 2025 TR vs PL: TR wins in local (3.74% > 1.77%) and non-local (12.32% > 12.07%) yet loses overall (9.91% < 10.45%)
        tr_loc = StratumCell(hits=1984, evaluated_total=52996)
        tr_non = StratumCell(hits=16775, evaluated_total=136207)
        pl_loc = StratumCell(hits=280, evaluated_total=15777)
        pl_non = StratumCell(hits=10204, evaluated_total=84547)
        res = audit_two_stratum_comparison(tr_loc, tr_non, pl_loc, pl_non)
        self.assertTrue(res["strict_blyth_simpson_a_over_b"])
        self.assertFalse(res["asymmetric_false_positive"])
        self.assertTrue(res["weight_asymmetry_verified"])

        # Equal stratum proportions (30% / 70% in both A and B): Blyth-Simpson is impossible
        eq_res = audit_two_stratum_comparison(
            StratumCell(15, 300),
            StratumCell(140, 700),
            StratumCell(10, 300),
            StratumCell(120, 700),
        )
        self.assertTrue(eq_res["symmetric_a1_gt_b1"])
        self.assertTrue(eq_res["symmetric_a2_gt_b2"])
        self.assertTrue(eq_res["pooled_a_gt_b"])
        self.assertFalse(eq_res["strict_blyth_simpson_a_over_b"])
        self.assertFalse(eq_res["weight_asymmetry_verified"])

    def test_04_two_level_nested_yule_simpson_cascade_2024_tr_pl_and_tr_kr(self) -> None:
        # 2024 TR vs PL: TR beats PL in all 3 atomic cells, loses in pooled English, loses in pooled country total
        tr_pl_2024 = audit_nested_two_level_simpson(
            a_local=(2411, 54842),
            a_global_c1=(7806, 86344),
            a_global_c_gt1=(14301 - 7806, 114446 - 86344),
            b_local=(302, 13572),
            b_global_c1=(3636, 45396),
            b_global_c_gt1=(9714 - 3636, 75015 - 45396),
        )
        self.assertTrue(tr_pl_2024["strict_nested_2level_cascade"])
        self.assertLess(
            tr_pl_2024["a_global_consortium_share"],
            tr_pl_2024["b_global_consortium_share"],
        )

        # 2024 TR vs KR: TR also beats KR in all 3 atomic cells, loses in pooled English, loses in pooled country total
        tr_kr_2024 = audit_nested_two_level_simpson(
            a_local=(2411, 54842),
            a_global_c1=(7806, 86344),
            a_global_c_gt1=(14301 - 7806, 114446 - 86344),
            b_local=(31, 21198),
            b_global_c1=(8908, 104899),
            b_global_c_gt1=(18607 - 8908, 147526 - 104899),
        )
        self.assertTrue(tr_kr_2024["strict_nested_2level_cascade"])

    def test_05_exact_fraction_kitagawa_2strata_and_4domains_zero_residual(self) -> None:
        # K=2 longitudinal TR 2015 -> 2025
        k2 = exact_kitagawa_k_strata(
            strata_t0=[(1370, 17765), (8824 - 1370, 73900 - 17765)],
            strata_t1=[(1984, 52996), (18759 - 1984, 189203 - 52996)],
        )
        self.assertEqual(k2["residual"], Fraction(0, 1))
        self.assertEqual(k2["rate_effect"] + k2["mix_effect"], k2["delta"])
        self.assertAlmostEqual(k2["delta_pp"], -2.025712, places=6)
        self.assertAlmostEqual(k2["rate_effect_pp"], -1.74499, places=5)
        self.assertAlmostEqual(k2["mix_effect_pp"], -0.280723, places=6)

        # K=4 cross-country 4-Domain English decomposition: KR_en (t0) -> TR_en (t1)
        # Domains: [Life, Social, Physical, Health]
        k4 = exact_kitagawa_k_strata(
            strata_t0=[(19927, 176679), (30970, 264074), (82031, 650465), (42684, 344366)],
            strata_t1=[(10659, 111126), (40922, 205424), (39222, 321638), (26914, 315241)],
        )
        self.assertEqual(k4["residual"], Fraction(0, 1))
        self.assertEqual(k4["rate_effect"] + k4["mix_effect"], k4["delta"])

    def test_06_tie_aware_spearman_permutation_invariance_and_exact_theil_sen(self) -> None:
        xs = list(range(11))
        # Contains ties at 12.32 (indices 2 and 10) and 12.19 (indices 4 and 6)
        ys_tied = [13.28, 12.96, 12.32, 12.26, 12.19, 13.07, 12.19, 11.23, 11.41, 12.41, 12.32]
        rho_fwd = tie_aware_spearman_rho(xs, ys_tied)
        rho_rev_perm = tie_aware_spearman_rho(list(reversed(xs)), list(reversed(ys_tied)))
        self.assertAlmostEqual(rho_fwd, rho_rev_perm, places=14)

        ranks = fractional_midranks([10, 20, 20, 30])
        self.assertEqual(ranks, [Fraction(1, 1), Fraction(5, 2), Fraction(5, 2), Fraction(4, 1)])

        # Exact unrounded Fraction series for TR_non_tr_top10
        exact_tr_non = [
            Fraction(7454, 56135),
            Fraction(7832, 60411),
            Fraction(7459, 60541),
            Fraction(8109, 66117),
            Fraction(9282, 76127),
            Fraction(10751, 82259),
            Fraction(11707, 96028),
            Fraction(11551, 102878),
            Fraction(12813, 112259),
            Fraction(14333, 115524),
            Fraction(16775, 136207),
        ]
        rho_exact = tie_aware_spearman_rho(xs, exact_tr_non)
        # Exact unrounded series has zero ties and yields -53/110 = -0.481818... (vs pre-rounded/broken -0.3909)
        self.assertAlmostEqual(rho_exact, -53.0 / 110.0, places=12)
        ts_slope = exact_theil_sen_slope(xs, [r * 100 for r in exact_tr_non])
        self.assertIsInstance(ts_slope, Fraction)
        self.assertAlmostEqual(float(ts_slope), -0.096289, places=5)

    def test_07_fail_closed_gate_ci_wiring_and_zero_ascii36(self) -> None:
        # Mirror of Lean Theorem 10 (`hardened_audit_gate_fail_closed`)
        self.assertFalse(simpson_audit_gate_admissible(False, True, 10, 10, 10, 10, 0, 500))
        self.assertFalse(simpson_audit_gate_admissible(True, True, 0, 10, 10, 10, 0, 500))
        self.assertFalse(simpson_audit_gate_admissible(True, False, 10, 10, 10, 10, 2947, 500))
        self.assertTrue(simpson_audit_gate_admissible(True, True, 10, 10, 10, 10, 2947, 500))

        with self.assertRaises(TypeError):
            lt_rate_cross(True, 10, 1, 10)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            StratumCell(hits=11, evaluated_total=10)
        with self.assertRaises(ValueError):
            StratumCell(hits=0, evaluated_total=0, null_unindexed=0)

        ci_text = (REPO_ROOT / ".github/workflows/ci.yml").read_text(encoding="utf-8")
        self.assertIn("formal/DriftWatchSimpsonKitagawaSoundness.lean", ci_text)

        for rel in (
            "src/drift_watch/simpson_kitagawa_audit_guard.py",
            "formal/DriftWatchSimpsonKitagawaSoundness.lean",
            "tests/test_simpson_kitagawa_audit_guard.py",
        ):
            txt = (REPO_ROOT / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt, rel)
            self.assertNotIn("/" + "home/", txt, rel)


if __name__ == "__main__":
    unittest.main()
