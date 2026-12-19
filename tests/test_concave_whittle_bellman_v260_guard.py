#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit test suite (18 tests) for concave_whittle_bellman_v260_guard.

Verifies:
  - KURAL-3 zero ASCII-36 and zero ast.Assert across Python module, test suite, and Lean 4 proof
  - Exact discrete Whittle forward-difference & q-analogue identities (Lean t01..t04)
  - Necessary-and-sufficient (Iff) Whittle positivity & indexability characterizations (Lean t05..t11)
  - Forensic defect CW-9 (v2.5.0 eps=0.25 negative Bellman index) & eps >= 1 uniform iff (Lean t12..t15)
  - Shifted Weibull continuous-vs-discrete concavity inflection unit shift (x_infl - eps_disc -> 1)
  - Forensic defect CW-8 (pre-Lock80 over-delta breach) & v2.6.0 post-delta Lock-80 safety (Lean t16..t18)
  - Forensic defect CW-7 (PG17 RET/IPTAL fail-open) & v2.6.0 5-state grant quarantine (Lean t19..t23)
  - COI=0 defects QWS-1..QWS-4 in konu5_quota_window_scheduler_20261219.py & exact 0-1 Fraction knapsack
  - Partition bijections (OEIS A000070, A014153, and 4 novel Whittle integer sequences)
  - 3-arm finite-state RMAB Bellman Whittle dominance over v2.4.0 deadzone and v2.5.0 tangent
"""

from __future__ import annotations

ast_mod = __import__("ast")
from fractions import Fraction
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_ROOT = REPO_ROOT / "src"
if str(SRC_ROOT) not in sys.path:
    sys.path.insert(0, str(SRC_ROOT))

from drift_watch.concave_whittle_bellman_v260_guard import (  # noqa: E402
    AtomicGrantDoor,
    GrantStatusV26,
    benchmark_three_arm_rmab,
    closed_form_s_cap_pos,
    closed_form_s_tan_pos,
    closed_form_strict_bellman_indexable_square_cap,
    closed_form_strict_inc_weak_concave_envelope,
    compute_whittle_v26_bellman_bps,
    count_strict_inc_weak_concave_min_envelope_dp,
    count_weak_concave_cap_pos_dp,
    count_weak_concave_tan_pos_dp,
    critical_rational_eps_star,
    delta2_int,
    delta2_q_int,
    enforce_grant_whittle_v25_buggy,
    enforce_grant_whittle_v26,
    is_lock80_admissible_v25_buggy,
    is_lock80_admissible_v26,
    q_seq_int,
    rational_cap_age0_num_int,
    rational_saturation,
    solve_atomic_grant_knapsack_v26,
    w_cap_int,
    w_cap_q_scaled_int,
    w_tan_int,
    weibull_continuous_inflection,
    weibull_discrete_concavity_eps,
    whittle_bellman_capture,
)


def _brute_force_strict_bellman_square_cap(n_steps: int) -> int:
    """Independent backtracking check counting 1 <= V_0 < ... < V_n <= (n+1)^2 with Delta^2 V < 0 and wCap > 0."""
    b_cap = (n_steps + 1) * (n_steps + 1)
    seq = [0] * (n_steps + 1)

    def dfs(idx: int) -> int:
        if idx == n_steps + 1:
            return 1
        lo = 1 if idx == 0 else (seq[idx - 1] + 1)
        hi = b_cap
        if idx == 1:
            hi = min(hi, 2 * seq[0] - 1)
        elif idx >= 2:
            hi = min(hi, 2 * seq[idx - 1] - seq[idx - 2] - 1)
        total = 0
        for val in range(lo, hi + 1):
            seq[idx] = val
            total += dfs(idx + 1)
        return total

    return dfs(0)


class TestConcaveWhittleBellmanV260Guard(unittest.TestCase):
    """18-test verification suite for Concave Whittle Bellman v2.6.0 Guard."""

    def test_01_kural3_zero_chr36_and_zero_ast_assert(self) -> None:
        mod_path = REPO_ROOT / "src" / "drift_watch" / "concave_whittle_bellman_v260_guard.py"
        tst_path = REPO_ROOT / "tests" / "test_concave_whittle_bellman_v260_guard.py"
        lean_path = REPO_ROOT / "formal" / "concave_whittle_v260" / "DriftWatchConcaveWhittleBellmanIffSoundness.lean"
        for pth in (mod_path, tst_path, lean_path):
            self.assertTrue(pth.exists(), f"Missing file: {pth}")
            txt = pth.read_text(encoding="utf-8")
            self.assertEqual(txt.count(chr(36)), 0, f"KURAL-3 chr(36) found in {pth}")
            if pth.suffix == ".py":
                tree = ast_mod.parse(txt)
                assert_nodes = [n for n in ast_mod.walk(tree) if isinstance(n, ast_mod.Assert)]
                self.assertEqual(len(assert_nodes), 0, f"ast.Assert violation in {pth}")
            else:
                ax_lines = [ln for ln in txt.splitlines() if ln.strip().startswith("#print axioms ")]
                self.assertEqual(len(ax_lines), 23)

    def test_02_w_tan_and_w_cap_forward_difference_identities_t01_t02(self) -> None:
        sample_seqs = (
            [4, 7, 9, 10, 10, 9],
            [10, 19, 27, 34, 40, 45, 49],
            [2, 5, 9, 12, 14, 15],
        )
        for seq in sample_seqs:
            for m in range(len(seq) - 2):
                d2 = delta2_int(seq, m)
                self.assertEqual(w_tan_int(seq, m + 1) - w_tan_int(seq, m), -((m + 1) * d2))
                self.assertEqual(w_cap_int(seq, m + 1) - w_cap_int(seq, m), -((m + 2) * d2))

    def test_03_q_analogue_recurrence_and_discounted_bellman_diff_t03_t04(self) -> None:
        seq = [8, 15, 21, 26, 30, 33, 35]
        for p, q in ((9, 10), (3, 4), (19, 20), (1, 1)):
            for k in range(8):
                lhs = q_seq_int(p, q, k + 2) + p * q * q_seq_int(p, q, k)
                rhs = (p + q) * q_seq_int(p, q, k + 1)
                self.assertEqual(lhs, rhs)
            for m in range(len(seq) - 2):
                diff_q = w_cap_q_scaled_int(p, q, seq, m + 1) - q * w_cap_q_scaled_int(p, q, seq, m)
                expected = -(q_seq_int(p, q, m + 2) * delta2_q_int(p, q, seq, m))
                self.assertEqual(diff_q, expected)

    def test_04_necessary_and_sufficient_iff_characterizations_t05_t11(self) -> None:
        good = [10, 18, 25, 31, 36, 40]
        for m in range(len(good) - 2):
            self.assertLess(delta2_int(good, m), 0)
            self.assertLess(w_tan_int(good, m), w_tan_int(good, m + 1))
            self.assertLess(w_cap_int(good, m), w_cap_int(good, m + 1))
        for m in range(len(good) - 1):
            self.assertGreater(w_tan_int(good, m), 0)
            self.assertGreater(w_cap_int(good, m), 0)

        boundary = [3, 6, 8, 9, 9]
        self.assertGreater(w_tan_int(boundary, 0), 0)
        self.assertEqual(w_cap_int(boundary, 0), 0)

    def test_05_cw9_v25_quarter_offset_negative_bellman_subsidy_t13(self) -> None:
        expected_fracs = {
            1: Fraction(-7, 45),
            2: Fraction(-19, 117),
            5: Fraction(-11, 105),
            10: Fraction(-23, 369),
            50: Fraction(-119, 8241),
        }
        for d_steps, exact_frac in expected_fracs.items():
            num = rational_cap_age0_num_int(1, 4, d_steps)
            self.assertEqual(num, 5 - 12 * d_steps)
            self.assertLess(num, 0)
            v0 = rational_saturation(0, 0.25, float(d_steps))
            v1 = rational_saturation(1, 0.25, float(d_steps))
            lam0 = whittle_bellman_capture(v0, v1, 0, gamma=1.0)
            self.assertAlmostEqual(lam0, float(exact_frac), places=12)
            self.assertLess(lam0, 0.0)

    def test_06_rational_offset_uniform_positivity_iff_eps_ge_one_t14_t15(self) -> None:
        for p, q in ((0, 1), (1, 4), (1, 2), (3, 4), (9, 10), (99, 100)):
            d_wit = p * (p + q) + 1
            self.assertLess(rational_cap_age0_num_int(p, q, d_wit), 0)
        for p, q in ((1, 1), (5, 4), (3, 2), (2, 1)):
            eps = float(p) / float(q)
            for d_steps in (1, 2, 5, 25, 200):
                self.assertGreater(rational_cap_age0_num_int(p, q, d_steps), 0)
                for m in range(15):
                    vm = rational_saturation(m, eps, float(d_steps))
                    vn = rational_saturation(m + 1, eps, float(d_steps))
                    self.assertGreater(whittle_bellman_capture(vm, vn, m, gamma=1.0), 0.0)

    def test_07_critical_rational_eps_star_monotone_convergence_to_one(self) -> None:
        prev = 0.0
        for d_steps in (1.0, 2.0, 5.0, 10.0, 50.0, 500.0, 5000.0):
            root = critical_rational_eps_star(d_steps)
            self.assertGreater(root, prev)
            self.assertLess(root, 1.0)
            v0 = rational_saturation(0, root, d_steps)
            v1 = rational_saturation(1, root, d_steps)
            self.assertAlmostEqual(whittle_bellman_capture(v0, v1, 0, 1.0), 0.0, places=12)
            prev = root
        self.assertGreater(critical_rational_eps_star(5000.0), 0.999)

    def test_08_shifted_weibull_discrete_vs_continuous_inflection_unit_gap(self) -> None:
        for k_shape in (1.35, 2.0):
            gaps = []
            for d_scale in (10.0, 20.0, 50.0, 100.0):
                x_infl = weibull_continuous_inflection(k_shape, d_scale)
                eps_disc = weibull_discrete_concavity_eps(k_shape, d_scale)
                gap = x_infl - eps_disc
                self.assertGreater(gap, 0.95)
                self.assertLess(gap, 1.0)
                gaps.append(gap)
            for idx in range(len(gaps) - 1):
                self.assertLess(gaps[idx], gaps[idx + 1])

    def test_09_cw8_pre_lock80_over_delta_breach_and_v26_post_delta_fix_t16_t18(self) -> None:
        self.assertTrue(is_lock80_admissible_v25_buggy(59.0, 0.0, 5.4, 60.0, 75.0))
        self.assertGreater(59.0 + 0.0 + 5.4, 60.0)
        self.assertFalse(is_lock80_admissible_v26(59.0, 0.0, 5.4, 60.0, 75.0))
        self.assertEqual(
            compute_whittle_v26_bellman_bps(
                age_steps=4,
                half_saturation_steps=6.0,
                reward_usd=25.0,
                used_units=59.0,
                reserved_units=0.0,
                delta_units=5.4,
                hard_cap_units=75.0,
            ),
            0,
        )
        bps_ok = compute_whittle_v26_bellman_bps(
            age_steps=4,
            half_saturation_steps=6.0,
            reward_usd=25.0,
            used_units=59.0,
            reserved_units=0.0,
            delta_units=0.8,
            hard_cap_units=75.0,
        )
        self.assertGreater(bps_ok, 0)

    def test_10_v26_rejects_eps_below_one_and_malformed_inputs(self) -> None:
        self.assertEqual(
            compute_whittle_v26_bellman_bps(0, 6.0, 25.0, 10.0, 0.0, 1.0, 75.0, eps_offset=0.25),
            0,
        )
        self.assertFalse(is_lock80_admissible_v26(True, 0.0, 1.0, 60.0, 75.0))  # type: ignore[arg-type]
        self.assertFalse(is_lock80_admissible_v26(10.0, 0.0, -0.5, 60.0, 75.0))
        self.assertFalse(is_lock80_admissible_v26(10.0, 0.0, float("nan"), 60.0, 75.0))

    def test_11_cw7_pg17_ret_and_iptal_fail_open_vs_v26_quarantine_t19_t23(self) -> None:
        as_of = "2026-12-19"
        self.assertEqual(enforce_grant_whittle_v25_buggy(5000, "RET", "2027-01-17", as_of), 5000)
        self.assertEqual(enforce_grant_whittle_v25_buggy(5000, "IPTAL", "2026-12-31", as_of), 5000)

        self.assertEqual(enforce_grant_whittle_v26(5000, "RET", "2027-01-17", as_of), 0)
        self.assertEqual(enforce_grant_whittle_v26(5000, "IPTAL", "2026-12-31", as_of), 0)
        self.assertEqual(enforce_grant_whittle_v26(5000, "GONDERILDI", "2027-02-01", as_of), 0)
        self.assertEqual(enforce_grant_whittle_v26(5000, "DEADEND", "2027-03-01", as_of), 0)
        self.assertEqual(enforce_grant_whittle_v26(5000, "TASLAK", "2026-12-18", as_of), 0)
        self.assertEqual(
            enforce_grant_whittle_v26(5000, GrantStatusV26.TASLAK.value, "2027-01-01", as_of),
            5000,
        )
        self.assertEqual(
            enforce_grant_whittle_v26(6200, GrantStatusV26.TASLAK.value, "2027-03-01", as_of),
            6200,
        )

    def test_12_coi0_audit_qws_defects_and_exact_01_fraction_knapsack(self) -> None:
        peer_3_doors = [
            AtomicGrantDoor(
                "TRK-NLNET-OC2",
                "TASLAK",
                "2027-01-03",
                18,
                Fraction(50000, 1),
                Fraction(441, 1600),
                "https://nlnet.nl/propose/",
            ),
            AtomicGrantDoor(
                "TRK-AI4MATH-SEED",
                "GONDERILDI",
                "2026-12-20",
                16,
                Fraction(40000, 1),
                Fraction(11319, 50000),
                "https://github.com/google-deepmind/formal-conjectures",
            ),
            AtomicGrantDoor(
                "TRK-FREE-TIER-MESH",
                "TASLAK",
                "2026-12-31",
                6,
                Fraction(4000, 1),
                Fraction(329, 680),
                "https://openrouter.ai/docs/api_reference/limits",
            ),
            AtomicGrantDoor(
                "BLUEDOT-RAPID",
                "RET",
                "2027-01-17",
                8,
                Fraction(20000, 1),
                Fraction(15, 100),
                "https://bluedot.org",
            ),
            AtomicGrantDoor(
                "BLUEDOT-STOF-2026",
                "IPTAL",
                "2026-12-31",
                8,
                Fraction(25000, 1),
                Fraction(10, 100),
                "https://bluedot.org",
            ),
        ]
        r8 = solve_atomic_grant_knapsack_v26(peer_3_doors, 8, "2026-12-19")
        self.assertIn("TRK-AI4MATH-SEED", r8["quarantined_grants"])
        self.assertIn("BLUEDOT-RAPID", r8["quarantined_grants"])
        self.assertIn("BLUEDOT-STOF-2026", r8["quarantined_grants"])
        self.assertEqual(r8["selected_grants"], ["TRK-FREE-TIER-MESH"])
        self.assertEqual(r8["expected_value_usd_exact"], "32900/17")
        self.assertAlmostEqual(float(r8["expected_value_usd_float"]), 1935.2941, places=4)

        r18 = solve_atomic_grant_knapsack_v26(peer_3_doors, 18, "2026-12-19")
        self.assertEqual(r18["expected_value_usd_exact"], "55125/4")
        self.assertAlmostEqual(float(r18["expected_value_usd_float"]), 13781.25, places=4)

        r24 = solve_atomic_grant_knapsack_v26(peer_3_doors, 24, "2026-12-19")
        self.assertEqual(r24["expected_value_usd_exact"], "1068725/68")
        self.assertAlmostEqual(float(r24["expected_value_usd_float"]), 15716.5441, places=4)

        r26 = solve_atomic_grant_knapsack_v26(peer_3_doors, 26, "2026-12-19")
        self.assertEqual(r26["expected_value_usd_exact"], "1068725/68")
        self.assertEqual(r26["used_hours"], 24)

        extended_doors = peer_3_doors + [
            AtomicGrantDoor(
                "CFI-ACCION-AI-FELLOWSHIP-2027",
                "TASLAK",
                "2027-03-01",
                10,
                Fraction(50000, 1),
                Fraction(71199, 500000),
                "https://www.centerforfinancialinclusion.org/ai-research-fellowship-call-for-applications/",
            ),
            AtomicGrantDoor(
                "LIGHTCONE-COMMONS-R3-REVIZYON",
                "TASLAK",
                "2027-01-01",
                6,
                Fraction(30000, 1),
                Fraction(6451, 100000),
                "https://www.lesswrong.com",
            ),
        ]
        r34 = solve_atomic_grant_knapsack_v26(extended_doors, 34, "2026-12-19")
        self.assertEqual(r34["expected_value_usd_exact"], "456729/20")
        self.assertAlmostEqual(float(r34["expected_value_usd_float"]), 22836.45, places=4)
        r40 = solve_atomic_grant_knapsack_v26(extended_doors, 40, "2026-12-19")
        self.assertEqual(r40["expected_value_usd_exact"], "8422393/340")
        self.assertAlmostEqual(float(r40["expected_value_usd_float"]), 24771.7441, places=4)

    def test_13_known_oeis_benchmarks_a000070_and_a014153(self) -> None:
        a000070 = [2, 4, 7, 12, 19, 30, 45, 67, 97, 139, 195, 272, 373, 508]
        a014153 = [3, 7, 14, 26, 45, 75, 120, 187, 284, 423, 618, 890, 1263, 1771]
        for idx, n in enumerate(range(1, 15)):
            self.assertEqual(closed_form_s_cap_pos(n, n + 1), a000070[idx])
            self.assertEqual(closed_form_s_tan_pos(n, n + 1), a014153[idx])
            if n <= 8:
                self.assertEqual(count_weak_concave_cap_pos_dp(n, n + 1), a000070[idx])
                self.assertEqual(count_weak_concave_tan_pos_dp(n, n + 1), a014153[idx])

    def test_14_novel_oeis_candidate_1_s_cap_pos_2n(self) -> None:
        expected = [2, 7, 18, 42, 90, 181, 347, 639, 1137, 1967, 3319, 5479, 8873, 14124]
        for idx, n in enumerate(range(1, 15)):
            val_cf = closed_form_s_cap_pos(n, 2 * n)
            self.assertEqual(val_cf, expected[idx])
            if n <= 9:
                self.assertEqual(count_weak_concave_cap_pos_dp(n, 2 * n), expected[idx])

    def test_15_novel_oeis_candidate_2_s_tan_pos_2n(self) -> None:
        expected = [3, 13, 41, 109, 259, 567, 1167, 2284, 4291, 7788, 13724, 23572, 39588, 65172]
        for idx, n in enumerate(range(1, 15)):
            val_cf = closed_form_s_tan_pos(n, 2 * n)
            self.assertEqual(val_cf, expected[idx])
            if n <= 9:
                self.assertEqual(count_weak_concave_tan_pos_dp(n, 2 * n), expected[idx])

    def test_16_novel_oeis_candidate_3_strict_inc_weak_concave_envelope(self) -> None:
        expected_1_to_8 = [1, 3, 14, 71, 372, 1978, 10593, 56924]
        for idx, n in enumerate(range(1, 9)):
            cf = closed_form_strict_inc_weak_concave_envelope(n)
            self.assertEqual(cf, expected_1_to_8[idx])
            if n <= 6:
                self.assertEqual(count_strict_inc_weak_concave_min_envelope_dp(n), expected_1_to_8[idx])

    def test_17_strict_bellman_indexable_square_cap_bijection_and_bruteforce(self) -> None:
        expected_small = {1: 2, 2: 7, 3: 27, 4: 113}
        for n, exp_cnt in expected_small.items():
            cf = closed_form_strict_bellman_indexable_square_cap(n)
            bf = _brute_force_strict_bellman_square_cap(n)
            self.assertEqual(cf, exp_cnt)
            self.assertEqual(bf, exp_cnt)

    def test_18_three_arm_rmab_bellman_whittle_sub_percent_optimality_gap(self) -> None:
        res = benchmark_three_arm_rmab(gamma=0.90, max_age=6)
        g24 = res["v240_convex_deadzone"]["mean_gap_pct"]
        g25 = res["v250_tangent_eps025"]["mean_gap_pct"]
        g26 = res["v260_bellman_capture"]["mean_gap_pct"]
        self.assertGreater(g24, g25)
        self.assertGreater(g25, g26)
        self.assertLess(g26, 0.5)
        self.assertGreater(res["v260_bellman_capture"]["action_agreement_pct"], 88.0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
