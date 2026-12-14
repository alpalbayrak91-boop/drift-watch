# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for dual_window_tranche_orthogonality_guard (python3 -O safe, 0 ast.Assert, 0 chr(36))."""

from __future__ import annotations

import ast
import pathlib
import random
import unittest

from drift_watch.dual_window_tranche_orthogonality_guard import (
    canonical_python_ast_sha256,
    check_bipartite_scope_orthogonality,
    evaluate_dual_window_quota_gate,
    exact_floor_remainder_split,
    exact_tail_remainder_split,
    osten_largest_remainder_split,
    rank_edf_cross_multiplied,
)


class TestDualWindowTrancheOrthogonalityGuard(unittest.TestCase):
    def test_exact_tranche_splits_eliminate_rounding_cracks(self) -> None:
        b_25k = 25_000 * 1_000_000
        eq = exact_floor_remainder_split(b_25k, 3)
        tail = exact_tail_remainder_split(b_25k, 3)
        self.assertEqual(sum(eq), b_25k)
        self.assertEqual(eq, [8_333_333_334, 8_333_333_333, 8_333_333_333])
        self.assertEqual(sum(tail), b_25k)
        self.assertEqual(tail, [8_333_333_333, 8_333_333_333, 8_333_333_334])
        self.assertGreaterEqual(tail[-1], tail[0])

    def test_randomized_2000_tranche_conservation(self) -> None:
        rng = random.Random(2026121418)
        for _ in range(2000):
            total = rng.randint(0, 500_000 * 1_000_000)
            k = rng.randint(1, 37)
            weights = [rng.randint(1, 50_000) for _ in range(k)]
            p1 = exact_floor_remainder_split(total, k)
            p2 = exact_tail_remainder_split(total, k)
            p3 = osten_largest_remainder_split(total, weights)
            self.assertEqual(sum(p1), total)
            self.assertLessEqual(max(p1) - min(p1), 1)
            self.assertEqual(sum(p2), total)
            self.assertGreaterEqual(p2[-1], p2[0])
            self.assertEqual(sum(p3), total)
            self.assertTrue(all(x >= 0 for x in p3))

    def test_bipartite_scope_orthogonality_catches_spec_gaming(self) -> None:
        src_a = (
            'def build_receipt(x):\n'
            '    """Program A docstring"""\n'
            '    return sorted(x)\n'
        )
        src_gamed = (
            '# Altered comment header\n'
            'def build_receipt(x):\n'
            '    """Program B altered docstring"""\n'
            '    return sorted(x)\n'
        )
        src_disjoint = (
            'def score_matrix(rows):\n'
            '    return [len(r) for r in rows]\n'
        )
        self.assertEqual(canonical_python_ast_sha256(src_a), canonical_python_ast_sha256(src_gamed))

        wp_a = {
            "program_id": "PROG-A",
            "wp_id": "WP-A1",
            "title": "Canonical Receipt Builder",
            "deliverables": [{"repo": "github.com/org/repo", "module": "pkg/rec.py", "raw_bytes": src_a, "lang": "python"}],
        }
        wp_b_gamed = {
            "program_id": "PROG-B",
            "wp_id": "WP-B1",
            "title": "Open Audit Serializer",
            "deliverables": [{"repo": "GITHUB.COM/ORG/REPO/", "module": "/pkg/rec.py", "raw_bytes": src_gamed, "lang": "python"}],
        }
        wp_b_clean = {
            "program_id": "PROG-B",
            "wp_id": "WP-B2",
            "title": "Empirical Matrix Scorer",
            "deliverables": [{"repo": "github.com/org/other", "module": "pkg/mat.py", "raw_bytes": src_disjoint, "lang": "python"}],
        }
        bad = check_bipartite_scope_orthogonality([wp_a, wp_b_gamed])
        self.assertFalse(bad["orthogonal"])
        self.assertEqual(bad["violation_count"], 2)
        good = check_bipartite_scope_orthogonality([wp_a, wp_b_clean])
        self.assertTrue(good["orthogonal"])
        self.assertEqual(good["violation_count"], 0)

    def test_dual_window_quota_prevents_weekly_starvation(self) -> None:
        blocked = evaluate_dual_window_quota_gate(
            used_5h=0, cap_5h=100, used_7d=990, cap_7d=1000, reserve_edf=10, req_cost=10, is_edf=False
        )
        self.assertFalse(blocked["admit"])
        self.assertEqual(blocked["effective_budget"], 0)
        self.assertTrue(blocked["edf_reserve_intact"])

        edf_ok = evaluate_dual_window_quota_gate(
            used_5h=0, cap_5h=100, used_7d=990, cap_7d=1000, reserve_edf=10, req_cost=10, is_edf=True
        )
        self.assertTrue(edf_ok["admit"])
        self.assertEqual(edf_ok["remaining_7d_after"], 0)

    def test_edf_cross_multiplied_monotone_ranking(self) -> None:
        cands = [
            {"id": "FAR", "ev_micro_usd": 20_000_000_000, "hours_to_deadline": 400, "effort_hours": 4},
            {"id": "NEAR", "ev_micro_usd": 20_000_000_000, "hours_to_deadline": 84, "effort_hours": 4},
        ]
        ranked = rank_edf_cross_multiplied(cands)
        self.assertEqual([r["id"] for r in ranked], ["NEAR", "FAR"])

    def test_hygiene_zero_assert_and_zero_ascii36(self) -> None:
        mod_path = pathlib.Path(__file__).resolve().parents[1] / "src" / "drift_watch" / "dual_window_tranche_orthogonality_guard.py"
        for p in (mod_path, pathlib.Path(__file__).resolve()):
            txt = p.read_text(encoding="utf-8")
            self.assertEqual(txt.count(chr(36)), 0)
            tree = ast.parse(txt)
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(assert_nodes), 0)


if __name__ == "__main__":
    unittest.main()
