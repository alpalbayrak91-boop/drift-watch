#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for drift_watch.pearl30_weakest_link_quota_allocator."""

from __future__ import annotations

from pathlib import Path
import random
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from drift_watch.pearl30_weakest_link_quota_allocator import (  # noqa: E402
    allocate_pearl30_weakest_link,
)


class TestPearl30WeakestLinkQuotaAllocator(unittest.TestCase):
    def test_01_pure_ast_co_names_empty_and_zero_chr36(self) -> None:
        self.assertEqual(allocate_pearl30_weakest_link.__code__.co_names, ())
        for rel in (
            "src/drift_watch/pearl30_weakest_link_quota_allocator.py",
            "tests/test_pearl30_weakest_link_quota_allocator.py",
            "formal/Pearl30WeakestLinkQuotaSoundness.lean",
        ):
            p = REPO_ROOT / rel
            if p.exists():
                self.assertEqual(p.read_bytes().count(bytes([36])), 0, rel)

    def test_02_lock80_active_ceiling_and_reserve_exhaustion(self) -> None:
        cap, rem, sel = allocate_pearl30_weakest_link(
            contests=(("C1", 2000, 0, 48, (5000, 9000), 2000),),
            monthly_cap=30,
            monthly_used=16,
            per_contest_cap=10,
            lock_pct=80,
        )
        self.assertEqual((cap, rem, len(sel)), (24, 8, 1))
        cap_full, rem_full, sel_full = allocate_pearl30_weakest_link(
            contests=(("C1", 2000, 0, 48, (5000, 9000), 2000),),
            monthly_cap=30,
            monthly_used=24,
            per_contest_cap=10,
            lock_pct=80,
        )
        self.assertEqual((cap_full, rem_full, sel_full), (24, 0, ()))

    def test_03_per_contest_cap_and_closing_window_guard(self) -> None:
        _, _, sel = allocate_pearl30_weakest_link(
            contests=(
                ("SATURATED", 2000, 10, 100, (5000, 9000), 3000),
                ("CLOSING", 2000, 1, 1, (5000, 9000), 3000),
                ("OPEN", 2000, 1, 48, (5000, 9000), 3000),
            ),
            monthly_cap=30,
            monthly_used=16,
            per_contest_cap=10,
            lock_pct=80,
        )
        self.assertEqual([r[0] for r in sel], ["OPEN"])

    def test_04_weakest_link_strict_dominance_500_seeds(self) -> None:
        rng = random.Random(20261205)
        for _ in range(500):
            factors = [rng.randint(2000, 8500) for _ in range(5)]
            if len(set(factors)) < 2:
                factors[0], factors[1] = 2500, 8000
            lift = rng.randint(200, 1400)
            weak_idx = min(range(5), key=lambda i: factors[i])
            weak_val = factors[weak_idx]
            base_prod = 1
            for f in factors:
                base_prod *= f
            up_weak = list(factors)
            up_weak[weak_idx] += lift
            gain_weak = 1
            for f in up_weak:
                gain_weak *= f
            gain_weak -= base_prod
            for k in range(5):
                if factors[k] > weak_val:
                    up_k = list(factors)
                    up_k[k] += lift
                    gain_k = 1
                    for f in up_k:
                        gain_k *= f
                    gain_k -= base_prod
                    self.assertGreater(gain_weak, gain_k)


if __name__ == "__main__":
    unittest.main(verbosity=2)
