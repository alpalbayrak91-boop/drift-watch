# SPDX-License-Identifier: MIT
"""Unit tests for drift_watch.deadline_escrow_speculative_overlap_guard."""

from __future__ import annotations

import hashlib
from pathlib import Path
import unittest

from drift_watch.deadline_escrow_speculative_overlap_guard import (
    compute_speculative_quota_breakeven,
    compute_window_escrow_floor,
    route_speculative_or_serial,
    run_multi_deadline_escrow_crn,
    serial_reference_decode,
    speculative_overlap_decode,
)


class TestSpeculativeOverlapAndDeadlineEscrow(unittest.TestCase):
    def test_non_tautological_dual_stream_exact_match_and_mutation_catch(self) -> None:
        prompt = (3, 14, 15, 9, 26)
        for s in range(100):
            out_ser, m_ser = serial_reference_decode(10000 + s * 7919, prompt, 48)
            out_spc, m_spc = speculative_overlap_decode(10000 + s * 7919, 90000 + s * 6151, prompt, 48, 4, 0.65)
            self.assertIsNot(out_ser, out_spc)
            self.assertNotEqual(m_ser["emitted_id"], m_spc["emitted_id"])
            self.assertNotEqual(m_ser["ctx_id"], m_spc["ctx_id"])
            self.assertEqual(out_ser, out_spc)
            self.assertEqual(
                hashlib.sha256(bytes(out_ser)).hexdigest(),
                hashlib.sha256(bytes(out_spc)).hexdigest(),
            )

        out_ser0, _ = serial_reference_decode(10000, prompt, 48)
        out_bug0, _ = speculative_overlap_decode(10000, 90000, prompt, 48, 4, 0.55, buggy_no_discard=True)
        self.assertNotEqual(out_ser0, out_bug0)

    def test_finite_quota_breakeven_and_fail_closed_downshift(self) -> None:
        be_tight = compute_speculative_quota_breakeven(block_size=4, beta_verify=1.25, quota_abundance_rho=1.0)
        self.assertFalse(bool(be_tight["feasible"]))
        self.assertEqual(route_speculative_or_serial(0.92, 4, 1.25, 1.0), "SERIAL_GREEDY")

        be_mid = compute_speculative_quota_breakeven(block_size=4, beta_verify=1.25, quota_abundance_rho=1.75)
        self.assertTrue(bool(be_mid["feasible"]))
        self.assertAlmostEqual(float(be_mid["p_accept_star"]), 13.0 / 28.0, places=6)
        self.assertAlmostEqual(float(be_mid["p_hit_star"]), 0.715744, places=5)
        self.assertEqual(route_speculative_or_serial(0.65, 4, 1.25, 1.75), "SERIAL_GREEDY")
        self.assertEqual(route_speculative_or_serial(0.82, 4, 1.25, 1.75), "SPECULATIVE_OVERLAP")

    def test_window_escrow_floor_protects_high_value_downstream_jobs(self) -> None:
        floors = compute_window_escrow_floor([(34, 8000.0), (56, 100000.0), (42, 125000.0)], 100)
        self.assertEqual(floors[0], 98)
        self.assertEqual(floors[1], 42)
        self.assertEqual(floors[2], 0)

    def test_multi_deadline_escrow_crn_dominance_and_byte_hygiene(self) -> None:
        stats = run_multi_deadline_escrow_crn(seeds=200, weekly_quota=100)
        self.assertEqual(stats["escrow_429_rate"], 0.0)
        self.assertGreater(stats["myopic_429_rate"], 0.15)
        self.assertLess(stats["escrow_spoilage_rate"], stats["myopic_spoilage_rate"])
        self.assertGreater(stats["net_gain_usd"], 120000.0)
        self.assertEqual(stats["strict_seed_wins"], 200.0)

        raw = (
            Path(__file__).resolve().parents[1]
            / "src"
            / "drift_watch"
            / "deadline_escrow_speculative_overlap_guard.py"
        ).read_bytes()
        self.assertEqual(raw.count(36), 0)


if __name__ == "__main__":
    unittest.main()
