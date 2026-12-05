#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests and CRN-500 benchmark suite for Coi0FamilyWhittleFailoverGuard.

Covers 18 unit tests + 500-seed Common Random Numbers (CRN-500) verification:
  - T1..T14 general symbolic theorem counterparts & Lean parity
  - W1..W3 concrete live incident witnesses (TRT-BB996EFF, cliff DEFER, twin referee)
  - KURAL-3 zero ASCII-36 enforcement across Python, Test, and Lean files
  - Fail-closed hygiene against bool/float/negative/alias inputs (BLG-E01FE8CE)
  - Weibull-Gamma posterior hazard monotonicity (BLG-3A96A107)
  - CRN-500 comparison: NaiveWhittle vs AccountOnlyCOI vs Coi0FamilyWhittleFailoverGuard
"""

from __future__ import annotations

import itertools
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_ROOT = REPO_ROOT / "src"
if str(SRC_ROOT) not in sys.path:
    sys.path.insert(0, str(SRC_ROOT))

from drift_watch.coi0_family_whittle_failover_guard import (  # noqa: E402
    AccountOnlyCoiRouter,
    Coi0FamilyWhittleFailoverGuard,
    DecisionKind,
    FailoverRequest,
    ModelFamily,
    NaiveWhittleRouter,
    SlotState,
    build_cliff_defer_witness,
    build_trt_bb996eff_witness,
    build_twin_referee_witness,
    build_verification_report,
    canonicalize_account_id,
    cliff_reserve_bps,
    net_utility_defer,
    net_utility_defer_bps,
    net_utility_panic,
    net_utility_panic_bps,
    parse_model_family,
    whittle_index_bps,
)


class TestCoi0FamilyWhittleFailoverGuard(unittest.TestCase):
    """Comprehensive test suite (18 tests) for Coi0FamilyWhittleFailoverGuard."""

    def test_01_kural3_zero_chr36_across_module_tests_and_lean(self) -> None:
        mod_path = REPO_ROOT / "src" / "drift_watch" / "coi0_family_whittle_failover_guard.py"
        tst_path = REPO_ROOT / "tests" / "test_coi0_family_whittle_failover_guard.py"
        lean_path = REPO_ROOT / "formal" / "coi0_whittle" / "DriftWatchCoi0FamilyWhittleFailoverSoundness.lean"
        for path in (mod_path, tst_path, lean_path):
            self.assertTrue(path.exists(), f"Missing expected file: {path}")
            text = path.read_text(encoding="utf-8")
            self.assertEqual(text.count(chr(36)), 0, f"KURAL-3 chr(36) violation in {path}")

    def test_02_coi0_producer_account_and_email_alias_exclusion(self) -> None:
        self.assertEqual(
            canonicalize_account_id("Alpeinstein2018@gmail.com"),
            canonicalize_account_id("  alpeinstein2018  "),
        )
        self.assertEqual(
            canonicalize_account_id("parska97@googlemail.com"),
            canonicalize_account_id("PARSKA97"),
        )
        slots = [
            SlotState(1, 9301, "alpeinstein2018", ModelFamily.NEON, 9500, 1200),
            SlotState(2, 9302, "ALPEINSTEIN2018@gmail.com", ModelFamily.NEON, 9400, 1200),
            SlotState(3, 9319, "parska97@gmail.com", ModelFamily.NEON, 6000, 1200),
        ]
        req = FailoverRequest(
            producer_account="alpeinstein2018@gmail.com",
            producer_family=ModelFamily.CARBON,
            required_family=ModelFamily.NEON,
            require_disjoint_family=True,
            cost_bps=300,
        )
        dec = Coi0FamilyWhittleFailoverGuard.route_slot(slots, req)
        self.assertEqual(dec.decision, DecisionKind.ROUTED)
        assert dec.selected_slot is not None
        self.assertEqual(dec.selected_slot.slot_id, 3)
        self.assertEqual(dec.rejected_reasons[1], "COI_PRODUCER_COLLISION")
        self.assertEqual(dec.rejected_reasons[2], "COI_PRODUCER_COLLISION")

    def test_03_prior_referees_multi_hop_exclusion(self) -> None:
        slots = [
            SlotState(1, 9308, "faruki985310@gmail.com", ModelFamily.NEON, 9000, 1500),
            SlotState(2, 9311, "veira8897", ModelFamily.NEON, 8800, 1500),
            SlotState(3, 9319, "parska97", ModelFamily.NEON, 7200, 1500),
        ]
        req = FailoverRequest(
            producer_account="fsporkulubu9",
            producer_family=ModelFamily.CARBON,
            prior_referees=("faruki985310", "VEIRA8897@gmail.com"),
            required_family=ModelFamily.NEON,
            require_disjoint_family=True,
            cost_bps=250,
        )
        dec = Coi0FamilyWhittleFailoverGuard.route_slot(slots, req)
        self.assertEqual(dec.decision, DecisionKind.ROUTED)
        assert dec.selected_slot is not None
        self.assertEqual(dec.selected_slot.slot_id, 3)
        self.assertEqual(dec.rejected_reasons[1], "COI_PRIOR_REFEREE_COLLISION")
        self.assertEqual(dec.rejected_reasons[2], "COI_PRIOR_REFEREE_COLLISION")

    def test_04_trt_bb996eff_live_port9318_carbon_drift_witness(self) -> None:
        pool, req = build_trt_bb996eff_witness()
        naive_dec = NaiveWhittleRouter.route_slot(pool, req)
        acct_dec = AccountOnlyCoiRouter.route_slot(pool, req)
        guard_dec = Coi0FamilyWhittleFailoverGuard.route_slot(pool, req)

        assert naive_dec.selected_slot is not None
        self.assertEqual(naive_dec.selected_slot.account_id, 101)

        assert acct_dec.selected_slot is not None
        self.assertEqual(acct_dec.selected_slot.port, 9318)
        self.assertEqual(acct_dec.selected_slot.active_family, ModelFamily.CARBON)

        self.assertEqual(guard_dec.decision, DecisionKind.ROUTED)
        assert guard_dec.selected_slot is not None
        self.assertEqual(guard_dec.selected_slot.port, 9319)
        self.assertEqual(guard_dec.selected_slot.account_id, 204)
        self.assertEqual(guard_dec.selected_slot.active_family, ModelFamily.NEON)

    def test_05_hydrogen_subtier_unconditional_rejection(self) -> None:
        slots = [
            SlotState(1, 9320, "alchengtang7", ModelFamily.HYDROGEN, 9950, 600, hazard_bps=5),
        ]
        req = FailoverRequest(
            producer_account="alpeinstein2018",
            producer_family=ModelFamily.CARBON,
            required_family=None,
            require_disjoint_family=False,
            cost_bps=100,
        )
        dec = Coi0FamilyWhittleFailoverGuard.route_slot(slots, req)
        self.assertEqual(dec.decision, DecisionKind.DEFER_UNTIL_RESET)
        self.assertEqual(dec.rejected_reasons[1], "SUBTIER_HYDROGEN_REJECTED")

    def test_06_disjoint_producer_family_enforcement(self) -> None:
        slots = [
            SlotState(1, 9306, "mahmutmaho3169", ModelFamily.CARBON, 8500, 1200),
            SlotState(2, 9319, "parska97", ModelFamily.NEON, 7100, 1200),
        ]
        req_disjoint = FailoverRequest(
            producer_account="alpeinstein2018",
            producer_family=ModelFamily.CARBON,
            required_family=None,
            require_disjoint_family=True,
            cost_bps=200,
        )
        dec1 = Coi0FamilyWhittleFailoverGuard.route_slot(slots, req_disjoint)
        assert dec1.selected_slot is not None
        self.assertEqual(dec1.selected_slot.slot_id, 2)
        self.assertEqual(dec1.rejected_reasons[1], "PRODUCER_FAMILY_COLLISION")

        req_same_ok = FailoverRequest(
            producer_account="alpeinstein2018",
            producer_family=ModelFamily.CARBON,
            required_family=None,
            require_disjoint_family=False,
            cost_bps=200,
        )
        dec2 = Coi0FamilyWhittleFailoverGuard.route_slot(slots, req_same_ok)
        assert dec2.selected_slot is not None
        self.assertEqual(dec2.selected_slot.slot_id, 1)

    def test_07_concurrency_cooldown_and_unhealthy_rejection(self) -> None:
        slots = [
            SlotState(1, 9311, "veira8897", ModelFamily.NEON, 8500, 1200, in_flight=2, max_concurrency=2),
            SlotState(2, 9318, "mulayimabi98", ModelFamily.NEON, 8500, 1200, cooldown_sec=30),
            SlotState(3, 9319, "parska97", ModelFamily.NEON, 8500, 1200, healthy=False),
        ]
        req = FailoverRequest(
            producer_account="alpeinstein2018",
            producer_family=ModelFamily.CARBON,
            required_family=ModelFamily.NEON,
            cost_bps=200,
        )
        dec = Coi0FamilyWhittleFailoverGuard.route_slot(slots, req)
        self.assertEqual(dec.decision, DecisionKind.DEFER_UNTIL_RESET)
        self.assertEqual(dec.rejected_reasons[1], "MAX_CONCURRENCY_REACHED")
        self.assertEqual(dec.rejected_reasons[2], "COOLDOWN_ACTIVE")
        self.assertEqual(dec.rejected_reasons[3], "UNHEALTHY_SLOT")

    def test_08_cliff_reserve_monotonicity_and_bounds(self) -> None:
        self.assertEqual(cliff_reserve_bps(0), 800)
        self.assertEqual(cliff_reserve_bps(1800), 1400)
        self.assertEqual(cliff_reserve_bps(2400), 1600)
        self.assertEqual(cliff_reserve_bps(3600), 2000)
        self.assertEqual(cliff_reserve_bps(7200), 2000)
        prev = cliff_reserve_bps(0)
        for t_sec in range(1, 4200, 17):
            curr = cliff_reserve_bps(t_sec)
            self.assertGreaterEqual(curr, 800)
            self.assertLessEqual(curr, 2000)
            self.assertGreaterEqual(curr, prev)
            prev = curr

    def test_09_cliff_boundary_fail_closed_defer_witness(self) -> None:
        pool, req = build_cliff_defer_witness()
        acct_dec = AccountOnlyCoiRouter.route_slot(pool, req)
        guard_dec = Coi0FamilyWhittleFailoverGuard.route_slot(pool, req)

        self.assertEqual(cliff_reserve_bps(2400), 1600)
        assert acct_dec.selected_slot is not None
        self.assertEqual(acct_dec.selected_slot.slot_id, 10)
        self.assertEqual(guard_dec.decision, DecisionKind.DEFER_UNTIL_RESET)
        self.assertIsNone(guard_dec.selected_slot)
        self.assertEqual(guard_dec.rejected_reasons[10], "AT_OR_BELOW_CLIFF_RESERVE")
        self.assertEqual(guard_dec.rejected_reasons[11], "MAX_CONCURRENCY_REACHED")

    def test_10_whittle_index_monotonicity_and_hazard_antitonicity(self) -> None:
        for r1, r2 in ((2000, 2001), (3500, 6000), (7000, 9500)):
            s_low = whittle_index_bps(4000, r1, 1800, 0, 120)
            s_high = whittle_index_bps(4000, r2, 1800, 0, 120)
            self.assertLess(s_low, s_high)
        for h_low, h_high in ((20, 21), (100, 450), (500, 2000)):
            s_clean = whittle_index_bps(4000, 6500, 1800, 0, h_low)
            s_risky = whittle_index_bps(4000, 6500, 1800, 0, h_high)
            self.assertGreater(s_clean, s_risky)

    def test_11_whittle_maximality_and_deterministic_slot_id_tiebreak(self) -> None:
        slots = [
            SlotState(5, 9318, "mulayimabi98", ModelFamily.NEON, 7000, 1800, hazard_bps=100),
            SlotState(2, 9311, "veira8897", ModelFamily.NEON, 7000, 1800, hazard_bps=100),
            SlotState(9, 9319, "parska97", ModelFamily.NEON, 6200, 1800, hazard_bps=100),
        ]
        req = FailoverRequest(
            producer_account="alpeinstein2018",
            producer_family=ModelFamily.CARBON,
            required_family=ModelFamily.NEON,
            cost_bps=250,
        )
        dec = Coi0FamilyWhittleFailoverGuard.route_slot(slots, req)
        assert dec.selected_slot is not None
        self.assertEqual(dec.selected_slot.slot_id, 2)
        for cand in slots:
            self.assertLessEqual(cand.whittle_score_bps(), dec.selected_slot.whittle_score_bps())

    def test_12_twin_referee_carbon_neon_orthogonality_and_alias_trap(self) -> None:
        pool = build_twin_referee_witness()
        pair, status = Coi0FamilyWhittleFailoverGuard.route_twin_carbon_neon(
            pool,
            producer_account=101,
            producer_family=ModelFamily.ARGON,
            prior_referees=(),
            cost_bps=250,
        )
        self.assertEqual(status, "TWIN_CARBON_NEON_ORTHOGONAL_OK")
        assert pair is not None
        s1, s2 = pair
        self.assertEqual(s1.slot_id, 21)
        self.assertEqual(s2.slot_id, 23)
        self.assertNotEqual(canonicalize_account_id(s1.account_id), canonicalize_account_id(s2.account_id))
        self.assertEqual(s1.active_family, ModelFamily.CARBON)
        self.assertEqual(s2.active_family, ModelFamily.NEON)
        self.assertNotEqual(s1.account_id, 101)
        self.assertNotEqual(s2.account_id, 101)

    def test_13_defer_vs_panic_utility_threshold_exact_and_bps(self) -> None:
        reward, penalty_429, p_429, delay_cost = 250, 180, 2, 100
        self.assertGreater(penalty_429 * p_429, delay_cost + reward)
        self.assertGreater(
            net_utility_defer(delay_cost),
            net_utility_panic(reward, penalty_429, p_429),
        )
        reward_b, pen_b, p429_bps, delay_b = 250, 180, 4800, 20
        self.assertGreater((pen_b + reward_b) * p429_bps, 10000 * delay_b)
        self.assertGreater(
            net_utility_defer_bps(reward_b, delay_b),
            net_utility_panic_bps(reward_b, pen_b, p429_bps),
        )

    def test_14_idempotence_and_permutation_invariance(self) -> None:
        pool, req = build_trt_bb996eff_witness()
        baseline = Coi0FamilyWhittleFailoverGuard.route_slot(pool, req)
        assert baseline.selected_slot is not None

        elig_only = [s for s in pool if Coi0FamilyWhittleFailoverGuard.is_eligible_slot(s, req)[0]]
        dec_filt = Coi0FamilyWhittleFailoverGuard.route_slot(elig_only, req)
        dec_single = Coi0FamilyWhittleFailoverGuard.route_slot([baseline.selected_slot], req)
        self.assertEqual(dec_filt.selected_slot, baseline.selected_slot)
        self.assertEqual(dec_single.selected_slot, baseline.selected_slot)

        for perm in itertools.permutations(pool):
            dec_perm = Coi0FamilyWhittleFailoverGuard.route_slot(list(perm), req)
            self.assertEqual(dec_perm.decision, baseline.decision)
            self.assertEqual(dec_perm.selected_slot, baseline.selected_slot)
            self.assertEqual(dec_perm.whittle_score_bps, baseline.whittle_score_bps)

    def test_15_candidate_narrowing_preserves_safety_invariants(self) -> None:
        pool = build_twin_referee_witness()
        req = FailoverRequest(
            producer_account=101,
            producer_family=ModelFamily.CARBON,
            prior_referees=(206,),
            required_family=ModelFamily.NEON,
            require_disjoint_family=True,
            cost_bps=250,
        )
        for r_len in range(1, len(pool) + 1):
            for sub in itertools.combinations(pool, r_len):
                dec = Coi0FamilyWhittleFailoverGuard.route_slot(list(sub), req)
                if dec.decision == DecisionKind.ROUTED:
                    assert dec.selected_slot is not None
                    s = dec.selected_slot
                    self.assertIn(s, pool)
                    self.assertNotEqual(s.account_id, 101)
                    self.assertNotEqual(s.account_id, 206)
                    self.assertEqual(s.active_family, ModelFamily.NEON)
                    self.assertGreaterEqual(s.remaining_bps, cliff_reserve_bps(s.t_rem_sec) + req.cost_bps)

    def test_16_fail_closed_malformed_bool_nan_negative_inputs(self) -> None:
        self.assertIsNone(parse_model_family("GPT_UNKNOWN"))
        self.assertIsNone(parse_model_family(None))
        self.assertIsNone(canonicalize_account_id(True))
        self.assertIsNone(canonicalize_account_id(""))
        self.assertIsNone(canonicalize_account_id("bad email@a@b"))

        with self.assertRaises(ValueError):
            cliff_reserve_bps(True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            whittle_index_bps(4000, -1, 1200, 0, 50)

        good_slot = SlotState(1, 9319, "parska97", ModelFamily.NEON, 8000, 1200)
        bad_req = FailoverRequest(
            producer_account="",
            producer_family=ModelFamily.CARBON,
            required_family=ModelFamily.NEON,
            cost_bps=250,
        )
        dec = Coi0FamilyWhittleFailoverGuard.route_slot([good_slot], bad_req)
        self.assertEqual(dec.decision, DecisionKind.DEFER_UNTIL_RESET)
        self.assertIn("INVALID_PRODUCER_ACCOUNT", dec.reason)

    def test_17_weibull_gamma_censored_hazard_updater_monotonicity(self) -> None:
        s_ok = SlotState(1, 9319, "parska97", ModelFamily.NEON, 7000, 1800, hazard_bps=90)
        s_429 = SlotState(2, 9319, "parska97", ModelFamily.NEON, 7000, 1800, hazard_bps=90)
        s_ok.observe_outcome(consumed_bps=400, throttled_429=False)
        s_429.observe_outcome(consumed_bps=400, throttled_429=True, cooldown_on_429_sec=135)

        self.assertEqual(s_ok.cooldown_sec, 0)
        self.assertEqual(s_429.cooldown_sec, 135)
        self.assertGreater(s_429.hazard_bps, s_ok.hazard_bps)
        self.assertLess(s_429.whittle_score_bps(), s_ok.whittle_score_bps())

    def test_18_crn_500_simulation_dominance_and_zero_coi_family_violations(self) -> None:
        rep = build_verification_report(num_seeds=500)
        self.assertEqual(rep["kural3_chr36_count"], 0)
        self.assertEqual(len(rep["report_sha256"]), 64)

        crn = rep["crn_500"]
        self.assertEqual(crn["num_seeds"], 500)
        pols = crn["policies"]

        guard = pols["Coi0FamilyWhittleFailoverGuard"]
        naive = pols["NaiveWhittle"]
        acct = pols["AccountOnlyCOI"]

        self.assertEqual(guard["total_coi_violations"], 0)
        self.assertEqual(guard["total_family_violations"], 0)
        self.assertEqual(guard["total_gate_invalidations"], 0)

        self.assertGreater(naive["total_coi_violations"], 0)
        self.assertGreater(acct["total_family_violations"], 0)
        self.assertGreater(naive["total_http_429"], guard["total_http_429"])
        self.assertGreater(acct["total_http_429"], guard["total_http_429"])

        self.assertGreater(crn["guard_http_429_reduction_vs_naive_pct"], 75.0)
        self.assertGreater(crn["guard_http_429_reduction_vs_account_only_pct"], 75.0)
        self.assertGreater(guard["mean_net_utility_usd"], naive["mean_net_utility_usd"])
        self.assertGreater(guard["mean_net_utility_usd"], acct["mean_net_utility_usd"])
        self.assertGreaterEqual(crn["guard_seed_wins_vs_naive"], 495)
        self.assertGreaterEqual(crn["guard_seed_wins_vs_account_only"], 495)


if __name__ == "__main__":
    unittest.main(verbosity=2)
