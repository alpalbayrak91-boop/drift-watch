# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit and parity tests for coupled_multiwindow_grant_scheduler.py.

Strict compliance:
  - Zero ASCII-36 characters anywhere.
  - Zero assert statements (uses unittest TestCase methods so python3 -O -W error
    executes 100% of checks).
"""

from __future__ import annotations

import ast
from fractions import Fraction
from pathlib import Path
import random
import sys
import unittest

_HERE = Path(__file__).resolve().parent
_CANDIDATE_SRCS = (_HERE, _HERE.parent / "src", _HERE.parent / "src" / "drift_watch")
for _p in _CANDIDATE_SRCS:
    if _p.is_dir() and str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

try:
    from drift_watch import coupled_multiwindow_grant_scheduler as cmgs
except ImportError:
    import coupled_multiwindow_grant_scheduler as cmgs  # type: ignore[no-redef]


class CoupledMultiWindowGrantSchedulerTests(unittest.TestCase):
    """Comprehensive verification suite for BLG-OM-73F6D1D7, Brave, Resend/Clerk, and TRT-07660EDC."""

    def test_01_bellman_state_collapse_constructive_witness(self) -> None:
        res = cmgs.witness_bellman_collapse_counterexample()
        self.assertEqual(res["exact_micro_usd"], Fraction(24_000_000, 1))
        self.assertEqual(res["oracle_micro_usd"], Fraction(24_000_000, 1))
        self.assertEqual(res["naive_mask_only_micro_usd"], Fraction(22_500_000, 1))
        self.assertEqual(res["collapse_loss_micro_usd"], Fraction(1_500_000, 1))
        self.assertEqual(
            res["exact_placements"],
            (("GRANT_URGENT_B", 0), ("GRANT_FLEX_A", 3)),
        )
        self.assertEqual(res["naive_placements"], (("GRANT_URGENT_B", 1),))

    def test_02_exact_dp_matches_bruteforce_oracle_across_300_seeded_instances(self) -> None:
        rng = random.Random(20261215)
        spontaneous_collapses = 0
        total_pareto_pruned = 0
        total_bnb_pruned = 0

        for _ in range(300):
            t_hor = rng.randint(4, 7)
            m_tasks = rng.randint(2, 5)
            w24 = rng.randint(2, min(4, t_hor))
            cap_5h = rng.randint(60, 100)
            cap_24h = rng.randint(cap_5h, cap_5h + 40)
            cap_7d = rng.randint(cap_24h + 20, cap_24h * 2 + 40)

            surv = tuple(
                Fraction(rng.randint(4, 10), 10) for _ in range(t_hor)
            )
            init_hist_raw = [rng.randint(0, cap_24h // (w24 + 1)) for _ in range(w24 - 1)]
            init_7d = min(cap_7d, sum(init_hist_raw))

            spec = cmgs.MultiWindowQuotaSpec(
                horizon_slots=t_hor,
                cap_5h=cap_5h,
                cap_24h=cap_24h,
                cap_7d=cap_7d,
                slot_survival_probs=surv,
                window_24h_slots=w24,
                initial_rolling_24h_usage=tuple(init_hist_raw),
                initial_7d_usage=init_7d,
            )

            tasks = []
            for j in range(m_tasks):
                eff = rng.randint(1, min(2, t_hor))
                d_slot = rng.randint(eff - 1, t_hor - 1)
                q5 = rng.randint(25, cap_5h)
                q24 = rng.randint(max(30, cap_24h // 2), cap_24h)
                q7 = rng.randint(25, max(25, cap_7d // eff))
                gross = rng.randint(5, 80) * 1_000_000
                cost = rng.randint(0, 6) * 1_000_000
                tasks.append(
                    cmgs.GrantTask(
                        task_id=f"TASK_{j}",
                        deadline_slot=d_slot,
                        effort_slots=eff,
                        q5=q5,
                        q24=q24,
                        q7=q7,
                        alpha=rng.randint(1, 5),
                        beta=rng.randint(1, 5),
                        gross_payout_micro_usd=gross,
                        app_cost_micro_usd=cost,
                    )
                )

            dp_bnb = cmgs.solve_exact_multiwindow_schedule(spec, tasks, enable_bnb_pruning=True)
            dp_full = cmgs.solve_exact_multiwindow_schedule(spec, tasks, enable_bnb_pruning=False)
            oracle = cmgs.solve_bruteforce_oracle(spec, tasks)
            naive = cmgs.solve_naive_mask_only_edf_dp(spec, tasks)

            self.assertEqual(dp_bnb.expected_net_micro_usd, oracle.expected_net_micro_usd)
            self.assertEqual(dp_full.expected_net_micro_usd, oracle.expected_net_micro_usd)
            self.assertGreaterEqual(
                dp_bnb.expected_net_micro_usd, naive.expected_net_micro_usd
            )
            if dp_bnb.expected_net_micro_usd > naive.expected_net_micro_usd:
                spontaneous_collapses += 1
            total_pareto_pruned += dp_bnb.pareto_pruned_states
            total_bnb_pruned += dp_bnb.bnb_pruned_states

        self.assertGreaterEqual(spontaneous_collapses, 3)
        self.assertGreater(total_pareto_pruned, 50)
        self.assertGreater(total_bnb_pruned, 50)

    def test_03_multi_slot_non_preemptive_survival_and_rolling_expiry(self) -> None:
        spec = cmgs.MultiWindowQuotaSpec(
            horizon_slots=5,
            cap_5h=80,
            cap_24h=100,
            cap_7d=250,
            slot_survival_probs=(
                Fraction(9, 10),
                Fraction(4, 5),
                Fraction(9, 10),
                Fraction(9, 10),
                Fraction(9, 10),
            ),
            window_24h_slots=3,
        )
        t_two_slot = cmgs.GrantTask(
            task_id="BRAVE_POC_2SLOT",
            deadline_slot=4,
            effort_slots=2,
            q5=45,
            q24=45,
            q7=45,
            alpha=1,
            beta=3,
            gross_payout_micro_usd=861_000_000,
            app_cost_micro_usd=0,
        )
        res = cmgs.solve_exact_multiwindow_schedule(spec, (t_two_slot,))
        oracle = cmgs.solve_bruteforce_oracle(spec, (t_two_slot,))
        expected_ev = Fraction(81, 100) * Fraction(1, 4) * Fraction(861_000_000, 1)
        self.assertEqual(res.expected_net_micro_usd, expected_ev)
        self.assertEqual(oracle.expected_net_micro_usd, expected_ev)

    def test_04_whittle_hazard_raev_index_ranking_and_tie_breaking(self) -> None:
        spec = cmgs.MultiWindowQuotaSpec(
            horizon_slots=6,
            cap_5h=100,
            cap_24h=200,
            cap_7d=500,
            slot_survival_probs=[Fraction(9, 10)] * 6,
            window_24h_slots=4,
        )
        t_loose = cmgs.GrantTask(
            task_id="TASK_LOOSE",
            deadline_slot=5,
            effort_slots=1,
            q5=20,
            q24=20,
            q7=20,
            alpha=2,
            beta=2,
            gross_payout_micro_usd=100_000_000,
        )
        t_tight = cmgs.GrantTask(
            task_id="TASK_TIGHT",
            deadline_slot=1,
            effort_slots=1,
            q5=20,
            q24=20,
            q7=20,
            alpha=2,
            beta=2,
            gross_payout_micro_usd=100_000_000,
        )
        t_blocked = cmgs.GrantTask(
            task_id="TASK_OVER_5H",
            deadline_slot=1,
            effort_slots=1,
            q5=150,
            q24=20,
            q7=20,
            alpha=2,
            beta=2,
            gross_payout_micro_usd=900_000_000,
        )
        ranked = cmgs.rank_tasks_by_slot_hazard_raev(
            (t_loose, t_blocked, t_tight), spec, current_slot=0
        )
        self.assertEqual(
            tuple(r.task_id for r in ranked),
            ("TASK_TIGHT", "TASK_LOOSE", "TASK_OVER_5H"),
        )
        self.assertTrue(ranked[0].admissible)
        self.assertFalse(ranked[2].admissible)
        self.assertEqual(ranked[2].status, "BLOCKED_5H_CAP")

    def test_05_fail_closed_domain_and_currency_validation(self) -> None:
        forbidden_char = chr(36)
        with self.assertRaises(ValueError):
            cmgs.validate_currency_unit(forbidden_char + "100")
        with self.assertRaises(ValueError):
            cmgs.validate_currency_unit("EUR")
        with self.assertRaises(ValueError):
            cmgs.GrantTask(
                task_id="BAD_ALPHA",
                deadline_slot=1,
                effort_slots=1,
                q5=10,
                q24=10,
                q7=10,
                alpha=0,
                beta=1,
                gross_payout_micro_usd=1000,
            )
        with self.assertRaises(ValueError):
            cmgs.GrantTask(
                task_id="BAD_BETA",
                deadline_slot=1,
                effort_slots=1,
                q5=10,
                q24=10,
                q7=10,
                alpha=1,
                beta=-1,
                gross_payout_micro_usd=1000,
            )
        with self.assertRaises(ValueError):
            cmgs.GrantTask(
                task_id="BAD_DEADLINE",
                deadline_slot=-1,
                effort_slots=1,
                q5=10,
                q24=10,
                q7=10,
                alpha=1,
                beta=1,
                gross_payout_micro_usd=1000,
            )
        with self.assertRaises(ValueError):
            cmgs.GrantTask(
                task_id="BAD_QUOTA",
                deadline_slot=1,
                effort_slots=1,
                q5=-5,
                q24=10,
                q7=10,
                alpha=1,
                beta=1,
                gross_payout_micro_usd=1000,
            )
        with self.assertRaises(ValueError):
            cmgs.to_exact_probability_fraction(0.5, "float_rejected")

    def test_06_brave_hackerone_20261215_payout_and_rails_verification(self) -> None:
        brave = cmgs.evaluate_brave_bounty_expected_payout_usd()
        self.assertEqual(brave["source_url"], "https://hackerone.com/brave")
        self.assertEqual(brave["verified_date_utc"], "2026-12-15")
        self.assertEqual(brave["weighted_resolved_payout_usd"], Fraction(273707, 625))
        self.assertEqual(brave["weighted_resolved_payout_micro_usd"], 437_931_200)
        self.assertTrue(brave["clears_currencycloud_local_50_usd_on_low_min"])
        self.assertTrue(brave["clears_currencycloud_swift_100_usd_on_weighted_avg"])
        self.assertTrue(brave["clears_usdc_btc_15_usd_on_low_min"])
        self.assertEqual(brave["trial_3_refill_prob"], Fraction(37, 64))

    def test_07_resend_and_clerk_zero_card_cliffs_and_trt07660edc_fencing(self) -> None:
        cliffs = cmgs.audit_zero_card_forever_free_cliffs()
        self.assertEqual(cliffs["resend_free_forever"]["effective_31d_sendable"], 3000)
        self.assertEqual(cliffs["resend_free_forever"]["effective_28d_sendable"], 2800)
        self.assertEqual(cliffs["clerk_hobby_forever_free"]["mru_cap"], 50000)

        self.assertEqual(
            cmgs.verify_fenced_write_barrier_bps(
                lease_epoch=1,
                fencing_token=1,
                pre_update_last_written_token=None,
                pit_stop_drain=False,
                use_fixed_pre_update_cte=False,
            ),
            -28000,
        )
        self.assertEqual(
            cmgs.verify_fenced_write_barrier_bps(
                lease_epoch=5,
                fencing_token=5,
                pre_update_last_written_token=4,
                pit_stop_drain=False,
                use_fixed_pre_update_cte=False,
            ),
            9000,
        )
        self.assertEqual(
            cmgs.verify_fenced_write_barrier_bps(
                lease_epoch=5,
                fencing_token=5,
                pre_update_last_written_token=4,
                pit_stop_drain=True,
                use_fixed_pre_update_cte=False,
            ),
            5000,
        )
        self.assertEqual(
            cmgs.verify_fenced_write_barrier_bps(
                lease_epoch=1,
                fencing_token=1,
                pre_update_last_written_token=None,
                pit_stop_drain=False,
                use_fixed_pre_update_cte=True,
            ),
            10000,
        )
        self.assertEqual(
            cmgs.verify_fenced_write_barrier_bps(
                lease_epoch=5,
                fencing_token=5,
                pre_update_last_written_token=4,
                pit_stop_drain=True,
                use_fixed_pre_update_cte=True,
            ),
            6000,
        )
        self.assertEqual(
            cmgs.verify_fenced_write_barrier_bps(
                lease_epoch=5,
                fencing_token=4,
                pre_update_last_written_token=4,
                pit_stop_drain=False,
                use_fixed_pre_update_cte=True,
            ),
            -20000,
        )

    def test_08_source_code_hygiene_zero_ascii36_and_zero_ast_assert(self) -> None:
        mod_path = Path(cmgs.__file__).resolve()
        test_path = Path(__file__).resolve()
        for path in (mod_path, test_path):
            src = path.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), src, f"Forbidden ASCII-36 in {path.name}")
            tree = ast.parse(src, filename=str(path))
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(assert_nodes), 0, f"ast.Assert found in {path.name}")


if __name__ == "__main__":
    unittest.main()
