# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit, boundary, adversarial, and AST-hygiene tests for pcro_solvency_sprt_allpay_guard."""

from __future__ import annotations

import ast
from fractions import Fraction
import pathlib
import shutil
import subprocess
import sys
import unittest

_HERE = pathlib.Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))
_SRC = _HERE.parent / "src"
if _SRC.is_dir() and str(_SRC) not in sys.path:
    sys.path.insert(0, str(_SRC))

try:
    from drift_watch.pcro_solvency_sprt_allpay_guard import (
        LIVE_PG17_PCRO_LEDGER_20261205,
        MICRO_USD_PER_USD,
        OPENALEX_DEC05_1535_TRANSFERS,
        PcroEscrowLedgerRow,
        audit_pcro_escrow_solvency,
        build_deterministic_konu5_receipt,
        compute_compound_poisson_quota_reserve,
        compute_empirical_likelihood_upper_bound,
        evaluate_allpay_bounty_gate,
        format_micro_usd,
        render_pcro_5bucket_migration_taslak_sql,
        run_wald_sprt_sunset_detector,
        verify_dec05_1535_openalex_pairs,
        verify_proofgate_gosf_manifest_snapshot,
    )
except ImportError:
    from pcro_solvency_sprt_allpay_guard import (  # type: ignore[no-redef]
        LIVE_PG17_PCRO_LEDGER_20261205,
        MICRO_USD_PER_USD,
        OPENALEX_DEC05_1535_TRANSFERS,
        PcroEscrowLedgerRow,
        audit_pcro_escrow_solvency,
        build_deterministic_konu5_receipt,
        compute_compound_poisson_quota_reserve,
        compute_empirical_likelihood_upper_bound,
        evaluate_allpay_bounty_gate,
        format_micro_usd,
        render_pcro_5bucket_migration_taslak_sql,
        run_wald_sprt_sunset_detector,
        verify_dec05_1535_openalex_pairs,
        verify_proofgate_gosf_manifest_snapshot,
    )


class TestPcroSolvencySprtAllpayGuard(unittest.TestCase):
    def test_01_openalex_five_disjoint_pairs_and_exact_ratios(self) -> None:
        self.assertEqual(len(OPENALEX_DEC05_1535_TRANSFERS), 5)
        rep = verify_dec05_1535_openalex_pairs()
        self.assertEqual(rep["pair_count"], 5)
        self.assertEqual(rep["distinct_subfield_count"], 10)
        self.assertEqual(rep["exact_mean_ratio_num"], 3454)
        self.assertEqual(rep["exact_mean_ratio_den"], 5)
        self.assertAlmostEqual(rep["mean_asymmetry_ratio"], 690.80, places=4)
        self.assertAlmostEqual(rep["min_asymmetry_ratio"], 181.25, places=4)
        self.assertAlmostEqual(rep["max_asymmetry_ratio"], 1567.50, places=4)
        self.assertTrue(rep["zero_prior_overlap"])

    def test_02_pcro_escrow_phantom_haircut_and_lock80_bounds(self) -> None:
        rep = audit_pcro_escrow_solvency(LIVE_PG17_PCRO_LEDGER_20261205, as_of_iso="2026-12-05")
        self.assertEqual(rep["row_count"], 11)
        self.assertEqual(rep["naive_available_usd"], "52300.0000 USD")
        self.assertEqual(rep["phantom_total_usd"], "52000.0000 USD")
        self.assertEqual(rep["solo_ineligible_phantom_usd"], "1000.0000 USD")
        self.assertEqual(rep["corporate_unapplied_phantom_usd"], "51000.0000 USD")
        self.assertAlmostEqual(rep["phantom_share_pct"], 99.4264, places=4)
        self.assertEqual(rep["verified_active_gross_usd"], "300.0000 USD")
        self.assertEqual(rep["lock80_usable_usd"], "240.0000 USD")
        self.assertEqual(rep["lock20_reserve_usd"], "60.0000 USD")
        self.assertEqual(rep["active_horizon_days"], 60)
        self.assertEqual(rep["max_safe_daily_burn_usd"], "4.0000 USD")
        self.assertEqual(len(rep["four_bucket_forced_phantom_programs"]), 10)
        self.assertLess(rep["lundberg_ruin_upper_bound"], 0.05)
        self.assertLess(rep["naive_sizing_exhausts_lock80_in_days"], 0.30)

    def test_03_pcro_rejects_card_overage_and_broken_conservation(self) -> None:
        bad_overage = list(LIVE_PG17_PCRO_LEDGER_20261205)
        bad_overage[0] = PcroEscrowLedgerRow(
            "BAD-CARD",
            "Bad",
            "Tier",
            1000,
            1000,
            0,
            0,
            0,
            1,
            "2027-01-01",
            "ACTIVE_BOOKED",
            False,
            "2026-12-01",
        )
        with self.assertRaises(ValueError):
            audit_pcro_escrow_solvency(bad_overage)

        bad_cons = list(LIVE_PG17_PCRO_LEDGER_20261205)
        bad_cons[0] = PcroEscrowLedgerRow(
            "BAD-CONS",
            "Bad",
            "Tier",
            1000,
            500,
            0,
            0,
            0,
            0,
            "2027-01-01",
            "ACTIVE_BOOKED",
            False,
            "2026-12-01",
        )
        with self.assertRaises(ValueError):
            audit_pcro_escrow_solvency(bad_cons)

    def test_04_compound_poisson_burst_dominates_simple_poisson(self) -> None:
        cliff_60k = compute_compound_poisson_quota_reserve(
            window_cap_tokens=60_000,
            arrival_rate_lambda=5.0,
            mean_batch_tokens=4_200.0,
            second_moment_batch_tokens=22_000_000.0,
            max_429_tail_prob=0.05,
        )
        self.assertGreater(
            cliff_60k["compound_poisson_variance"], cliff_60k["simple_poisson_variance"]
        )
        self.assertGreater(cliff_60k["variance_inflation_factor"], 5_000.0)
        self.assertLess(cliff_60k["naive_simple_poisson_reserve_tokens"], 60_000)
        self.assertGreater(cliff_60k["required_reserve_tokens"], 60_000)
        self.assertFalse(cliff_60k["admissible"])

        safe_100k = compute_compound_poisson_quota_reserve(
            window_cap_tokens=100_000,
            arrival_rate_lambda=5.0,
            mean_batch_tokens=4_200.0,
            second_moment_batch_tokens=22_000_000.0,
            max_429_tail_prob=0.05,
        )
        self.assertTrue(safe_100k["admissible"])
        self.assertEqual(
            safe_100k["safe_dispatch_budget_tokens"],
            100_000 - safe_100k["required_reserve_tokens"],
        )

        with self.assertRaises(ValueError):
            compute_compound_poisson_quota_reserve(
                window_cap_tokens=10_000,
                arrival_rate_lambda=2.0,
                mean_batch_tokens=100.0,
                second_moment_batch_tokens=50.0,
            )

    def test_05_allpay_bounty_filter_rejects_crowded_accepts_carveout(self) -> None:
        crowded = evaluate_allpay_bounty_gate(
            prize_micro_usd=5_000 * MICRO_USD_PER_USD,
            sunk_poc_cost_micro_usd=450 * MICRO_USD_PER_USD,
            effective_symmetric_hunters_n=40,
            domain_qualification_prob=Fraction(4, 5),
        )
        self.assertEqual(crowded["decision"], "REJECT_OVERCROWDED_ALLPAY")
        self.assertLess(crowded["expected_net_surplus_micro_usd"], 0)

        carveout = evaluate_allpay_bounty_gate(
            prize_micro_usd=25_000 * MICRO_USD_PER_USD,
            sunk_poc_cost_micro_usd=600 * MICRO_USD_PER_USD,
            effective_symmetric_hunters_n=3,
            domain_qualification_prob=Fraction(1, 5),
        )
        self.assertEqual(carveout["decision"], "PURSUE")
        self.assertGreater(carveout["expected_net_surplus_micro_usd"], 0)

        zcg = evaluate_allpay_bounty_gate(
            prize_micro_usd=36_000 * MICRO_USD_PER_USD,
            sunk_poc_cost_micro_usd=350 * MICRO_USD_PER_USD,
            effective_symmetric_hunters_n=1,
            domain_qualification_prob=Fraction(1, 4),
            is_milestone_grant=True,
        )
        self.assertEqual(zcg["decision"], "PURSUE")
        self.assertEqual(zcg["expected_net_surplus_usd"], "8650.0000 USD")

    def test_06_wald_sprt_sunset_cutover_and_healthy_accept(self) -> None:
        sunset = run_wald_sprt_sunset_detector([1, 1, 0, 1, 1, 0, 0])
        self.assertEqual(sunset["decision"], "CUTOVER_SUNSET_DRIFT")
        self.assertLessEqual(sunset["samples_evaluated"], 5)
        self.assertGreaterEqual(sunset["log_likelihood_ratio"], sunset["upper_boundary_a"])

        healthy = run_wald_sprt_sunset_detector([0] * 20)
        self.assertEqual(healthy["decision"], "KEEP_HEALTHY_PRIMARY")
        self.assertLess(healthy["samples_evaluated"], 20)
        self.assertLessEqual(healthy["log_likelihood_ratio"], healthy["lower_boundary_b"])

        neutral = run_wald_sprt_sunset_detector([0, 1])
        self.assertEqual(neutral["decision"], "CONTINUE_PROBING")

    def test_07_empirical_likelihood_convex_hull_and_monotone_bound(self) -> None:
        samples = [12.0, 14.0, 15.0, 18.0, 22.0, 35.0, 64.0, 95.0]
        res95 = compute_empirical_likelihood_upper_bound(samples, chi2_df1_crit=3.841458820694124)
        res99 = compute_empirical_likelihood_upper_bound(samples, chi2_df1_crit=6.6348966010212145)
        self.assertTrue(res95["within_convex_hull"])
        self.assertGreater(res95["el_upper_bound"], res95["sample_mean"])
        self.assertLess(res95["el_upper_bound"], res95["sample_max"])
        self.assertGreater(res99["el_upper_bound"], res95["el_upper_bound"])

        flat = compute_empirical_likelihood_upper_bound([10.0, 10.0, 10.0])
        self.assertEqual(flat["el_upper_bound"], 10.0)

    def test_08_strict_type_and_nan_hygiene(self) -> None:
        with self.assertRaises(TypeError):
            format_micro_usd(True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            compute_empirical_likelihood_upper_bound([1.0, float("nan")])
        with self.assertRaises(ValueError):
            run_wald_sprt_sunset_detector([0, 2])

    def test_09_deterministic_receipt_and_taslak_sql_kural3_hygiene(self) -> None:
        r1 = build_deterministic_konu5_receipt()
        r2 = build_deterministic_konu5_receipt()
        self.assertEqual(r1["receipt_sha256"], r2["receipt_sha256"])
        self.assertEqual(len(r1["receipt_sha256"]), 64)

        gosf = verify_proofgate_gosf_manifest_snapshot()
        self.assertTrue(gosf["stale_governance_pr_blocker_resolved"])
        self.assertEqual(gosf["open_pr_count"], 0)

        sql = render_pcro_5bucket_migration_taslak_sql()
        self.assertIn("TASLAK_ONERI", sql)
        self.assertIn("chk_escrow_conservation_5bucket", sql)
        self.assertNotIn(chr(36), sql)

    def test_10_ast_parse_zero_currency_symbol_and_optional_lean_verify(self) -> None:
        candidates = [
            pathlib.Path(__file__).resolve(),
            _HERE / "pcro_solvency_sprt_allpay_guard.py",
            _HERE.parent / "src" / "drift_watch" / "pcro_solvency_sprt_allpay_guard.py",
            _HERE / "DriftWatchPcroSolvencySprtAllpaySoundness.lean",
            _HERE / "Konu5PcroSolvencySprtAllpaySoundness.lean",
            _HERE.parent / "formal" / "pcro" / "DriftWatchPcroSolvencySprtAllpaySoundness.lean",
        ]
        checked = 0
        lean_target: pathlib.Path | None = None
        for path in candidates:
            if path.is_file():
                checked += 1
                txt = path.read_text(encoding="utf-8")
                self.assertNotIn(chr(36), txt, f"Forbidden currency char in {path}")
                if path.suffix == ".py":
                    ast.parse(txt)
                elif path.suffix == ".lean":
                    lean_target = path
        self.assertGreaterEqual(checked, 2)

        lean_bin = shutil.which("lean") or str(pathlib.Path.home() / ".elan" / "bin" / "lean")
        if lean_target is not None and pathlib.Path(lean_bin).is_file():
            proc = subprocess.run(
                [lean_bin, "--trust=0", "-DwarningAsError=true", str(lean_target)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, msg=proc.stderr or proc.stdout)
            self.assertNotIn("sorryAx", proc.stdout)


if __name__ == "__main__":
    unittest.main()
