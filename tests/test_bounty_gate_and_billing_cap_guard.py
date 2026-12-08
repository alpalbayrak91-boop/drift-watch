# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for bounty_gate_and_billing_cap_guard (SAAT-mahmutmaho31-202612051005)."""

from __future__ import annotations

from pathlib import Path
import sys
import unittest

try:
    from drift_watch.bounty_gate_and_billing_cap_guard import (
        CF_BILLING_BYPASS_CAP_MICRO_USD,
        VERIFIED_DEC2026_BOUNTY_PROGRAMS,
        VERIFIED_DEC2026_SOLO_GRANT_SPECS,
        TrialSlotEscrow,
        bounty_gate_and_billing_cap_gate6_bps,
        compute_cloudflare_scoped_payout_cap_micro_usd,
        evaluate_bounty_program_admission,
        evaluate_curl_concise_human_intake,
        evaluate_solo_refereed_grant_gate,
        run_crn500_bounty_and_grant_gate_ablation,
    )
except ImportError:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src" / "drift_watch"))
    from bounty_gate_and_billing_cap_guard import (  # type: ignore[no-redef]
        CF_BILLING_BYPASS_CAP_MICRO_USD,
        VERIFIED_DEC2026_BOUNTY_PROGRAMS,
        VERIFIED_DEC2026_SOLO_GRANT_SPECS,
        TrialSlotEscrow,
        bounty_gate_and_billing_cap_gate6_bps,
        compute_cloudflare_scoped_payout_cap_micro_usd,
        evaluate_bounty_program_admission,
        evaluate_curl_concise_human_intake,
        evaluate_solo_refereed_grant_gate,
        run_crn500_bounty_and_grant_gate_ablation,
    )


class TestBountyGateAndBillingCapGuard(unittest.TestCase):
    """Verify bounty gates, 250 USD billing cap, solo grant rules, and KURAL-3 hygiene."""

    def test_01_pure_ast_gate6_and_supermodularity(self) -> None:
        code = bounty_gate_and_billing_cap_gate6_bps.__code__
        self.assertEqual(code.co_names, ())
        self.assertEqual(len(code.co_varnames), 6)
        self.assertEqual(
            bounty_gate_and_billing_cap_gate6_bps(True, True, True, True, True, True),
            10_000,
        )
        lhs = bounty_gate_and_billing_cap_gate6_bps(
            True, False, True, False, True, False
        ) + bounty_gate_and_billing_cap_gate6_bps(
            False, True, True, False, True, False
        )
        rhs = bounty_gate_and_billing_cap_gate6_bps(
            True, True, True, False, True, False
        ) + bounty_gate_and_billing_cap_gate6_bps(
            False, False, True, False, True, False
        )
        self.assertLess(lhs, rhs)

    def test_02_paused_bounties_and_cosmos_hard_gate_vs_trial_carveout(self) -> None:
        for dead_id in ("internet_bug_bounty_ibb", "nodejs_core_h1", "curl_h1"):
            dec = evaluate_bounty_program_admission(VERIFIED_DEC2026_BOUNTY_PROGRAMS[dead_id])
            self.assertFalse(dec.admissible, dead_id)
            self.assertEqual(dec.effective_cap_micro_usd, 0)
            self.assertEqual(dec.reason_code, "BLOCKED_BOUNTY_PAUSED_OR_DISCONTINUED")

        cosmos_new = evaluate_bounty_program_admission(
            VERIFIED_DEC2026_BOUNTY_PROGRAMS["cosmos_network_h1"],
            account_reputation=0,
            account_signal_centi=0,
            account_age_days=30,
        )
        self.assertFalse(cosmos_new.admissible)
        self.assertEqual(cosmos_new.reason_code, "BLOCKED_HARD_REPUTATION_SIGNAL_AGE_GATE")

        cf_trial_ok = evaluate_bounty_program_admission(
            VERIFIED_DEC2026_BOUNTY_PROGRAMS["cloudflare_tier2_oss"],
            account_reputation=0,
            account_signal_centi=0,
            account_age_days=0,
            trial_slots_remaining=1,
            poc_quality_bps=9_200,
            severity_index=3,
        )
        self.assertTrue(cf_trial_ok.admissible)
        self.assertTrue(cf_trial_ok.uses_trial_slot)
        self.assertEqual(cf_trial_ok.effective_cap_micro_usd, 3_500_000_000)

        cf_low_q = evaluate_bounty_program_admission(
            VERIFIED_DEC2026_BOUNTY_PROGRAMS["cloudflare_tier2_oss"],
            trial_slots_remaining=1,
            poc_quality_bps=7_000,
        )
        self.assertFalse(cf_low_q.admissible)
        self.assertEqual(cf_low_q.reason_code, "BLOCKED_TRIAL_SLOT_PROTECTED_LOW_RIGOR_POC")

    def test_03_cloudflare_250_usd_billing_bypass_cap_vs_mcp_and_oss(self) -> None:
        capped = compute_cloudflare_scoped_payout_cap_micro_usd(
            active_monetary_bounty=True,
            scope_class="tier1_mcp_or_prod",
            severity_index=3,
            is_billing_or_plan_bypass=True,
            security_boundary_crossed=False,
        )
        self.assertEqual(capped, CF_BILLING_BYPASS_CAP_MICRO_USD)
        self.assertEqual(capped, 250_000_000)

        mcp_crit = compute_cloudflare_scoped_payout_cap_micro_usd(
            active_monetary_bounty=True,
            scope_class="tier1_mcp_or_prod",
            severity_index=3,
            is_billing_or_plan_bypass=False,
            security_boundary_crossed=True,
        )
        self.assertEqual(mcp_crit, 10_000_000_000)

        dec_bill = evaluate_bounty_program_admission(
            VERIFIED_DEC2026_BOUNTY_PROGRAMS["cloudflare_tier1_mcp_agent"],
            trial_slots_remaining=1,
            poc_quality_bps=9_400,
            severity_index=3,
            is_billing_or_plan_bypass=True,
            security_boundary_crossed=False,
        )
        self.assertFalse(dec_bill.admissible)
        self.assertEqual(dec_bill.overestimate_avoided_micro_usd, 9_750_000_000)
        self.assertEqual(dec_bill.reason_code, "BLOCKED_TRIAL_SLOT_PROTECTED_250USD_BILLING_CAP")

    def test_04_curl_concise_human_intake_and_trial_escrow(self) -> None:
        ok, code = evaluate_curl_concise_human_intake(
            ai_assisted=False, prose_sentences=5, poc_lines=22
        )
        self.assertTrue(ok)
        self.assertEqual(code, "OK_CURL_NON_MONETARY_CONCISE_INTAKE")

        bad_ai, _ = evaluate_curl_concise_human_intake(
            ai_assisted=True, prose_sentences=4, poc_lines=10
        )
        self.assertFalse(bad_ai)
        bad_len, _ = evaluate_curl_concise_human_intake(
            ai_assisted=False, prose_sentences=7, poc_lines=10
        )
        self.assertFalse(bad_len)

        esc = TrialSlotEscrow(total_slots=2)
        self.assertTrue(esc.reserve("sub-1", 1))
        self.assertTrue(esc.check_invariant())
        refunded = esc.settle("sub-1", triaged_valid=True)
        self.assertEqual(refunded, 1)
        self.assertEqual(esc.remaining, 2)
        self.assertTrue(esc.check_invariant())

    def test_05_solo_grant_gate_and_icassp_announcement_trap(self) -> None:
        clr = evaluate_solo_refereed_grant_gate(
            VERIFIED_DEC2026_SOLO_GRANT_SPECS["clr_fund_rolling_2027"]
        )
        self.assertTrue(clr.admissible)
        self.assertEqual(clr.individual_overhead_micro_usd, 0)
        self.assertGreater(clr.net_expected_micro_usd, 0)

        icassp = evaluate_solo_refereed_grant_gate(
            VERIFIED_DEC2026_SOLO_GRANT_SPECS["icassp2027_gc4_audio"]
        )
        self.assertFalse(icassp.admissible)
        self.assertTrue(icassp.in_announcement_trap_window)
        self.assertEqual(icassp.reason_code, "BLOCKED_CLOSED_SUBMISSION_ANNOUNCEMENT_TRAP")

        for blocked_id, expected_reason in (
            ("microsoft_aiei_cohort4", "BLOCKED_INSTITUTION_OR_ENTITY_REQUIRED"),
            ("allianz_movenow_2026", "BLOCKED_COUNTRY_WHITELIST_EXCLUDES_TR"),
            ("biswas_fast_grants_2026", "BLOCKED_INSTITUTION_OR_ENTITY_REQUIRED"),
            ("sardine_ai_fellowship_2026", "BLOCKED_INSTITUTION_OR_ENTITY_REQUIRED"),
        ):
            dec = evaluate_solo_refereed_grant_gate(VERIFIED_DEC2026_SOLO_GRANT_SPECS[blocked_id])
            self.assertFalse(dec.admissible, blocked_id)
            self.assertEqual(dec.reason_code, expected_reason)

    def test_06_crn500_ablation_and_zero_ascii36_compliance(self) -> None:
        rep = run_crn500_bounty_and_grant_gate_ablation(num_seeds=500)
        self.assertEqual(rep["guarded_dead_or_ineligible_hits"], 0)
        self.assertEqual(rep["guarded_trial_slots_burned_on_capped_or_weak"], 0)
        self.assertGreater(rep["naive_dead_or_ineligible_hits"], 200)
        self.assertGreater(rep["net_gain_micro_usd"], 0)

        repo_root = Path(__file__).resolve().parents[1]
        targets = [
            Path(__file__).resolve(),
            repo_root / "src" / "drift_watch" / "bounty_gate_and_billing_cap_guard.py",
            repo_root / "formal" / "DriftWatchBountyGateAndBillingCapSoundness.lean",
        ]
        for p in targets:
            if p.is_file():
                self.assertNotIn(chr(36), p.read_text(encoding="utf-8"), str(p))


if __name__ == "__main__":
    unittest.main()
