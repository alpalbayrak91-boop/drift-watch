# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for Anthropic CVP Dec 15 WIF Cutoff, Mythos/Fable Trunk Reservation,
Renewal-Reward ETag-less / Telemetry TTL Guard, and Cyber/AI-Safety CSV Gate."""

from __future__ import annotations

import unittest

from drift_watch.cvp_dec15_mythos_cyber_grant_guard import (
    ANTHROPIC_CVP_DEC15_WIF_CUTOFF_EPOCH_UTC,
    CsvGrantProposalSpec,
    OPENALEX_IS_GUNDEM_08_5_PAIRS_20261205,
    audit_cyber_grant_costly_state_verification,
    build_default_dec2026_cyber_safety_portfolio,
    compute_renewal_reward_tau_star_sec,
    cvp_dec15_cyber_grant_gate6_bps,
    evaluate_cvp_dec15_and_daybreak_auth_guard,
    evaluate_mythos_fable_trunk_reservation,
    evaluate_renewal_reward_etagless_ttl_guard,
    is_live_quota_telemetry_path,
    rank_cyber_safety_grant_scoring_auction,
    run_crn500_cvp_mythos_trunk_ablation,
    step_shiryaev_roberts_auth_drift,
    verify_cvp_dec15_guard_ast_and_kural3,
    verify_disjoint_openalex_pairs,
)


class TestCvpDec15MythosCyberGrantGuard(unittest.TestCase):
    def test_openalex_5_pairs_span_10_mutually_disjoint_subfields(self) -> None:
        summary = verify_disjoint_openalex_pairs()
        self.assertEqual(summary["pair_count"], 5)
        self.assertEqual(summary["total_subfields"], 10)
        self.assertEqual(summary["unique_subfields"], 10)
        self.assertTrue(summary["mutually_disjoint"])
        self.assertEqual(summary["min_ratio_x100"], 8200)    # 82.00x
        self.assertEqual(summary["max_ratio_x100"], 27500)   # 275.00x
        self.assertEqual(summary["mean_ratio_x100"], 15610)  # 156.10x
        self.assertEqual(len(OPENALEX_IS_GUNDEM_08_5_PAIRS_20261205), 5)

    def test_operator1_csv_blocks_alpha_omega_72pct_llm_solo_and_closed_portals(self) -> None:
        ao_bad = CsvGrantProposalSpec(
            program_id="OPENSSF_ALPHA_OMEGA",
            gross_award_usd_cents=7_500_000,
            is_cash_liquid=True,
            prep_hours=20,
            is_human_authored=False,
            stipend_share_bps=7_200,
            fiscal_host_confirmed=False,
            human_maintainers=1,
            downstream_dependents=0,
        )
        res_bad = audit_cyber_grant_costly_state_verification(ao_bad)
        self.assertFalse(res_bad.admitted)
        self.assertEqual(len(res_bad.reasons), 4)

        ao_good = CsvGrantProposalSpec(
            program_id="OPENSSF_ALPHA_OMEGA",
            gross_award_usd_cents=2_400_000,
            is_cash_liquid=True,
            prep_hours=12,
            is_human_authored=True,
            stipend_share_bps=4_000,
            fiscal_host_confirmed=True,
            human_maintainers=2,
            downstream_dependents=15,
        )
        res_good = audit_cyber_grant_costly_state_verification(ao_good)
        self.assertTrue(res_good.admitted)

        gtr_closed = CsvGrantProposalSpec(
            program_id="GTR_AI_SAFETY_FUND",
            gross_award_usd_cents=5_000_000,
            is_cash_liquid=True,
            prep_hours=10,
            portal_accepting_submissions=False,
        )
        res_gtr = audit_cyber_grant_costly_state_verification(gtr_closed)
        self.assertFalse(res_gtr.admitted)
        self.assertEqual(res_gtr.disposition, "WATCH_WARM_INTRO_OR_NEXT_WINDOW")

    def test_operator1_csv_blocks_schmidt_mercor_falcon_and_oss_scanner_traps(self) -> None:
        for spec, expected_reason in (
            (
                CsvGrantProposalSpec("ANTHROPIC_OSS_SCANNER", 0, False, 3, repo_age_days=20),
                "OSS_SCANNER_BRAND_NEW_PROJECTS_DO_NOT_QUALIFY",
            ),
            (
                CsvGrantProposalSpec("ANTHROPIC_CLAUDE_FOR_OSS", 120_000, False, 2, downstream_dependents=0),
                "CLAUDE_FOR_OSS_MAINTAINER_THRESHOLDS_UNMET",
            ),
            (
                CsvGrantProposalSpec("SCHMIDT_FIR_2027", 21_000_000, True, 20, has_recent_phd=False),
                "SCHMIDT_FIR_REQUIRES_RECENT_PHD",
            ),
            (
                CsvGrantProposalSpec("MERCOR_AI_SAFETY_FUND", 10_000_000, True, 10, applicant_country="TR"),
                "MERCOR_REQUIRES_US_OR_UK_LOCATION",
            ),
            (
                CsvGrantProposalSpec("MANIFUND_FALCON_FUND", 5_000_000, True, 8, is_animal_welfare_scope=False),
                "FALCON_REQUIRES_ANIMAL_WELFARE_SCOPE",
            ),
        ):
            dec = audit_cyber_grant_costly_state_verification(spec)
            self.assertFalse(dec.admitted)
            self.assertIn(expected_reason, dec.reasons)

    def test_operator2_renewal_reward_bypasses_telemetry_and_heals_etagless_bleed(self) -> None:
        self.assertTrue(is_live_quota_telemetry_path("/rate-limit"))
        self.assertFalse(is_live_quota_telemetry_path("/works?search=shiryaev"))

        tel = evaluate_renewal_reward_etagless_ttl_guard(
            "openalex", "/rate-limit", cc_max_age_sec=300
        )
        self.assertEqual(tel.effective_ttl_sec, 0)
        self.assertTrue(tel.is_telemetry_bypass)

        no_store = evaluate_renewal_reward_etagless_ttl_guard(
            "arxiv", "/api/query?id_list=2401.00001", no_store=True
        )
        self.assertEqual(no_store.effective_ttl_sec, 0)

        arxiv_etagless = evaluate_renewal_reward_etagless_ttl_guard(
            "arxiv",
            "/api/query?id_list=2401.00001",
            must_revalidate=True,
            has_etag=False,
            has_last_modified=False,
            poll_cost_micro_usd=200,
            drift_rate_per_hr_bps=100,
            stale_penalty_micro_usd=500,
            min_floor_sec=60,
            cap_sec=900,
        )
        self.assertTrue(arxiv_etagless.used_renewal_floor)
        self.assertGreaterEqual(arxiv_etagless.effective_ttl_sec, 60)
        self.assertLessEqual(arxiv_etagless.effective_ttl_sec, 900)

        # When an ETag validator IS present and must-revalidate is set, local TTL stays 0 to trigger 304
        cond_304 = evaluate_renewal_reward_etagless_ttl_guard(
            "github", "/repos/a/b", must_revalidate=True, has_etag=True
        )
        self.assertEqual(cond_304.effective_ttl_sec, 0)
        self.assertFalse(cond_304.used_renewal_floor)

        tau = compute_renewal_reward_tau_star_sec(100, 200, 500, min_floor_sec=45, max_cap_sec=1800)
        self.assertGreaterEqual(tau, 45)
        self.assertLessEqual(tau, 1800)

    def test_operator3_cvp_dec15_wif_cutoff_seat_admin_cap_zdr_and_daybreak_bedrock(self) -> None:
        # Pre-Dec-15 Defense Access allows <= 7d key
        pre_ok = evaluate_cvp_dec15_and_daybreak_auth_guard(
            tier="DEFENSE_ACCESS",
            plan_tier="ULTRA",
            applicant_type="INDIVIDUAL",
            now_epoch_utc=ANTHROPIC_CVP_DEC15_WIF_CUTOFF_EPOCH_UTC - 1,
            uses_workload_identity_federation=False,
            api_keys_disabled=False,
            phishing_resistant_mfa=False,
            short_lived_key_ttl_sec=604_800,
        )
        self.assertTrue(pre_ok.allowed)

        # Post-Dec-15 Defense Access blocks short-lived keys and requires WIF + MFA + keys disabled
        post_block = evaluate_cvp_dec15_and_daybreak_auth_guard(
            tier="DEFENSE_ACCESS",
            plan_tier="ULTRA",
            applicant_type="INDIVIDUAL",
            now_epoch_utc=ANTHROPIC_CVP_DEC15_WIF_CUTOFF_EPOCH_UTC,
            uses_workload_identity_federation=False,
            api_keys_disabled=False,
            phishing_resistant_mfa=True,
            short_lived_key_ttl_sec=3_600,
        )
        self.assertFalse(post_block.allowed)
        self.assertEqual(post_block.reason, "BLOCKED_CVP_DEC15_REQUIRES_WIF_MFA_AND_API_KEYS_DISABLED")

        # Free plan, default workspace, individual Red Team, seat+admin overflow, and ZDR conflict all block
        self.assertFalse(evaluate_cvp_dec15_and_daybreak_auth_guard(plan_tier="FREE").allowed)
        self.assertFalse(evaluate_cvp_dec15_and_daybreak_auth_guard(is_default_workspace=True).allowed)
        self.assertFalse(
            evaluate_cvp_dec15_and_daybreak_auth_guard(tier="RED_TEAM", applicant_type="INDIVIDUAL").allowed
        )
        self.assertFalse(
            evaluate_cvp_dec15_and_daybreak_auth_guard(
                tier="SPECIALIZED", applicant_type="ORGANIZATION", active_seats=22, org_admin_count=4
            ).allowed
        )
        self.assertFalse(
            evaluate_cvp_dec15_and_daybreak_auth_guard(requires_zdr=True, has_fable_mythos_zdr_exemption=False).allowed
        )

        # Daybreak Bedrock Ohio pinned vs floating alias
        db_ok = evaluate_cvp_dec15_and_daybreak_auth_guard(
            provider="openai_daybreak_bedrock",
            bedrock_region="us-east-2",
            bedrock_model_id="openai.gpt-daybreak-blue-5.6-sol",
        )
        self.assertTrue(db_ok.allowed)
        db_bad = evaluate_cvp_dec15_and_daybreak_auth_guard(
            provider="openai_daybreak_bedrock",
            bedrock_region="us-east-2",
            bedrock_model_id="gpt-daybreak-blue-latest",
        )
        self.assertFalse(db_bad.allowed)

    def test_operator3_shiryaev_roberts_sequential_detector(self) -> None:
        r1, alarm1 = step_shiryaev_roberts_auth_drift(0, 25_000, threshold_bps=80_000)
        self.assertEqual(r1, 25_000)
        self.assertFalse(alarm1)
        r2, alarm2 = step_shiryaev_roberts_auth_drift(r1, 25_000, threshold_bps=80_000)
        self.assertEqual(r2, 87_500)
        self.assertTrue(alarm2)

    def test_operator4_mythos_fable_50pct_coupled_subcap_and_pro_cliff(self) -> None:
        # Pro plan: Mythos has 0% subscription pool
        pro_mythos = evaluate_mythos_fable_trunk_reservation(
            plan_tier="PRO",
            model_id="claude-mythos-5.2",
            priority_class="P1",
            used_mythos_fable_units=0,
            used_regular_total_units=0,
            request_units=10,
            weekly_total_limit_units=500,
            trunk_reserve_units=50,
            usage_credits_enabled=True,
            zero_overage_lock=True,
        )
        self.assertFalse(pro_mythos.admitted)
        self.assertEqual(pro_mythos.overage_micro_usd, 0)

        # Ultra plan: 1000 total -> 500 Mythos/Fable subcap; 100 trunk reserve blocks P2 at 405 but admits P1
        p2_blocked = evaluate_mythos_fable_trunk_reservation(
            plan_tier="ULTRA",
            model_id="claude-opus-5.5",
            priority_class="P2",
            used_mythos_fable_units=395,
            used_regular_total_units=500,
            request_units=10,
            weekly_total_limit_units=1_000,
            trunk_reserve_units=100,
            zero_overage_lock=True,
        )
        self.assertFalse(p2_blocked.admitted)
        self.assertEqual(p2_blocked.reason, "BLOCKED_TRUNK_RESERVATION_PROTECTING_P1")

        p1_admitted = evaluate_mythos_fable_trunk_reservation(
            plan_tier="ULTRA",
            model_id="claude-mythos-5.2",
            priority_class="P1",
            used_mythos_fable_units=395,
            used_regular_total_units=500,
            request_units=50,
            weekly_total_limit_units=1_000,
            trunk_reserve_units=100,
            zero_overage_lock=True,
        )
        self.assertTrue(p1_admitted.admitted)
        self.assertEqual(p1_admitted.new_used_mythos_fable, 445)
        self.assertEqual(p1_admitted.new_used_regular_total, 550)
        self.assertEqual(p1_admitted.overage_micro_usd, 0)

    def test_operator5_scoring_auction_crn500_and_pure_ast_gate6(self) -> None:
        ranked = rank_cyber_safety_grant_scoring_auction(build_default_dec2026_cyber_safety_portfolio())
        admitted_ids = [r.program_id for r in ranked if r.admitted]
        self.assertEqual(
            admitted_ids,
            [
                "ZCASH_COMMUNITY_GRANTS",
                "GITHUB_SECURE_OPEN_SOURCE_FUND",
                "ANTHROPIC_AI_FOR_SCIENCE",
                "MANIFUND_SUNLIGHT_REGRANTING",
            ],
        )
        self.assertEqual(ranked[0].score_points, 3_540_000)
        self.assertEqual(ranked[1].score_points, 1_962_500)
        self.assertEqual(ranked[2].score_points, 1_955_000)
        self.assertEqual(ranked[3].score_points, 1_455_000)
        for r in ranked[4:]:
            self.assertFalse(r.admitted)
            self.assertEqual(r.score_points, 0)

        ablation = run_crn500_cvp_mythos_trunk_ablation(500)
        self.assertEqual(ablation["guarded_overage_micro_usd"], 0)
        self.assertEqual(ablation["guarded_dec15_auth_401_count"], 0)
        self.assertGreater(ablation["naive_overage_micro_usd"], 0)
        self.assertGreater(ablation["naive_dec15_auth_401_count"], 0)
        self.assertGreater(
            ablation["guarded_zero_cash_p1_completed"],
            ablation["naive_zero_cash_p1_completed"],
        )

        self.assertEqual(cvp_dec15_cyber_grant_gate6_bps(True, True, True, True, True, True), 10_000)
        self.assertEqual(cvp_dec15_cyber_grant_gate6_bps(False, False, False, False, False, False), 0)
        self.assertEqual(cvp_dec15_cyber_grant_gate6_bps(1, True, True, True, True, True), -35_000)
        synergy = (
            cvp_dec15_cyber_grant_gate6_bps(True, False, True, False, True, True)
            + cvp_dec15_cyber_grant_gate6_bps(True, False, True, False, False, False)
            - cvp_dec15_cyber_grant_gate6_bps(True, False, True, False, True, False)
            - cvp_dec15_cyber_grant_gate6_bps(True, False, True, False, False, True)
        )
        self.assertEqual(synergy, 801)

        audit = verify_cvp_dec15_guard_ast_and_kural3()
        self.assertTrue(audit["gate6_pure_ast"])
        self.assertEqual(audit["chr36_count"], 0)

    def test_strict_bool_rejection_on_int_parameters(self) -> None:
        with self.assertRaises(TypeError):
            compute_renewal_reward_tau_star_sec(True, 200, 500)  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            step_shiryaev_roberts_auth_drift(False, 10_000)  # type: ignore[arg-type]


if __name__ == "__main__":
    unittest.main()
