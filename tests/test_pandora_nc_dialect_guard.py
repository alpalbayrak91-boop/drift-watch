# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit and formal parity tests for Drift-Watch `pandora_nc_dialect_guard`."""

from __future__ import annotations

from pathlib import Path
import shutil
import subprocess
import sys
import unittest

_HERE = Path(__file__).resolve().parent
_SRC = _HERE.parent / "src"
if _SRC.is_dir() and str(_SRC) not in sys.path:
    sys.path.insert(0, str(_SRC))

from drift_watch.pandora_nc_dialect_guard import (
    AffineTokenBucket,
    CF_QUEUES_FREE_DAILY_OPS,
    GrantOpportunitySpec,
    OPENALEX_KEYLESS_NAT_DAILY_CREDITS,
    QuadQuotaLimits,
    QuadQuotaWindowState,
    classify_crossref_july2026_pool,
    compute_anthropic_cache_batch_bps,
    compute_cf_queues_standard_ops,
    edmonds_laminar_polymatroid_allocate,
    effective_daily_request_ceiling,
    evaluate_grant_pandora_whittle_gate,
    evaluate_twelve_api_cliff_guard,
    laminar_polymatroid_rank,
    multi_choice_prophet_competitive_factor,
    optimize_zero_credit_route,
    parse_four_dialect_ratelimit,
    ph_right_censored_grant_metrics,
    quad_lock80_admit,
    run_crn500_pandora_nc_dialect_ablation,
    weitzman_pandora_reservation_index,
    zero_429_admission_delay_ms,
)


class PandoraNcDialectGuardTests(unittest.TestCase):
    def test_weitzman_pandora_and_grant_eligibility_gates(self) -> None:
        sigma_standict = weitzman_pandora_reservation_index([10_957.0, 0.0], [0.25, 0.75], 320.0)
        self.assertAlmostEqual(sigma_standict, 9_677.0, places=4)

        now_s = 1_796_356_800  # 2026-12-04T04:00:00Z
        standict = GrantOpportunitySpec(
            opportunity_id="STANDICT-OC4",
            title="StandICT.eu 2029 OC4 LT",
            award_usd=10_957.0,
            win_prob=0.25,
            prep_cost_usd=320.0,
            deadline_epoch_s=now_s + 35 * 86_400,
            source_url="https://standict.eu/open-call/open-call-4",
        )
        catalyst = GrantOpportunitySpec(
            opportunity_id="CATALYST-WP6",
            title="Research Software Catalyst WP-6",
            award_usd=48_400.0,
            win_prob=0.18,
            prep_cost_usd=450.0,
            deadline_epoch_s=now_s + 27 * 86_400,
            source_url="https://researchsoftwarecatalyst.fund/apply/",
        )
        foresight_travel = GrantOpportunitySpec(
            opportunity_id="FORESIGHT-2027",
            title="Foresight Fellowship 2027 (travel/network only)",
            award_usd=0.0,
            win_prob=0.10,
            prep_cost_usd=180.0,
            deadline_epoch_s=now_s + 239 * 86_400,
            is_cash_grant=False,
        )
        dubai_company = GrantOpportunitySpec(
            opportunity_id="DUBAI-AGENTS",
            title="Dubai Chamber Create AI Agents",
            award_usd=50_000.0,
            win_prob=0.10,
            prep_cost_usd=600.0,
            deadline_epoch_s=now_s + 20 * 86_400,
            requires_company=True,
        )
        sta_expired = GrantOpportunitySpec(
            opportunity_id="STA-FELLOWSHIP-2026",
            title="Sovereign Tech Fellowship 2026",
            award_usd=54_785.0,
            win_prob=0.08,
            prep_cost_usd=400.0,
            deadline_epoch_s=now_s - 240 * 86_400,
        )

        ev_standict = evaluate_grant_pandora_whittle_gate(standict, now_epoch_s=now_s)
        ev_catalyst = evaluate_grant_pandora_whittle_gate(catalyst, now_epoch_s=now_s)
        ev_foresight = evaluate_grant_pandora_whittle_gate(foresight_travel, now_epoch_s=now_s)
        ev_dubai = evaluate_grant_pandora_whittle_gate(dubai_company, now_epoch_s=now_s)
        ev_sta = evaluate_grant_pandora_whittle_gate(sta_expired, now_epoch_s=now_s)

        self.assertTrue(ev_standict.admitted)
        self.assertTrue(ev_catalyst.admitted)
        self.assertGreater(ev_catalyst.weibull_urgency_usd, ev_standict.weibull_urgency_usd)
        self.assertFalse(ev_foresight.admitted)
        self.assertEqual(ev_foresight.reason_code, "REJECT_NON_CASH_IN_KIND")
        self.assertFalse(ev_dubai.admitted)
        self.assertLess(ev_dubai.gate_score_usd, 0.0)
        self.assertFalse(ev_sta.admitted)
        self.assertEqual(ev_sta.reason_code, "REJECT_DEADLINE_EXPIRED")

        self.assertAlmostEqual(multi_choice_prophet_competitive_factor(1), 0.5, places=9)
        self.assertAlmostEqual(multi_choice_prophet_competitive_factor(6), 2.0 / 3.0, places=9)

    def test_phase_type_censored_survival_and_residual_days(self) -> None:
        alpha = [1.0, 0.0, 0.0]
        subgen = [
            [-0.10, 0.08, 0.00],
            [0.00, -1.0 / 30.0, 1.0 / 30.0],
            [0.00, 0.00, -1.0 / 20.0],
        ]
        m0 = ph_right_censored_grant_metrics(alpha, subgen, elapsed_days=0.0)
        m25 = ph_right_censored_grant_metrics(alpha, subgen, elapsed_days=25.0)
        self.assertAlmostEqual(m0["survival_prob"], 1.0, places=5)
        self.assertAlmostEqual(m0["expected_remaining_days"], 50.0, places=3)
        self.assertLess(m25["survival_prob"], 1.0)
        self.assertGreater(m25["expected_remaining_days"], 20.0)

    def test_quad_network_calculus_and_min_plus_admission_delay(self) -> None:
        self.assertEqual(effective_daily_request_ceiling(1_000, 500_000, 2_000), 250)
        lim = QuadQuotaLimits(rpm_limit=60, tpm_limit=6_000, rpd_limit=1_000, tpd_limit=500_000)
        st = QuadQuotaWindowState(rpm_used=10, tpm_used=2_800, rpd_used=199, tpd_used=398_000)
        self.assertTrue(quad_lock80_admit(st, lim, 1, 2_000))
        st.tpd_used = 399_000
        self.assertFalse(quad_lock80_admit(st, lim, 1, 2_000))

        buckets = [
            AffineTokenBucket("rpm", sigma_burst=30.0, rho_per_sec=0.5, tokens_avail=0.0, last_ts_sec=10.0, is_token_dim=False),
            AffineTokenBucket("tpm", sigma_burst=6000.0, rho_per_sec=100.0, tokens_avail=500.0, last_ts_sec=10.0, is_token_dim=True),
        ]
        delay_ms = zero_429_admission_delay_ms(10.0, 1_500, buckets, jitter_sec=0.05)
        self.assertEqual(delay_ms, 10_000)

    def test_edmonds_laminar_polymatroid_allocator(self) -> None:
        tree = {
            "cap": 12.0,
            "children": [
                {"cap": 8.0, "children": [{"leaf": 0, "cap": 6.0}, {"leaf": 1, "cap": 6.0}]},
                {"cap": 7.0, "children": [{"leaf": 2, "cap": 5.0}, {"leaf": 3, "cap": 5.0}]},
            ],
        }
        weights = [10.0, 7.0, 9.0, 4.0]
        rates = edmonds_laminar_polymatroid_allocate(weights, tree)
        self.assertEqual(rates, [6.0, 1.0, 5.0, 0.0])
        self.assertAlmostEqual(sum(rates), laminar_polymatroid_rank(tree, frozenset({0, 1, 2, 3})), places=6)

    def test_four_dialect_parsers_and_twelve_api_cliffs(self) -> None:
        now_s = 1_796_356_800.0  # 2026-12-04T04:00:00Z
        zen = parse_four_dialect_ratelimit(
            "zenodo",
            {"X-RateLimit-Limit": "100", "X-RateLimit-Remaining": "94", "X-RateLimit-Reset": "1796356845", "Retry-After": "3600"},
            now_epoch_sec=now_s,
            http_status=200,
        )
        self.assertEqual(zen.dialect, "UNIX_EPOCH_SEC")
        self.assertAlmostEqual(zen.reset_delta_sec or 0.0, 45.0, places=3)

        hf = parse_four_dialect_ratelimit(
            "hf_hub",
            {"RateLimit": '"api";r=998;t=219', "RateLimit-Policy": '"fixed window";"api";q=1000;w=300'},
            now_epoch_sec=now_s,
        )
        self.assertEqual((hf.dialect, hf.bucket, hf.limit, hf.remaining, hf.reset_delta_sec), ("DELTA_SEC_IETF_DRAFT09", "api", 1000, 998, 219.0))

        cr = parse_four_dialect_ratelimit(
            "crossref",
            {"x-rate-limit-limit": "3", "x-rate-limit-interval": "1s", "x-concurrency-limit": "3", "x-rate-limit-type": "polite-array"},
            now_epoch_sec=now_s,
        )
        self.assertEqual((cr.dialect, cr.limit, cr.reset_delta_sec, cr.concurrency_limit), ("UNIT_SUFFIX_INTERVAL", 3, 1.0, 3))
        self.assertEqual(classify_crossref_july2026_pool("/works/10.1109/18.61109", has_mailto=True), ("polite-single", 10, 3))
        self.assertEqual(classify_crossref_july2026_pool("/works?query=network+calculus", has_mailto=True), ("polite-array", 3, 3))
        self.assertEqual(classify_crossref_july2026_pool("/works?query=network+calculus", has_mailto=False), ("public-array", 1, 1))

        ant = parse_four_dialect_ratelimit(
            "anthropic",
            {"anthropic-ratelimit-requests-limit": "1000", "anthropic-ratelimit-requests-remaining": "980", "anthropic-ratelimit-requests-reset": "2026-12-04T04:01:30Z"},
            now_epoch_sec=now_s,
        )
        self.assertEqual(ant.dialect, "RFC3339_ISO_UTC")
        self.assertAlmostEqual(ant.reset_delta_sec or 0.0, 90.0, places=2)
        self.assertEqual(compute_anthropic_cache_batch_bps(op_kind="write_1h", is_batch=True), 10_000)
        self.assertEqual(compute_anthropic_cache_batch_bps(op_kind="read_55", is_batch=True), 250)
        self.assertFalse(evaluate_twelve_api_cliff_guard("anthropic", cache_ttl_sequence=["5m", "1h"])["allowed"])
        self.assertEqual(
            evaluate_twelve_api_cliff_guard("anthropic", http_status=400, response_body_snippet="Your organization has reached its spend limit")["action"],
            "SPEND_LIMIT_HTTP_400_HALT",
        )

        self.assertEqual(OPENALEX_KEYLESS_NAT_DAILY_CREDITS, 1_000)
        oa_path, oa_cr, _ = optimize_zero_credit_route("openalex", "/works?filter=doi:10.1109/18.61109&select=id,doi")
        self.assertEqual((oa_path, oa_cr), ("/works/https://doi.org/10.1109/18.61109?select=id,doi", 0))
        self.assertFalse(evaluate_twelve_api_cliff_guard("semanticscholar", request_headers={"X-API-Key": "k"})["allowed"])
        self.assertTrue(evaluate_twelve_api_cliff_guard("semanticscholar", request_headers={"x-api-key": "k"})["allowed"])
        self.assertFalse(evaluate_twelve_api_cliff_guard("europepmc", http_status=200, response_body_snippet='{"version":"6.9"}')["allowed"])
        self.assertFalse(evaluate_twelve_api_cliff_guard("cohere", model_name="command-a-reasoning", has_enterprise_approval=False)["allowed"])
        self.assertEqual(evaluate_twelve_api_cliff_guard("github", http_status=304)["primary_unit_cost"], 0)
        self.assertEqual(evaluate_twelve_api_cliff_guard("hf_hub", http_status=304)["primary_unit_cost"], 1)

        q_std = compute_cf_queues_standard_ops(10_000, retries=0, dlq_write=False)
        q_dlq = compute_cf_queues_standard_ops(10_000, retries=3, dlq_write=True)
        self.assertEqual((q_std["ops_per_message"], q_std["daily_message_ceiling"]), (3, CF_QUEUES_FREE_DAILY_OPS // 3))
        self.assertEqual(q_dlq["ops_per_message"], 8)

    def test_crn500_ablation_and_kural3_hygiene(self) -> None:
        rep = run_crn500_pandora_nc_dialect_ablation(num_seeds=500)
        self.assertEqual(rep["guarded_http_429_total"], 0)
        self.assertEqual(rep["guarded_http_402_403_total"], 0)
        self.assertGreater(rep["naive_http_429_total"], 1_000)
        self.assertEqual(rep["http_429_reduction_pct"], 100.0)
        self.assertEqual(len(rep["receipt_sha256"]), 64)

        for candidate in (
            _HERE / "test_pandora_nc_dialect_guard.py",
            _SRC / "drift_watch" / "pandora_nc_dialect_guard.py",
            _HERE.parent / "formal" / "DriftWatchPandoraNcDialectSoundness.lean",
        ):
            if candidate.is_file():
                self.assertNotIn(chr(36), candidate.read_text(encoding="utf-8"))

    def test_formal_lean4_soundness_if_available(self) -> None:
        lean_file = _HERE.parent / "formal" / "DriftWatchPandoraNcDialectSoundness.lean"
        lean_bin = shutil.which("lean") or str(Path.home() / ".elan" / "bin" / "lean")
        if not lean_file.is_file() or not Path(lean_bin).is_file():
            self.skipTest("Lean 4 toolchain or formal file not in current runtime")
        proc = subprocess.run(
            [lean_bin, "--trust=0", "-DwarningAsError=true", str(lean_file)],
            capture_output=True,
            text=True,
            timeout=120,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        self.assertNotIn("sorryAx", proc.stdout)


if __name__ == "__main__":
    unittest.main()
