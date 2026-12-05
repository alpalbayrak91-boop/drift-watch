# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit & 10,000-case property tests for `cmrp_forge_modal_openalex_guard.py`."""

from __future__ import annotations

import random
import sys
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

try:
    from drift_watch import cmrp_forge_modal_openalex_guard as mod
except ImportError:
    import cmrp_forge_modal_openalex_guard as mod  # noqa: E402


class TestCmrpForgeModalOpenAlexGuard(unittest.TestCase):
    def test_01_10000_randomized_invariants_match_lean_theorems(self) -> None:
        rng = random.Random(20261205)
        for _ in range(10_000):
            cfg = mod.QuotaConfig(
                q_inv=rng.randint(10, 200),
                q_cpu=rng.randint(50, 2_000),
                q_sub=rng.randint(20, 500),
                s_max=50,
                window_ms=60_000,
            )
            pol_bg = mod.ClassPolicy.background(
                tau_bps=rng.randint(5_000, 9_500),
                delta_bps=rng.randint(200, 2_000),
            )
            pol_crit = mod.ClassPolicy.critical()
            occ_inv = rng.randint(0, cfg.q_inv)
            occ_cpu = rng.randint(0, cfg.q_cpu)
            occ_sub = rng.randint(0, cfg.q_sub)
            r_inv = rng.randint(0, occ_inv)
            r_cpu = rng.randint(0, occ_cpu)
            r_sub = rng.randint(0, occ_sub)
            st = mod.GuardState(
                committed=mod.ResourceVec(occ_inv - r_inv, occ_cpu - r_cpu, occ_sub - r_sub),
                reserved=mod.ResourceVec(r_inv, r_cpu, r_sub),
                t_rem_ms=rng.randint(1, 60_000),
                circuit_closed=True,
                cooldown_rem_ms=0,
            )
            req = mod.ResourceVec(
                inv=rng.randint(0, 15),
                cpu=rng.randint(0, 120),
                sub=rng.randint(0, 65),
            )
            adm_bg = mod.check_admission(cfg, pol_bg, st, req)
            adm_crit = mod.check_admission(cfg, pol_crit, st, req)

            # Thm 1: Zero overage
            if adm_bg or adm_crit:
                self.assertLessEqual(occ_inv + req.inv, cfg.q_inv)
                self.assertLessEqual(occ_cpu + req.cpu, cfg.q_cpu)
                self.assertLessEqual(occ_sub + req.sub, cfg.q_sub)
                self.assertLessEqual(req.sub, cfg.s_max)

            # Thm 2: Subrequest cliff > 50 strictly rejected
            if req.sub > cfg.s_max:
                self.assertFalse(adm_bg)
                self.assertFalse(adm_crit)

            # Thm 4: EMSR dominance (bg admitted -> crit admitted)
            if adm_bg:
                self.assertTrue(adm_crit)

            # Thm 7 & Thm 9: Two-phase conservation & ETag 304 zero deduction
            if adm_bg:
                ok, st_res = mod.reserve_quota(cfg, pol_bg, st, req)
                self.assertTrue(ok)
                st_304 = mod.settle_http_response(st_res, 304, True, req, req)
                self.assertEqual(st_304, st)
                actual = mod.ResourceVec(req.inv // 2, req.cpu // 2, req.sub // 2)
                st_com = mod.commit_reservation(st_res, req, actual)
                free_com = st_com.free_quota(cfg)
                occ_com = st_com.occupied()
                self.assertEqual(occ_com.inv + free_com.inv, cfg.q_inv)
                self.assertEqual(occ_com.cpu + free_com.cpu, cfg.q_cpu)
                self.assertEqual(occ_com.sub + free_com.sub, cfg.q_sub)

    def test_02_fail_closed_http_429_402_403_410_and_window_reset(self) -> None:
        cfg = mod.QuotaConfig(100, 1000, 500, s_max=50, window_ms=60_000)
        pol = mod.ClassPolicy.critical()
        st = mod.GuardState.initial(cfg)
        req = mod.ResourceVec(1, 5, 5)
        for code in (429, 402, 403, 410):
            st_err = mod.on_http_error(st, code, 10_000)
            self.assertFalse(mod.check_admission(cfg, pol, st_err, req))
            st_rec = mod.reset_window(cfg)
            self.assertTrue(mod.check_admission(cfg, pol, st_rec, req))

    def test_03_atlassian_forge_predunning_and_jan5_rovo_cutoff(self) -> None:
        ok = mod.evaluate_atlassian_forge_zero_cash_guard(
            memory_mib=256,
            duration_sec=5.0,
            used_gb_sec=10_000.0,
            used_kvs_write_gb=0.01,
            used_logs_gb=0.1,
            outbound_fetch_count=10,
            is_rovo_action=True,
            uses_forge_llm=False,
            uses_forge_containers=False,
            has_app_rovo_metadata=True,
            date_iso="2027-01-05",
        )
        self.assertTrue(ok["admitted"])

        blocked = mod.evaluate_atlassian_forge_zero_cash_guard(
            memory_mib=512,
            duration_sec=60.0,
            used_gb_sec=170_000.0,
            used_kvs_write_gb=0.09,
            used_logs_gb=0.9,
            outbound_fetch_count=120,
            is_rovo_action=True,
            uses_forge_llm=True,
            uses_forge_containers=True,
            has_app_rovo_metadata=False,
            date_iso="2027-01-05",
        )
        self.assertFalse(blocked["admitted"])
        self.assertIn("FORGE_LLM_ZERO_FREE_QUOTA_BLOCKED", blocked["reasons"])
        self.assertIn("MISSING_APP_ROVO_MANIFEST_METADATA_POST_2027_01_05", blocked["reasons"])

    def test_04_modal_cloudflare_github_and_openalex_cliffs(self) -> None:
        m_block = mod.evaluate_serverless_dec2026_cliffs("modal", uses_modal_model_api=True)
        self.assertFalse(m_block["admitted_zero_cash"])

        m_sbx = mod.evaluate_serverless_dec2026_cliffs("modal", is_modal_sandbox_or_non_preemptible=True)
        self.assertTrue(m_sbx["admitted_zero_cash"])
        self.assertEqual(m_sbx["effective_cpu_multiplier"], 3)

        cf_unbatched = mod.evaluate_serverless_dec2026_cliffs(
            "cloudflare_workers_free",
            cf_d1_individual_queries=45,
            cf_use_d1_batch=False,
            cf_external_fetches=10,
        )
        self.assertFalse(cf_unbatched["admitted_zero_cash"])

        cf_batched = mod.evaluate_serverless_dec2026_cliffs(
            "cloudflare_workers_free",
            cf_d1_individual_queries=45,
            cf_use_d1_batch=True,
            cf_external_fetches=10,
            cf_queue_messages_per_day=3_333,
        )
        self.assertTrue(cf_batched["admitted_zero_cash"])

        gh_slim = mod.evaluate_serverless_dec2026_cliffs(
            "github_actions_private_free",
            gh_private_runner_sku="actions_linux_slim",
            gh_minutes_requested=5_500,
        )
        self.assertTrue(gh_slim["admitted_zero_cash"])
        self.assertEqual(gh_slim["max_included_minutes"], 6_000)

        oa = mod.plan_openalex_credit_budget(40, has_free_api_key=False)
        self.assertFalse(oa["fits_daily_cap_naive"])       # 1200 > 1000 keyless cap
        self.assertTrue(oa["fits_daily_cap_optimized"])    # 40 <= 1000 keyless cap
        self.assertEqual(oa["credits_saved_vs_naive_search"], 1_160)

    def test_05_crn500_and_meko_pilot_and_zero_ascii36(self) -> None:
        receipt = mod.build_konu5_saat2335_receipt()
        self.assertEqual(receipt["crn_500_polymatroid"]["cmrp_subreq_cliff_faults"], 0)
        self.assertGreater(receipt["crn_500_polymatroid"]["naive_subreq_cliff_faults"], 500)
        self.assertGreater(receipt["crn_500_polymatroid"]["crit_starvation_reduction_pct"], 70.0)
        self.assertGreater(receipt["meko_contextcon_36_ticket_pilot"]["token_reduction_pct"], 60.0)
        mod.assert_zero_ascii36(Path(mod.__file__).read_text(encoding="utf-8"), "source")


if __name__ == "__main__":
    unittest.main()
