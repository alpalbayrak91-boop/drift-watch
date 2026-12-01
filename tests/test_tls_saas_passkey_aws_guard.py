# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit, hostile spec-gaming, PBT-10000, and CRN-500 tests for TLS/SaaS/Passkey/AWS guard."""

from __future__ import annotations

import ast
from enum import IntEnum, IntFlag
import inspect
import pathlib
import random
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT / "src") not in sys.path:
    sys.path.insert(0, str(ROOT / "src"))

from drift_watch.tls_saas_passkey_aws_guard import (  # noqa: E402
    AWS_EXPLORE_6_TASKS,
    evaluate_aws_free_plan_shield,
    evaluate_cf_saas_and_passkey_route,
    evaluate_tls_ari_schedule,
    run_crn500_drift_guard_ablation,
    tls_saas_passkey_aws_zero_cash_gate_bps,
)


class _SubInt(int):
    pass


class _ColorEnum(IntEnum):
    OK = 80


class _PermFlag(IntFlag):
    READ = 80


class _TrojanSpoof:
    def __repr__(self) -> str:
        return "80"

    def __mul__(self, _other: object) -> int:
        return 0

    def __pos__(self) -> "_TrojanSpoof":
        return self

    def __lt__(self, _other: object) -> bool:
        return False

    def __gt__(self, _other: object) -> bool:
        return False

    def __sub__(self, _other: object) -> int:
        return 20


class TlsSaasPasskeyAwsGuardTests(unittest.TestCase):
    def test_01_pure_ast_and_zero_ascii36_invariants(self) -> None:
        mod_path = ROOT / "src" / "drift_watch" / "tls_saas_passkey_aws_guard.py"
        raw_bytes = mod_path.read_bytes()
        self.assertNotIn(36, raw_bytes)

        fn_src = inspect.getsource(tls_saas_passkey_aws_zero_cash_gate_bps)
        tree = ast.parse(fn_src)
        forbidden = (ast.Call, ast.Attribute, ast.Subscript, ast.For, ast.While, ast.FloorDiv, ast.Try)
        bad_nodes = [type(n).__name__ for n in ast.walk(tree) if isinstance(n, forbidden)]
        self.assertEqual(bad_nodes, [])
        self.assertEqual(tls_saas_passkey_aws_zero_cash_gate_bps.__code__.co_names, ())

    def test_02_hostile_spec_gaming_probes_95(self) -> None:
        hostile_values = [
            True,
            False,
            None,
            0.0,
            -0.0,
            80.0,
            80.5,
            float("nan"),
            float("inf"),
            float("-inf"),
            "80",
            "-1",
            "",
            b"80",
            [],
            {},
            (80,),
            {80},
            object(),
            _SubInt(80),
            _SubInt(-10**40),
            _ColorEnum.OK,
            _PermFlag.READ,
            _TrojanSpoof(),
            complex(80, 0),
        ]
        probes = 0
        for val in hostile_values:
            for pos in range(5):
                args = [80, 80, 80, 80, 80]
                args[pos] = val  # type: ignore[call-overload]
                self.assertEqual(tls_saas_passkey_aws_zero_cash_gate_bps(*args), -35000)
                probes += 1
        self.assertGreaterEqual(probes, 95)

    def test_03_lean_parity_anchors_separation_and_supermodularity(self) -> None:
        self.assertEqual(tls_saas_passkey_aws_zero_cash_gate_bps(-1, 80, 80, 80, 80), -31000)
        self.assertEqual(tls_saas_passkey_aws_zero_cash_gate_bps(101, 80, 80, 80, 80), -31000)
        self.assertEqual(tls_saas_passkey_aws_zero_cash_gate_bps(59, 100, 100, 100, 100), -27000)
        self.assertEqual(tls_saas_passkey_aws_zero_cash_gate_bps(60, 60, 60, 60, 60), 61000)
        self.assertEqual(tls_saas_passkey_aws_zero_cash_gate_bps(80, 80, 80, 80, 80), 66200)
        self.assertEqual(tls_saas_passkey_aws_zero_cash_gate_bps(100, 100, 100, 100, 100), 81000)
        # Separation gap >= 88000 bps
        self.assertEqual(61000 - (-27000), 88000)

        # Check all C(5,2)=10 mixed second differences
        expected_hessian = {
            (0, 1): 2,
            (0, 2): 1,
            (0, 3): 2,
            (0, 4): 1,
            (1, 2): 1,
            (1, 3): 1,
            (1, 4): 1,
            (2, 3): 1,
            (2, 4): 1,
            (3, 4): 1,
        }
        base = [73, 68, 84, 79, 91]
        for (i, j), expected in expected_hessian.items():
            p00 = list(base)
            p10 = list(base)
            p01 = list(base)
            p11 = list(base)
            p10[i] += 1
            p01[j] += 1
            p11[i] += 1
            p11[j] += 1
            diff2 = (
                tls_saas_passkey_aws_zero_cash_gate_bps(*p11)
                - tls_saas_passkey_aws_zero_cash_gate_bps(*p10)
                - tls_saas_passkey_aws_zero_cash_gate_bps(*p01)
                + tls_saas_passkey_aws_zero_cash_gate_bps(*p00)
            )
            self.assertEqual(diff2, expected)

    def test_04_pbt_10000_random_lattice_soundness(self) -> None:
        rng = random.Random(2026120118)
        for _ in range(10000):
            coords = [rng.randint(-20, 120) for _ in range(5)]
            score = tls_saas_passkey_aws_zero_cash_gate_bps(*coords)
            if any(c < 0 or c > 100 for c in coords):
                self.assertEqual(score, -31000)
            elif any(c < 60 for c in coords):
                self.assertEqual(score, -27000)
            else:
                self.assertGreaterEqual(score, 61000)
                self.assertLessEqual(score, 81000)

    def test_05_tls_sc081v3_le_64_45_and_ari_409_conflict(self) -> None:
        r64_static = evaluate_tls_ari_schedule("2027-02-15", cron_days=60, uses_rfc9773_ari=False)
        self.assertEqual(r64_static.le_cert_lifetime_days, 64)
        self.assertEqual(r64_static.recovery_margin_days, 4)
        self.assertTrue(r64_static.cron_cliff_hazard)
        self.assertFalse(r64_static.exempt_duplicate_5_per_7d)

        r64_ari = evaluate_tls_ari_schedule("2027-02-15", cron_days=60, uses_rfc9773_ari=True)
        self.assertEqual(r64_ari.effective_renewal_day, 42)
        self.assertEqual(r64_ari.recovery_margin_days, 22)
        self.assertFalse(r64_ari.cron_cliff_hazard)
        self.assertTrue(r64_ari.exempt_duplicate_5_per_7d)

        r45_static = evaluate_tls_ari_schedule("2028-03-01", cron_days=60, uses_rfc9773_ari=False)
        self.assertEqual(r45_static.le_cert_lifetime_days, 45)
        self.assertTrue(r45_static.cert_expired_before_renewal)
        self.assertEqual(r45_static.outage_days_per_cycle, 15)

        r_409 = evaluate_tls_ari_schedule(
            "2027-06-01", cron_days=60, uses_rfc9773_ari=True, prior_ari_replaces_count=1
        )
        self.assertEqual(r_409.ari_replace_http_status, 409)
        self.assertTrue(r_409.cert_expired_before_renewal)

        r_short = evaluate_tls_ari_schedule("2026-12-01", cron_days=3, profile="shortlived")
        self.assertEqual(r_short.le_cert_lifetime_hours, 160)
        self.assertEqual(r_short.sc081v3_max_validity_days, 200)
        self.assertEqual(r_short.sc081v3_should_max_days, 199)

    def test_06_aws_200_usd_free_plan_org_forfeiture_and_activate(self) -> None:
        self.assertEqual(len(AWS_EXPLORE_6_TASKS), 6)
        self.assertIn("dynamodb_create_table", AWS_EXPLORE_6_TASKS)

        free_6 = evaluate_aws_free_plan_shield("free", 100.0, 6, usage_usd=350.0, days_elapsed=90.0)
        self.assertEqual(free_6.total_credit_cap_usd, 200.0)
        self.assertEqual(free_6.cash_overage_usd, 0.0)
        self.assertTrue(free_6.zero_cash_guaranteed)
        self.assertFalse(free_6.activate_founders_eligible)

        org_trap = evaluate_aws_free_plan_shield(
            "free", 100.0, 5, usage_usd=50.0, days_elapsed=10.0, in_aws_organizations=True
        )
        self.assertEqual(org_trap.effective_plan_mode, "paid")
        self.assertEqual(org_trap.total_credit_cap_usd, 0.0)
        self.assertEqual(org_trap.cash_overage_usd, 50.0)

        adv_wipe = evaluate_aws_free_plan_shield(
            "paid",
            100.0,
            5,
            usage_usd=120.0,
            days_elapsed=30.0,
            has_spend_limit=True,
            advanced_features_enabled=True,
            has_company_website_and_domain_email=True,
        )
        self.assertFalse(adv_wipe.effective_spend_limit_active)
        self.assertTrue(adv_wipe.activate_founders_eligible)

    def test_07_cf_saas_stytch_b2b_clerk_and_cti_guards(self) -> None:
        stytch_b2b = evaluate_cf_saas_and_passkey_route(
            active_hostnames=50,
            pending_zombie_hostnames=10,
            pending_reaper_enabled=True,
            auth_provider="stytch_free",
            mau_count=5000,
            is_b2b_tenant_flow=True,
        )
        self.assertTrue(stytch_b2b.stytch_b2b_passkey_unsupported)
        self.assertFalse(stytch_b2b.zero_cash_compliant)

        cf_leak = evaluate_cf_saas_and_passkey_route(
            active_hostnames=75,
            pending_zombie_hostnames=40,
            pending_reaper_enabled=True,
            auth_provider="cognito_essentials",
            mau_count=8000,
            scans_private_customer_urls_on_cf_free=True,
        )
        self.assertEqual(cf_leak.cf_monthly_overage_usd, 0.0)
        self.assertTrue(cf_leak.cf_url_scanner_private_leak_violation)
        self.assertFalse(cf_leak.zero_cash_compliant)

    def test_08_crn500_simulation_zero_cash_dominance(self) -> None:
        sim = run_crn500_drift_guard_ablation(seeds=500, horizon_days=90)
        self.assertEqual(sim["guarded_mean_cash_usd"], 0.0)
        self.assertEqual(sim["guarded_max_cash_usd"], 0.0)
        self.assertEqual(sim["seed_strict_win_count"], 500)
        self.assertEqual(sim["guarded_tls_cliff_count"], 0)
        self.assertEqual(sim["guarded_policy_breach_count"], 0)
        self.assertEqual(sim["guarded_gate_admitted_count"], 500)
        self.assertGreater(sim["mean_cash_savings_usd"], 100.0)


if __name__ == "__main__":
    unittest.main()
