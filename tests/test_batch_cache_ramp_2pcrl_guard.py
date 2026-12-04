# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unittest suite for `drift_watch.batch_cache_ramp_2pcrl_guard`."""

from __future__ import annotations

import ast
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import tempfile
import unittest

import drift_watch
from drift_watch.batch_cache_ramp_2pcrl_guard import (
    InsufficientEscrowV2Error,
    MICRO_USD_PER_USD,
    PolicyGateV2Error,
    TwoPhaseCreditReservationLedgerV2,
    VERIFIED_DEC2026_SANDBOX_PROGRAMS,
    batch_cache_ramp_2pcrl_gate_bps,
    ceil_token_cost_micro_usd,
    classify_anthropic_spend_ramp_error,
    compute_sandbox_session_micro_usd,
    evaluate_provider_batch_cache_call,
    run_crn300_bootstrapped_batch_cache_ablation,
    verify_blg_01af6df5_counterexample,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
T0_MS: int = 1_764_820_000_000


class _HostileIntSpoof(int):
    def __repr__(self) -> str:
        return "85"

    def __xor__(self, _other: object) -> int:
        return 85


class TestBatchCacheRamp2PcrlGuard(unittest.TestCase):
    def test_ast_zero_floats_zero_div_zero_chr36_and_exports(self) -> None:
        mod_path = REPO_ROOT / "src" / "drift_watch" / "batch_cache_ramp_2pcrl_guard.py"
        lean_path = REPO_ROOT / "formal" / "DriftWatchBatchCacheRamp2PcrlSoundness.lean"
        for p in (mod_path, lean_path, Path(__file__)):
            raw = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), raw, f"ASCII-36 forbidden in {p}")

        self.assertEqual(len(drift_watch.__all__), len(set(drift_watch.__all__)))
        self.assertIn("TwoPhaseCreditReservationLedgerV2", drift_watch.__all__)
        self.assertIn("batch_cache_ramp_2pcrl_gate_bps", drift_watch.__all__)

        tree = ast.parse(mod_path.read_text(encoding="utf-8"))
        gate_fn = None
        for node in ast.walk(tree):
            self.assertNotIsInstance(node, ast.Div)
            if isinstance(node, ast.Constant):
                self.assertIsNot(type(node.value), float)
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                self.assertNotEqual(node.func.id, "float")
            if isinstance(node, ast.FunctionDef) and node.name == "batch_cache_ramp_2pcrl_gate_bps":
                gate_fn = node
        self.assertIsNotNone(gate_fn)
        assert gate_fn is not None
        for sub in ast.walk(gate_fn):
            self.assertNotIsInstance(sub, (ast.Call, ast.Attribute, ast.Subscript, ast.For, ast.While, ast.Try))
        self.assertEqual(batch_cache_ramp_2pcrl_gate_bps.__code__.co_names, ())

        spoof = _HostileIntSpoof(85)
        self.assertEqual(batch_cache_ramp_2pcrl_gate_bps(spoof, 80, 80, 80, 80, 80), -35000)
        self.assertEqual(batch_cache_ramp_2pcrl_gate_bps(True, 80, 80, 80, 80, 80), -35000)
        self.assertEqual(batch_cache_ramp_2pcrl_gate_bps(101, 80, 80, 80, 80, 80), -31000)
        self.assertEqual(batch_cache_ramp_2pcrl_gate_bps(59, 80, 80, 80, 80, 80), -27200)
        self.assertEqual(batch_cache_ramp_2pcrl_gate_bps(60, 60, 60, 60, 60, 60), 6400)
        f00 = batch_cache_ramp_2pcrl_gate_bps(75, 80, 82, 85, 88, 90)
        f10 = batch_cache_ramp_2pcrl_gate_bps(76, 80, 82, 85, 88, 90)
        f01 = batch_cache_ramp_2pcrl_gate_bps(75, 81, 82, 85, 88, 90)
        f11 = batch_cache_ramp_2pcrl_gate_bps(76, 81, 82, 85, 88, 90)
        self.assertEqual(f11 - f10 - f01 + f00, 2)

    def test_post_expiry_credit_resurrection_blocked_and_expire_grant_idempotent(self) -> None:
        res = verify_blg_01af6df5_counterexample()
        self.assertEqual(res["v2_sweep_routed_to_expired_micro_usd"], 50 * MICRO_USD_PER_USD)
        self.assertEqual(res["v2_final_available_micro_usd"], 0)
        self.assertEqual(res["v2_final_expired_micro_usd"], 300 * MICRO_USD_PER_USD)
        self.assertTrue(res["v2_expire_grant_idempotent_epoch"])
        self.assertTrue(res["v2_invariants_ok"])

    def test_commit_and_cancel_at_expiry_and_provider_batch_cache_rules(self) -> None:
        ledger = TwoPhaseCreditReservationLedgerV2(":memory:")
        t_exp = T0_MS + 20_000
        ledger.register_program(
            program_code="DAYTONA-GRID-10K",
            provider_name="Daytona Startup Grid",
            initial_grant_micro_usd=100 * MICRO_USD_PER_USD,
            expires_at_ms=t_exp,
        )
        ledger.register_subcap(
            program_code="DAYTONA-GRID-10K",
            subcap_code="sandbox_cpu",
            cap_micro_usd=60 * MICRO_USD_PER_USD,
        )
        r_com = ledger.reserve(
            lease_id="L-COM-EXP",
            idempotency_key="IDEM-COM-EXP",
            program_code="DAYTONA-GRID-10K",
            subcap_code="sandbox_cpu",
            sku_code="vm_2vcpu",
            amount_micro_usd=30 * MICRO_USD_PER_USD,
            now_ms=T0_MS,
            ttl_ms=30_000,
        )
        c_rec = ledger.commit(lease_id=r_com.lease_id, used_micro_usd=12 * MICRO_USD_PER_USD, now_ms=t_exp)
        self.assertEqual(c_rec.refunded_micro_usd, 0)
        self.assertEqual(c_rec.routed_to_expired_micro_usd, 18 * MICRO_USD_PER_USD)
        ledger.expire_grant(program_code="DAYTONA-GRID-10K", now_ms=t_exp)
        self.assertTrue(ledger.verify_all_invariants(now_ms=t_exp)["all_invariants_ok"])
        ledger.close()

        fw = evaluate_provider_batch_cache_call(
            "fireworks",
            model="accounts/fireworks/models/deepseek-v3",
            mode="batch_24h",
            uncached_input_tokens=10_000,
            cache_write_tokens=0,
            cache_read_tokens=50_000,
            output_tokens=2_000,
            base_in_micro_usd_per_1m=1_000_000,
            base_out_micro_usd_per_1m=2_000_000,
        )
        self.assertFalse(fw.allowed)

        oai_flex = evaluate_provider_batch_cache_call(
            "openai",
            model="gpt-6.2-sol",
            mode="flex",
            uncached_input_tokens=20_000,
            cache_write_tokens=0,
            cache_read_tokens=80_000,
            output_tokens=4_000,
            base_in_micro_usd_per_1m=2_500_000,
            base_out_micro_usd_per_1m=10_000_000,
        )
        self.assertFalse(oai_flex.allowed)

        gr_batch = evaluate_provider_batch_cache_call(
            "groq",
            model="llama-3.3-70b-versatile",
            mode="batch_24h",
            uncached_input_tokens=10_000,
            cache_write_tokens=0,
            cache_read_tokens=90_000,
            output_tokens=2_000,
            base_in_micro_usd_per_1m=600_000,
            base_out_micro_usd_per_1m=800_000,
        )
        self.assertEqual(gr_batch.cache_read_bps, 5_000)
        self.assertEqual(
            gr_batch.estimated_cost_micro_usd,
            ceil_token_cost_micro_usd(100_000, 600_000, 5_000)
            + ceil_token_cost_micro_usd(2_000, 800_000, 5_000),
        )

        enf = classify_anthropic_spend_ramp_error(
            http_status=429,
            error_type="rate_limit_error",
            error_code="enforced_spend_limit_reached",
            message="You have reached your API usage limits",
            retry_after_sec=None,
        )
        self.assertFalse(enf.should_retry)

        by_id = {s.program_id: s for s in VERIFIED_DEC2026_SANDBOX_PROGRAMS}
        with self.assertRaises(PolicyGateV2Error):
            compute_sandbox_session_micro_usd(
                by_id["daytona_startup_grid"], wall_seconds=3_600, active_cpu_seconds=600, requires_open_egress=True
            )

    def test_subcap_toctou_and_crn300(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            ledger = TwoPhaseCreditReservationLedgerV2(str(Path(tmpdir) / "race.sqlite3"))
            ledger.register_program(
                program_code="CF-10K",
                provider_name="Cloudflare",
                initial_grant_micro_usd=10_000 * MICRO_USD_PER_USD,
                expires_at_ms=T0_MS + 3_600_000,
            )
            ledger.register_subcap(
                program_code="CF-10K",
                subcap_code="r2",
                cap_micro_usd=100 * MICRO_USD_PER_USD,
            )

            def _w(i: int) -> bool:
                try:
                    ledger.reserve(
                        lease_id=f"L-{i:03d}",
                        idempotency_key=f"K-{i:03d}",
                        program_code="CF-10K",
                        subcap_code="r2",
                        sku_code="r2_a",
                        amount_micro_usd=10 * MICRO_USD_PER_USD,
                        now_ms=T0_MS + i,
                    )
                    return True
                except InsufficientEscrowV2Error:
                    return False

            with ThreadPoolExecutor(max_workers=16) as ex:
                out = list(ex.map(_w, range(32)))
            self.assertEqual(sum(1 for ok in out if ok), 10)
            self.assertTrue(ledger.verify_all_invariants(now_ms=T0_MS + 50)["all_invariants_ok"])
            ledger.close()

        crn = run_crn300_bootstrapped_batch_cache_ablation(300)
        self.assertEqual(crn["p3_full_2pcrl_v2_batch_cache_429_total"], 0)
        self.assertEqual(crn["p3_full_2pcrl_v2_batch_cache_policy_errors"], 0)
        self.assertEqual(crn["p3_v2_post_expiry_resurrection_leak_usd"], "0.000000 USD")


if __name__ == "__main__":
    unittest.main()
