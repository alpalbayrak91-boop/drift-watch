# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit, hostile spec-gaming, supermodular lattice PBT, and CRN-500 ablation tests
for Gemini API Dec 1 / Dec 3 / Dec 15, 2026 Redirect, Contributor Tier & Cache Guard.
"""

from __future__ import annotations

import ast
from enum import IntEnum
import inspect
import pathlib
import random
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT / "src") not in sys.path:
    sys.path.insert(0, str(ROOT / "src"))

from drift_watch.gemini4_argon_dec15_redirect_guard import (  # noqa: E402
    GEMINI_ARGON_DEC15_REDIRECT_EPOCH_UTC,
    GEMINI_DEC03_SYSTEM_INPUT_EPOCH_UTC,
    GEMINI_NOV30_INTRO_END_EPOCH_UTC,
    compute_gemini4_standard_cost_micro_usd,
    evaluate_gemini_dec2026_model_route,
    evaluate_interactions_system_input_cache_savings,
    gemini4_dec15_redirect_zero_cash_gate_bps,
    run_crn500_gemini4_dec15_redirect_ablation,
)


class _SubInt(int):
    pass


class _StatusEnum(IntEnum):
    OK = 80


class Gemini4ArgonDec15RedirectGuardTests(unittest.TestCase):
    def test_01_pure_ast_and_zero_ascii36_invariants(self) -> None:
        for rel in (
            "src/drift_watch/gemini4_argon_dec15_redirect_guard.py",
            "formal/DriftWatchGemini4ArgonDec15Soundness.lean",
            "tests/test_gemini4_argon_dec15_redirect_guard.py",
        ):
            raw = (ROOT / rel).read_bytes()
            self.assertNotIn(36, raw, f"ASCII-36 found in {rel}")

        fn_src = inspect.getsource(gemini4_dec15_redirect_zero_cash_gate_bps)
        tree = ast.parse(fn_src)
        forbidden = (ast.Call, ast.Attribute, ast.Subscript, ast.For, ast.While, ast.FloorDiv, ast.Try)
        bad_nodes = [type(n).__name__ for n in ast.walk(tree) if isinstance(n, forbidden)]
        self.assertEqual(bad_nodes, [])
        self.assertEqual(gemini4_dec15_redirect_zero_cash_gate_bps.__code__.co_names, ())

    def test_02_hostile_spec_gaming_and_supermodular_pbt_2000(self) -> None:
        for bad in (True, False, None, 80.0, "80", [80], _SubInt(80), _StatusEnum.OK):
            self.assertEqual(
                gemini4_dec15_redirect_zero_cash_gate_bps(bad, 80, 80, 80, 80), -35000
            )
        self.assertEqual(gemini4_dec15_redirect_zero_cash_gate_bps(80, -1, 80, 80, 80), -31000)
        self.assertEqual(gemini4_dec15_redirect_zero_cash_gate_bps(80, 101, 80, 80, 80), -31000)
        self.assertEqual(gemini4_dec15_redirect_zero_cash_gate_bps(80, 59, 80, 80, 80), -27000)
        self.assertEqual(gemini4_dec15_redirect_zero_cash_gate_bps(60, 60, 60, 60, 60), 63000)
        self.assertEqual(gemini4_dec15_redirect_zero_cash_gate_bps(100, 100, 100, 100, 100), 99000)

        rng = random.Random(20261204)
        for _ in range(2000):
            a1 = rng.randint(60, 99)
            a2 = rng.randint(a1 + 1, 100)
            b1 = rng.randint(60, 99)
            b2 = rng.randint(b1 + 1, 100)
            c3 = rng.randint(60, 100)
            c4 = rng.randint(60, 100)
            c5 = rng.randint(60, 100)
            diff2 = (
                gemini4_dec15_redirect_zero_cash_gate_bps(a2, b2, c3, c4, c5)
                - gemini4_dec15_redirect_zero_cash_gate_bps(a1, b2, c3, c4, c5)
                - gemini4_dec15_redirect_zero_cash_gate_bps(a2, b1, c3, c4, c5)
                + gemini4_dec15_redirect_zero_cash_gate_bps(a1, b1, c3, c4, c5)
            )
            self.assertEqual(diff2, 2 * (a2 - a1) * (b2 - b1))

    def test_03_dec01_silent_flash_downgrade_and_dec15_contributor_cliff(self) -> None:
        d25 = evaluate_gemini_dec2026_model_route(
            requested_model="gemini-2.5-pro",
            now_epoch_utc=GEMINI_NOV30_INTRO_END_EPOCH_UTC,
            strict_non_flash=True,
        )
        self.assertFalse(d25.allowed)
        self.assertEqual(d25.effective_model, "gemini-3.8-flash")
        self.assertEqual(d25.reason_code, "BLOCKED_SILENT_FLASH_DOWNGRADE_DEC01")
        self.assertTrue(d25.silent_flash_downgrade)

        # Pre-Dec 15 Argon Contributor Tier works at 0 micro-USD
        d_pre = evaluate_gemini_dec2026_model_route(
            requested_model="gemini-4-argon",
            now_epoch_utc=GEMINI_ARGON_DEC15_REDIRECT_EPOCH_UTC - 1,
            is_contributor_tier=True,
            has_paid_billing=True,
            zero_cash_strict=False,
        )
        self.assertTrue(d_pre.allowed)
        self.assertEqual(d_pre.worst_case_cost_micro_usd, 0)

        # Post-Dec 15 Argon Contributor Tier MUST block before billing Carbon
        d_post = evaluate_gemini_dec2026_model_route(
            requested_model="gemini-4-argon",
            now_epoch_utc=GEMINI_ARGON_DEC15_REDIRECT_EPOCH_UTC,
            is_contributor_tier=True,
            has_paid_billing=True,
            zero_cash_strict=False,
        )
        self.assertFalse(d_post.allowed)
        self.assertEqual(d_post.effective_model, "gemini-4-carbon")
        self.assertEqual(d_post.reason_code, "BLOCKED_CONTRIBUTOR_TIER_NOT_TRANSFERRED_DEC15")
        self.assertTrue(d_post.contributor_tier_lost)

    def test_04_unbounded_thinking_guard_and_dec03_system_input_20x_cache(self) -> None:
        # Missing max_output_tokens or thinking_level on Argon->Carbon redirect blocks
        d_unbounded = evaluate_gemini_dec2026_model_route(
            requested_model="gemini-4-argon",
            now_epoch_utc=GEMINI_ARGON_DEC15_REDIRECT_EPOCH_UTC,
            uncached_input_tokens=10_000,
            max_output_tokens=0,
            thinking_level=None,
            client_timeout_ms=45_000,
            has_paid_billing=True,
            zero_cash_strict=False,
        )
        self.assertFalse(d_unbounded.allowed)
        self.assertEqual(d_unbounded.reason_code, "BLOCKED_UNBOUNDED_CARBON_THINKING_TOKENS")

        # Bounded paid redirect computes exact Carbon (4.00/20.00) vs Neon (3.00/15.00) costs
        d_bounded = evaluate_gemini_dec2026_model_route(
            requested_model="gemini-4-argon",
            now_epoch_utc=GEMINI_ARGON_DEC15_REDIRECT_EPOCH_UTC,
            uncached_input_tokens=1_000_000,
            cached_input_tokens=1_000_000,
            max_output_tokens=8_000,
            thinking_level="MEDIUM",
            client_timeout_ms=45_000,
            has_paid_billing=True,
            zero_cash_strict=False,
        )
        self.assertTrue(d_bounded.allowed)
        # Carbon: 4.00 + 0.20 + 0.16 = 4.36 USD = 4,360,000 micro-USD
        self.assertEqual(d_bounded.worst_case_cost_micro_usd, 4_360_000)
        # Neon: 3.00 + 0.15 + 0.12 = 3.27 USD = 3,270,000 micro-USD (exact 3/4 ratio)
        self.assertEqual(d_bounded.neon_alternative_cost_micro_usd, 3_270_000)
        self.assertEqual(
            compute_gemini4_standard_cost_micro_usd("gemini-4-neon", 1_000_000, 0, 1_000_000) * 4,
            compute_gemini4_standard_cost_micro_usd("gemini-4-carbon", 1_000_000, 0, 1_000_000) * 3,
        )

        # Dec 3, 2026 Interactions API system_input preserves cache across 5-turn wave
        cache_audit = evaluate_interactions_system_input_cache_savings(
            model_id="gemini-4-carbon",
            now_epoch_utc=GEMINI_DEC03_SYSTEM_INPUT_EPOCH_UTC,
            prefix_tokens=100_000,
            turns=5,
        )
        self.assertTrue(cache_audit.system_input_supported)
        self.assertEqual(cache_audit.resend_prefix_cost_micro_usd, 2_000_000)  # 2.00 USD
        self.assertEqual(cache_audit.system_input_cached_cost_micro_usd, 480_000)  # 0.48 USD
        self.assertEqual(cache_audit.saved_micro_usd, 1_520_000)  # 1.52 USD saved (76%)

    def test_05_crn500_redirect_ablation(self) -> None:
        rep = run_crn500_gemini4_dec15_redirect_ablation(seeds=500)
        self.assertGreater(rep["unguarded_contributor_paid_spills"], 120)
        self.assertEqual(rep["guarded_contributor_paid_spills"], 0)
        self.assertGreater(rep["unguarded_silent_flash_downgrades"], 100)
        self.assertEqual(rep["guarded_silent_flash_downgrades"], 0)
        self.assertLess(rep["guarded_bounded_carbon_usd"], rep["unguarded_carbon_thinking_usd"])
        self.assertLess(rep["neon_migrated_usd"], rep["guarded_bounded_carbon_usd"])


    def test_06_idempotent_redirect_targets_models_prefix_jan01_2x_and_dec18_tts(self) -> None:
        from drift_watch.gemini4_argon_dec15_redirect_guard import (
            GEMINI_DEC18_PREVIEW_TTS_SHUTDOWN_EPOCH_UTC,
            GEMINI_JAN01_FLASH_2X_EPOCH_UTC,
            normalize_gemini_model_id,
        )

        self.assertEqual(normalize_gemini_model_id("models/gemini-4-argon-high"), "gemini-4-argon-high")
        r1 = evaluate_gemini_dec2026_model_route(
            requested_model="models/gemini-2.5-pro",
            now_epoch_utc=GEMINI_NOV30_INTRO_END_EPOCH_UTC + 10,
            strict_non_flash=False,
        )
        self.assertTrue(r1.allowed)
        self.assertEqual(r1.effective_model, "gemini-3.8-flash")
        r2 = evaluate_gemini_dec2026_model_route(
            requested_model=r1.effective_model,
            now_epoch_utc=GEMINI_NOV30_INTRO_END_EPOCH_UTC + 10,
            strict_non_flash=False,
        )
        self.assertTrue(r2.allowed)
        self.assertEqual(r2.effective_model, "gemini-3.8-flash")

        r_hyd = evaluate_gemini_dec2026_model_route(
            requested_model="models/gemini-4-hydrogen",
            now_epoch_utc=GEMINI_ARGON_DEC15_REDIRECT_EPOCH_UTC,
            zero_cash_strict=True,
            strict_non_flash=True,
        )
        self.assertTrue(r_hyd.allowed)
        self.assertEqual(r_hyd.effective_model, "gemini-4-hydrogen")
        self.assertEqual(r_hyd.worst_case_cost_micro_usd, 0)

        pre_jan = evaluate_gemini_dec2026_model_route(
            requested_model="gemini-3.8-flash",
            now_epoch_utc=GEMINI_JAN01_FLASH_2X_EPOCH_UTC - 1,
            uncached_input_tokens=1_000_000,
            max_output_tokens=10_000,
            has_paid_billing=True,
            zero_cash_strict=False,
            strict_non_flash=False,
        )
        post_jan = evaluate_gemini_dec2026_model_route(
            requested_model="gemini-3.8-flash",
            now_epoch_utc=GEMINI_JAN01_FLASH_2X_EPOCH_UTC,
            uncached_input_tokens=1_000_000,
            max_output_tokens=10_000,
            has_paid_billing=True,
            zero_cash_strict=False,
            strict_non_flash=False,
        )
        self.assertTrue(pre_jan.allowed)
        self.assertTrue(post_jan.allowed)
        self.assertEqual(post_jan.worst_case_cost_micro_usd, 2 * pre_jan.worst_case_cost_micro_usd)

        tts_dec = evaluate_gemini_dec2026_model_route(
            requested_model="models/gemini-3.1-flash-tts-preview",
            now_epoch_utc=GEMINI_DEC18_PREVIEW_TTS_SHUTDOWN_EPOCH_UTC,
            strict_non_flash=False,
        )
        self.assertFalse(tts_dec.allowed)
        self.assertEqual(tts_dec.effective_model, "gemini-3.8-flash-tts")
        self.assertEqual(tts_dec.reason_code, "BLOCKED_PREVIEW_TTS_SHUTDOWN_DEC18")


if __name__ == "__main__":
    unittest.main()
