# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit, hostile spec-gaming (125 probes), PBT-5000, Lean-parity, and CRN-500 tests
for Dec 2026 / Jan 2027 API Sunset, Hidden Credit-Multiplier & Whittle Reserve Guard.
"""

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

from drift_watch.dec2026_sunset_surcharge_guard import (  # noqa: E402
    FIRECRAWL_EXTRACT_SUNSET_EPOCH_UTC,
    GOOGLE_CSE_SUNSET_EPOCH_UTC,
    NAGER_V3_EOL_EPOCH_UTC,
    PERSPECTIVE_SUNSET_EPOCH_UTC,
    compute_cliff_aware_whittle_reserve,
    dec2026_sunset_surcharge_zero_cash_gate_bps,
    evaluate_firecrawl_scrape_whittle_route,
    evaluate_moderation_and_holiday_sunset_route,
    evaluate_serp_cse_sunset_route,
    run_crn500_dec2026_sunset_ablation,
)


class _SubInt(int):
    pass


class _StatusEnum(IntEnum):
    OK = 80


class _BitFlag(IntFlag):
    PASS = 80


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


class Dec2026SunsetSurchargeGuardTests(unittest.TestCase):
    def test_01_pure_ast_and_zero_ascii36_invariants(self) -> None:
        for rel in (
            "src/drift_watch/dec2026_sunset_surcharge_guard.py",
            "formal/DriftWatchDec2026SunsetGuardSoundness.lean",
            "tests/test_dec2026_sunset_surcharge_guard.py",
        ):
            raw = (ROOT / rel).read_bytes()
            self.assertNotIn(36, raw, f"ASCII-36 found in {rel}")

        fn_src = inspect.getsource(dec2026_sunset_surcharge_zero_cash_gate_bps)
        tree = ast.parse(fn_src)
        forbidden = (ast.Call, ast.Attribute, ast.Subscript, ast.For, ast.While, ast.FloorDiv, ast.Try)
        bad_nodes = [type(n).__name__ for n in ast.walk(tree) if isinstance(n, forbidden)]
        self.assertEqual(bad_nodes, [])
        self.assertEqual(dec2026_sunset_surcharge_zero_cash_gate_bps.__code__.co_names, ())

    def test_02_hostile_spec_gaming_probes_125(self) -> None:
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
            _StatusEnum.OK,
            _BitFlag.PASS,
            _TrojanSpoof(),
            complex(80, 0),
        ]
        probes = 0
        for val in hostile_values:
            for pos in range(5):
                args = [80, 80, 80, 80, 80]
                args[pos] = val  # type: ignore[call-overload]
                self.assertEqual(dec2026_sunset_surcharge_zero_cash_gate_bps(*args), -35000)
                probes += 1
        self.assertEqual(probes, 125)

    def test_03_lean_parity_anchors_and_uniform_plus2_supermodularity(self) -> None:
        self.assertEqual(dec2026_sunset_surcharge_zero_cash_gate_bps(-1, 80, 80, 80, 80), -31000)
        self.assertEqual(dec2026_sunset_surcharge_zero_cash_gate_bps(101, 80, 80, 80, 80), -31000)
        self.assertEqual(dec2026_sunset_surcharge_zero_cash_gate_bps(59, 100, 100, 100, 100), -27000)
        self.assertEqual(dec2026_sunset_surcharge_zero_cash_gate_bps(60, 60, 60, 60, 60), 62000)
        self.assertEqual(dec2026_sunset_surcharge_zero_cash_gate_bps(80, 80, 80, 80, 80), 72000)
        self.assertEqual(dec2026_sunset_surcharge_zero_cash_gate_bps(100, 100, 100, 100, 100), 98000)
        self.assertEqual(62000 - (-27000), 89000)

        base = [71, 66, 85, 77, 92]
        for i in range(5):
            for j in range(i + 1, 5):
                p00 = list(base)
                p10 = list(base)
                p01 = list(base)
                p11 = list(base)
                p10[i] += 1
                p01[j] += 1
                p11[i] += 1
                p11[j] += 1
                diff2 = (
                    dec2026_sunset_surcharge_zero_cash_gate_bps(*p11)
                    - dec2026_sunset_surcharge_zero_cash_gate_bps(*p10)
                    - dec2026_sunset_surcharge_zero_cash_gate_bps(*p01)
                    + dec2026_sunset_surcharge_zero_cash_gate_bps(*p00)
                )
                self.assertEqual(diff2, 2)

    def test_04_pbt_5000_random_lattice_soundness(self) -> None:
        rng = random.Random(2026120214)
        for _ in range(5000):
            coords = [rng.randint(-25, 125) for _ in range(5)]
            score = dec2026_sunset_surcharge_zero_cash_gate_bps(*coords)
            if any(c < 0 or c > 100 for c in coords):
                self.assertEqual(score, -31000)
            elif any(c < 60 for c in coords):
                self.assertEqual(score, -27000)
            else:
                self.assertGreaterEqual(score, 62000)
                self.assertLessEqual(score, 98000)

    def test_05_firecrawl_dec10_sunset_5x_surcharge_and_cliff_decay(self) -> None:
        pre = evaluate_firecrawl_scrape_whittle_route(
            FIRECRAWL_EXTRACT_SUNSET_EPOCH_UTC - 1, "extract", pages=10, credits_spent_so_far=50
        )
        self.assertFalse(pre.sunset_http_410)
        self.assertEqual(pre.http_status, 409)
        self.assertEqual(pre.credits_saved_vs_requested, 40)

        post = evaluate_firecrawl_scrape_whittle_route(
            FIRECRAWL_EXTRACT_SUNSET_EPOCH_UTC, "extract", pages=10, credits_spent_so_far=50
        )
        self.assertTrue(post.sunset_http_410)
        self.assertEqual(post.http_status, 410)

        js_trap = evaluate_firecrawl_scrape_whittle_route(
            FIRECRAWL_EXTRACT_SUNSET_EPOCH_UTC + 100, "json_schema", pages=30, credits_spent_so_far=20
        )
        self.assertFalse(js_trap.allowed)
        self.assertEqual(js_trap.http_status, 429)

        md_ok = evaluate_firecrawl_scrape_whittle_route(
            FIRECRAWL_EXTRACT_SUNSET_EPOCH_UTC - 600_000, "scrape_markdown", pages=30, credits_spent_so_far=110
        )
        self.assertTrue(md_ok.allowed)
        self.assertEqual(md_ok.projected_total_spent, 140)
        self.assertEqual(md_ok.remaining_pool_credits, 360)

        # Final 6h slot before sunset: cliff-aware decay releases static 360 reserve to prevent spoilage
        static_block = evaluate_firecrawl_scrape_whittle_route(
            FIRECRAWL_EXTRACT_SUNSET_EPOCH_UTC - 3600,
            "scrape_markdown",
            pages=30,
            credits_spent_so_far=130,
            decay_near_cliff=False,
        )
        self.assertFalse(static_block.allowed)

        decayed_allow = evaluate_firecrawl_scrape_whittle_route(
            FIRECRAWL_EXTRACT_SUNSET_EPOCH_UTC - 3600,
            "scrape_markdown",
            pages=30,
            credits_spent_so_far=130,
            decay_near_cliff=True,
        )
        self.assertTrue(decayed_allow.allowed)
        self.assertLess(decayed_allow.effective_whittle_reserve, 360)
        self.assertEqual(
            compute_cliff_aware_whittle_reserve(FIRECRAWL_EXTRACT_SUNSET_EPOCH_UTC), 0
        )

    def test_06_serp_cse_sunset_vertex_tiers_and_zero_cash_pool(self) -> None:
        cse_dead = evaluate_serp_cse_sunset_route(
            GOOGLE_CSE_SUNSET_EPOCH_UTC, "google_cse_json", monthly_queries=500
        )
        self.assertTrue(cse_dead.sunset_http_410)
        self.assertEqual(cse_dead.http_status, 410)

        v_ent = evaluate_serp_cse_sunset_route(
            GOOGLE_CSE_SUNSET_EPOCH_UTC + 10, "vertex_search_enterprise", monthly_queries=5000
        )
        self.assertFalse(v_ent.allowed)
        self.assertTrue(v_ent.domain_cap_50_hazard)
        self.assertEqual(v_ent.monthly_overage_usd, 20.0)

        pool_ok = evaluate_serp_cse_sunset_route(
            GOOGLE_CSE_SUNSET_EPOCH_UTC + 10, "zero_cash_pool", monthly_queries=6000
        )
        self.assertTrue(pool_ok.allowed)
        self.assertEqual(pool_ok.serpkite_allocated, 1000)
        self.assertEqual(pool_ok.brightdata_allocated, 5000)
        self.assertEqual(pool_ok.monthly_overage_usd, 0.0)

    def test_07_perspective_nager_v3_sunset_and_azure_chunk_trap(self) -> None:
        persp_dead = evaluate_moderation_and_holiday_sunset_route(
            PERSPECTIVE_SUNSET_EPOCH_UTC + 1,
            "google_perspective",
            payload_chars=500,
            daily_mod_calls=100,
            monthly_azure_chunks_used=0,
            holiday_provider="python_holidays_mit",
        )
        self.assertTrue(persp_dead.perspective_http_410)
        self.assertEqual(persp_dead.http_status, 410)

        nager_dead = evaluate_moderation_and_holiday_sunset_route(
            NAGER_V3_EOL_EPOCH_UTC + 1,
            "openai_omni_moderation",
            payload_chars=500,
            daily_mod_calls=100,
            monthly_azure_chunks_used=0,
            holiday_provider="nager_v3_public",
        )
        self.assertTrue(nager_dead.nager_v3_http_410)
        self.assertEqual(nager_dead.http_status, 410)

        az_trap = evaluate_moderation_and_holiday_sunset_route(
            PERSPECTIVE_SUNSET_EPOCH_UTC - 100,
            "azure_content_safety_f0",
            payload_chars=2500,
            daily_mod_calls=500,
            monthly_azure_chunks_used=4000,
            holiday_provider="python_holidays_mit",
        )
        self.assertEqual(az_trap.chunks_per_call, 3)
        self.assertTrue(az_trap.chunk_multiplier_trap)
        self.assertFalse(az_trap.allowed)

    def test_08_crn500_ablation_zero_cash_dominance(self) -> None:
        sim = run_crn500_dec2026_sunset_ablation(seeds=500)
        self.assertEqual(sim["guarded_mean_cash_usd"], 0.0)
        self.assertEqual(sim["guarded_max_cash_usd"], 0.0)
        self.assertEqual(sim["guarded_http_410_402_count"], 0)
        self.assertEqual(sim["guarded_multiplier_trap_count"], 0)
        self.assertEqual(sim["guarded_gate_admitted_count"], 500)
        self.assertGreater(sim["seed_strict_win_count"], 450)
        self.assertGreater(sim["mean_cash_savings_usd"], 10.0)


if __name__ == "__main__":
    unittest.main()
