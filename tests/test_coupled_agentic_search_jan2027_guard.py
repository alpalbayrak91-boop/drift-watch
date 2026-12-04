# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit, hostile spec-gaming, 2,000-sample supermodularity PBT, __all__ export
regression, KURAL-3 zero-ASCII-36 audit, and CRN-500 ablation tests for
`coupled_agentic_search_jan2027_guard`.
"""

from __future__ import annotations

import ast
import enum
import inspect
from pathlib import Path
import random
import unittest

import drift_watch
from drift_watch import (
    CYCLE_AWARE_SEARCH_POOLS,
    GEMINI_38_FLASH_JAN2027_DOUBLING_EPOCH_UTC,
    GEMINI_TTS_PREVIEW_DEC18_SUNSET_EPOCH_UTC,
    PG17_LIVE_ESCROW_SNAPSHOT_20261203,
    QuotaWhittleRouterV2,
    SERPER_ONETIME_LOCK80_QUERIES,
    TAVILY_LOCK80_CREDITS,
    TAVILY_MONTHLY_FREE_CREDITS,
    TavilyCoupledEscrowLedger,
    Voyage4AsymmetricSyncGuard,
    compute_gemini38_flash_epoch_cost_micro_usd,
    compute_tavily_worst_case_credits,
    coupled_search_jan2027_zero_cash_gate_bps,
    effective_pool_lock80_capacity,
    evaluate_exa_coupled_call,
    evaluate_firecrawl_interact_and_zdr_status,
    is_strict_firecrawl_zero_credit_index_url,
    run_crn500_coupled_search_jan2027_ablation,
)


class _SpoofIntSubclass(int):
    pass


class _SpoofIntEnum(enum.IntEnum):
    EIGHTY = 80


class _HostileReprSpoof:
    def __repr__(self) -> str:
        return "80"

    def __mul__(self, other: object) -> object:
        return 0

    def __pos__(self) -> object:
        return self

    def __lt__(self, other: object) -> bool:
        return False

    def __gt__(self, other: object) -> bool:
        return False


class TestCoupledAgenticSearchJan2027Guard(unittest.TestCase):
    def test_init_all_restores_voyage4_whittle_v2_and_has_zero_duplicates(self) -> None:
        all_list = drift_watch.__all__
        self.assertEqual(len(all_list), len(set(all_list)))
        for sym in (
            "PG17_LIVE_ESCROW_SNAPSHOT_20261203",
            "Voyage4AsymmetricSyncGuard",
            "voyage4_escrow_breaker_gate5_bps",
            "QuotaWhittleRouterV2",
            "DualStockFlowNeuronLedger",
            "coupled_search_jan2027_zero_cash_gate_bps",
            "TavilyCoupledEscrowLedger",
            "compute_gemini38_flash_epoch_cost_micro_usd",
        ):
            self.assertIn(sym, all_list)
            self.assertTrue(hasattr(drift_watch, sym))
        self.assertIsNotNone(PG17_LIVE_ESCROW_SNAPSHOT_20261203)
        self.assertIsNotNone(Voyage4AsymmetricSyncGuard)
        self.assertIsNotNone(QuotaWhittleRouterV2)

    def test_pure_ast_contract_and_hostile_type_spoofing(self) -> None:
        self.assertEqual(coupled_search_jan2027_zero_cash_gate_bps.__code__.co_names, ())
        src = inspect.getsource(coupled_search_jan2027_zero_cash_gate_bps)
        tree = ast.parse(src)
        forbidden = (
            ast.Call,
            ast.Attribute,
            ast.Subscript,
            ast.FloorDiv,
            ast.For,
            ast.While,
            ast.Try,
            ast.Import,
            ast.ImportFrom,
        )
        for node in ast.walk(tree):
            self.assertFalse(isinstance(node, forbidden), f"Forbidden AST node: {type(node)}")

        for bad in (
            True,
            False,
            None,
            80.0,
            "80",
            _SpoofIntSubclass(80),
            _SpoofIntEnum.EIGHTY,
            _HostileReprSpoof(),
        ):
            self.assertEqual(
                coupled_search_jan2027_zero_cash_gate_bps(bad, 80, 80, 80, 80, 80),
                -35000,
            )
            self.assertEqual(
                coupled_search_jan2027_zero_cash_gate_bps(80, 80, 80, 80, 80, bad),
                -35000,
            )

        self.assertEqual(coupled_search_jan2027_zero_cash_gate_bps(-1, 80, 80, 80, 80, 80), -31000)
        self.assertEqual(coupled_search_jan2027_zero_cash_gate_bps(101, 80, 80, 80, 80, 80), -31000)
        self.assertEqual(coupled_search_jan2027_zero_cash_gate_bps(59, 80, 80, 80, 80, 80), -27000)
        self.assertEqual(coupled_search_jan2027_zero_cash_gate_bps(60, 60, 60, 60, 60, 60), 64000)
        self.assertEqual(
            coupled_search_jan2027_zero_cash_gate_bps(100, 100, 100, 100, 100, 100),
            116400,
        )

    def test_gate6_strict_monotonicity_and_supermodularity_2000_samples(self) -> None:
        rng = random.Random(20261204)
        for _ in range(2_000):
            base = [rng.randint(60, 98) for _ in range(6)]
            i, j = rng.sample(range(6), 2)
            di = rng.randint(1, 100 - base[i])
            dj = rng.randint(1, 100 - base[j])

            p00 = list(base)
            p10 = list(base)
            p10[i] += di
            p01 = list(base)
            p01[j] += dj
            p11 = list(base)
            p11[i] += di
            p11[j] += dj

            v00 = coupled_search_jan2027_zero_cash_gate_bps(*p00)
            v10 = coupled_search_jan2027_zero_cash_gate_bps(*p10)
            v01 = coupled_search_jan2027_zero_cash_gate_bps(*p01)
            v11 = coupled_search_jan2027_zero_cash_gate_bps(*p11)

            self.assertGreater(v10, v00)
            self.assertGreater(v01, v00)
            self.assertEqual((v11 - v10) - (v01 - v00), 2 * di * dj)

    def test_tavily_coupled_worst_case_escrow_and_conservation(self) -> None:
        self.assertEqual(compute_tavily_worst_case_credits("search", "basic"), 1)
        self.assertEqual(compute_tavily_worst_case_credits("search", "advanced"), 2)
        self.assertEqual(compute_tavily_worst_case_credits("extract", "basic", url_count=6), 2)
        self.assertEqual(compute_tavily_worst_case_credits("extract", "advanced", url_count=6), 4)
        self.assertEqual(
            compute_tavily_worst_case_credits("map", page_count=11, has_map_instructions=True), 4
        )
        self.assertEqual(
            compute_tavily_worst_case_credits(
                "crawl", "advanced", page_count=11, has_map_instructions=True
            ),
            4 + 6,
        )
        self.assertEqual(compute_tavily_worst_case_credits("research", "mini"), 110)
        self.assertEqual(compute_tavily_worst_case_credits("research", "pro"), 250)

        ledger = TavilyCoupledEscrowLedger()
        ok1, _, w1 = ledger.admit("r1", "research", "pro")
        ok2, _, w2 = ledger.admit("r2", "research", "pro")
        ok3, _, w3 = ledger.admit("r3", "research", "pro")
        ok4, reason4, _ = ledger.admit("r4", "research", "pro")
        self.assertTrue(ok1 and ok2 and ok3)
        self.assertEqual((w1, w2, w3), (250, 250, 250))
        self.assertFalse(ok4)
        self.assertEqual(reason4, "DEFERRED_TAVILY_COUPLED_LOCK80")
        self.assertTrue(ledger.check_conservation())

        ref1 = ledger.settle("r1", 90)
        self.assertEqual(ref1, 160)
        self.assertTrue(ledger.check_conservation())
        self.assertLessEqual(ledger.settled_credits, TAVILY_LOCK80_CREDITS)
        self.assertLessEqual(ledger.settled_credits, TAVILY_MONTHLY_FREE_CREDITS)

    def test_exa_retired_research_410_and_contents_3x_multiplier(self) -> None:
        d_ret = evaluate_exa_coupled_call("/research/v1/tasks", used_micro_usd=0)
        self.assertFalse(d_ret.allowed)
        self.assertEqual(d_ret.http_status, 410)

        d_1v = evaluate_exa_coupled_call(
            "/contents", used_micro_usd=0, pages_or_queries=10, include_text=True
        )
        d_3v = evaluate_exa_coupled_call(
            "/contents",
            used_micro_usd=0,
            pages_or_queries=10,
            include_text=True,
            include_highlights=True,
            include_summary=True,
        )
        self.assertTrue(d_1v.allowed and d_3v.allowed)
        self.assertEqual(d_1v.billed_micro_usd, 10_000)
        self.assertEqual(d_3v.billed_micro_usd, 30_000)

    def test_firecrawl_interact_prompt_rate_zdr_matrix_and_rfc3986_host_guard(self) -> None:
        c_code = evaluate_firecrawl_interact_and_zdr_status(
            "/v2/interact", interact_minutes=3, has_prompt=False, zdr_enabled=False
        )
        c_prompt = evaluate_firecrawl_interact_and_zdr_status(
            "/v2/interact", interact_minutes=3, has_prompt=True, zdr_enabled=False
        )
        c_prompt_zdr = evaluate_firecrawl_interact_and_zdr_status(
            "/v2/interact",
            interact_minutes=3,
            has_prompt=True,
            zdr_enabled=True,
            team_zdr_authorized=True,
        )
        self.assertEqual(c_code.billed_credits, 6)
        self.assertEqual(c_prompt.billed_credits, 21)
        self.assertEqual(c_prompt_zdr.billed_credits, 27)

        self.assertEqual(
            evaluate_firecrawl_interact_and_zdr_status(
                "/v2/interact", zdr_enabled=True, team_zdr_authorized=False
            ).http_status,
            403,
        )
        self.assertEqual(
            evaluate_firecrawl_interact_and_zdr_status(
                "/v2/agent",
                zdr_enabled=True,
                team_zdr_authorized=True,
                is_agent_result_fetch=True,
                zdr_result_age_hours=25,
            ).http_status,
            410,
        )
        self.assertEqual(
            evaluate_firecrawl_interact_and_zdr_status(
                "/v2/interact",
                zdr_enabled=True,
                team_zdr_authorized=True,
                existing_non_zdr_session=True,
            ).http_status,
            409,
        )
        self.assertEqual(
            evaluate_firecrawl_interact_and_zdr_status(
                "/v2/agent",
                zdr_enabled=True,
                team_zdr_authorized=True,
                agent_has_thread_id=True,
            ).http_status,
            400,
        )

        ag_free = evaluate_firecrawl_interact_and_zdr_status(
            "/v2/agent", agent_max_credits=2_500, agent_daily_free_runs_used=4
        )
        ag_paid = evaluate_firecrawl_interact_and_zdr_status(
            "/v2/agent", agent_max_credits=2_501, agent_daily_free_runs_used=0
        )
        self.assertTrue(ag_free.uses_free_daily_agent_run)
        self.assertEqual(ag_free.billed_credits, 0)
        self.assertFalse(ag_paid.uses_free_daily_agent_run)
        self.assertEqual(ag_paid.billed_credits, 2_501)

        self.assertTrue(
            is_strict_firecrawl_zero_credit_index_url(
                "https://api.firecrawl.dev/v2/search/research/papers"
            )
        )
        self.assertFalse(
            is_strict_firecrawl_zero_credit_index_url(
                "https://api.firecrawl.dev.evil.example/v2/search/research/papers"
            )
        )
        self.assertFalse(
            is_strict_firecrawl_zero_credit_index_url(
                "http://api.firecrawl.dev/v2/search/research/papers"
            )
        )
        self.assertFalse(
            is_strict_firecrawl_zero_credit_index_url("//api.firecrawl.dev/v2/search/gov")
        )

    def test_cycle_separation_and_gemini_jan2027_2x_doubling(self) -> None:
        decodo_webdata = CYCLE_AWARE_SEARCH_POOLS[0]
        serper_once = CYCLE_AWARE_SEARCH_POOLS[4]
        decodo_unblocker = CYCLE_AWARE_SEARCH_POOLS[6]
        linkup_domain = CYCLE_AWARE_SEARCH_POOLS[9]

        self.assertEqual(
            effective_pool_lock80_capacity(
                serper_once,
                billing_month_index=2,
                cumulative_lifetime_used=SERPER_ONETIME_LOCK80_QUERIES,
                current_month_used=0,
            ),
            0,
        )
        self.assertEqual(
            effective_pool_lock80_capacity(
                decodo_webdata,
                billing_month_index=2,
                cumulative_lifetime_used=12_000,
                current_month_used=0,
            ),
            5_332,
        )
        self.assertEqual(
            effective_pool_lock80_capacity(
                decodo_unblocker,
                billing_month_index=1,
                cumulative_lifetime_used=0,
                current_month_used=0,
                zero_card_strict=True,
            ),
            0,
        )
        self.assertEqual(
            effective_pool_lock80_capacity(
                linkup_domain,
                billing_month_index=1,
                cumulative_lifetime_used=0,
                current_month_used=0,
                has_custom_domain_email=False,
            ),
            0,
        )

        ok_tts, _, _ = compute_gemini38_flash_epoch_cost_micro_usd(
            "gemini-3.1-flash-tts-preview", GEMINI_TTS_PREVIEW_DEC18_SUNSET_EPOCH_UTC, 1000, 0, 1000
        )
        self.assertFalse(ok_tts)

        ok_dec, tag_dec, c_dec = compute_gemini38_flash_epoch_cost_micro_usd(
            "gemini-2.5-pro",
            GEMINI_38_FLASH_JAN2027_DOUBLING_EPOCH_UTC - 1,
            1_000_000,
            1_000_000,
            1_000_000,
            cache_storage_token_hours=1_000_000,
        )
        ok_jan, tag_jan, c_jan = compute_gemini38_flash_epoch_cost_micro_usd(
            "gemini-2.5-pro",
            GEMINI_38_FLASH_JAN2027_DOUBLING_EPOCH_UTC,
            1_000_000,
            1_000_000,
            1_000_000,
            cache_storage_token_hours=1_000_000,
        )
        self.assertTrue(ok_dec and ok_jan)
        self.assertEqual(tag_dec, "AUTOROUTED_25PRO_TO_38FLASH_DEC2026_1X")
        self.assertEqual(tag_jan, "AUTOROUTED_25PRO_TO_38FLASH_POST_JAN2027_2X")
        # Dec 2026: 0.75 + 3.75 + 0.075 + 0.50 = 5.075 USD = 5_075_000 micro-USD
        self.assertEqual(c_dec, 5_075_000)
        self.assertEqual(c_jan, 10_150_000)

    def test_crn500_ablation_and_kural3_zero_ascii36(self) -> None:
        res = run_crn500_coupled_search_jan2027_ablation(seeds=500)
        self.assertEqual(res["seeds"], 500)
        self.assertGreater(res["naive_tavily_overage_breaches"], 300)
        self.assertEqual(res["guarded_tavily_overage_breaches"], 0)
        self.assertGreater(res["naive_exa_410_or_3x_breaches"], 250)
        self.assertEqual(res["guarded_exa_410_or_3x_breaches"], 0)
        self.assertGreater(res["naive_firecrawl_interact_underbill_credits"], 10_000)
        self.assertGreater(res["naive_firecrawl_zdr_http_errors"], 50)
        self.assertEqual(res["guarded_firecrawl_zdr_http_errors"], 0)
        self.assertEqual(res["naive_month2_serper_402"], 500)
        self.assertEqual(res["guarded_month2_serper_402"], 0)
        self.assertGreater(res["jan2027_38flash_2x_delta_usd"], 100.0)

        repo_root = Path(__file__).resolve().parents[1]
        for rel in (
            "src/drift_watch/coupled_agentic_search_jan2027_guard.py",
            "src/drift_watch/__init__.py",
            "formal/DriftWatchCoupledAgenticSearchJan2027Soundness.lean",
            "tests/test_coupled_agentic_search_jan2027_guard.py",
        ):
            raw = (repo_root / rel).read_bytes()
            self.assertNotIn(0x24, raw, f"Forbidden ASCII-36 byte found in {rel}")


if __name__ == "__main__":
    unittest.main()
