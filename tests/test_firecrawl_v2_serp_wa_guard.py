# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit, hostile spec-gaming, property-based lattice, and CRN-500 ablation tests
for Firecrawl v2 Lock-80, Bright Data 6-Product Shared Pool, SERP Fallback,
and Meta WhatsApp Oct-2026 Non-Template / Business Agent Billing Guard.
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

from drift_watch.firecrawl_v2_serp_wa_guard import (  # noqa: E402
    BRIGHTDATA_SHARED_FREE_CREDITS,
    BRIGHTDATA_SHARED_LOCK80_CREDITS,
    FIRECRAWL_AGENT_FREE_DAILY_RUNS,
    FIRECRAWL_AGENT_PROTOCOL_MAX_CREDITS,
    REPAIRED_SERP_FALLBACK_CHAIN,
    WHATSAPP_BUSINESS_AGENT_TOKEN_EPOCH_UTC,
    WHATSAPP_OCT2026_SERVICE_BILLING_EPOCH_UTC,
    compute_brightdata_shared_pool_credits,
    compute_dynamic_firecrawl_reserve,
    evaluate_firecrawl_v2_call,
    evaluate_whatsapp_oct2026_route,
    firecrawl_v2_serp_wa_zero_cash_gate_bps,
    normalize_firecrawl_endpoint_path,
    run_crn500_firecrawl_serp_wa_ablation,
    select_repaired_serp_provider,
    validate_firecrawl_v2_payload,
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


class FirecrawlV2SerpWaGuardTests(unittest.TestCase):
    def test_01_pure_ast_and_zero_ascii36_invariants(self) -> None:
        for rel in (
            "src/drift_watch/firecrawl_v2_serp_wa_guard.py",
            "formal/DriftWatchFirecrawlV2SerpWaSoundness.lean",
            "tests/test_firecrawl_v2_serp_wa_guard.py",
        ):
            raw = (ROOT / rel).read_bytes()
            self.assertNotIn(36, raw, f"ASCII-36 found in {rel}")

        fn_src = inspect.getsource(firecrawl_v2_serp_wa_zero_cash_gate_bps)
        tree = ast.parse(fn_src)
        forbidden = (ast.Call, ast.Attribute, ast.Subscript, ast.For, ast.While, ast.FloorDiv, ast.Try)
        bad_nodes = [type(n).__name__ for n in ast.walk(tree) if isinstance(n, forbidden)]
        self.assertEqual(bad_nodes, [])
        self.assertEqual(firecrawl_v2_serp_wa_zero_cash_gate_bps.__code__.co_names, ())

    def test_02_hostile_spec_gaming_probes(self) -> None:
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
            b"80",
            [80],
            (80,),
            {80: 80},
            _SubInt(80),
            _StatusEnum.OK,
            _BitFlag.PASS,
            _TrojanSpoof(),
        ]
        for slot in range(5):
            for bad in hostile_values:
                args = [80, 80, 80, 80, 80]
                args[slot] = bad
                self.assertEqual(
                    firecrawl_v2_serp_wa_zero_cash_gate_bps(*args),
                    -35000,
                    f"slot={slot} bad={bad!r}",
                )
        self.assertEqual(firecrawl_v2_serp_wa_zero_cash_gate_bps(80, -1, 80, 80, 80), -31000)
        self.assertEqual(firecrawl_v2_serp_wa_zero_cash_gate_bps(80, 101, 80, 80, 80), -31000)
        self.assertEqual(firecrawl_v2_serp_wa_zero_cash_gate_bps(80, 59, 80, 80, 80), -27000)
        self.assertEqual(firecrawl_v2_serp_wa_zero_cash_gate_bps(60, 60, 60, 60, 60), 62000)
        self.assertEqual(firecrawl_v2_serp_wa_zero_cash_gate_bps(100, 100, 100, 100, 100), 98000)

    def test_03_supermodular_lattice_pbt_2000(self) -> None:
        rng = random.Random(20261203)
        for _ in range(2000):
            a1 = rng.randint(60, 99)
            a2 = rng.randint(a1 + 1, 100)
            b1 = rng.randint(60, 99)
            b2 = rng.randint(b1 + 1, 100)
            c3 = rng.randint(60, 100)
            c4 = rng.randint(60, 100)
            c5 = rng.randint(60, 100)
            lhs = (
                firecrawl_v2_serp_wa_zero_cash_gate_bps(a2, b2, c3, c4, c5)
                - firecrawl_v2_serp_wa_zero_cash_gate_bps(a1, b2, c3, c4, c5)
            )
            rhs = (
                firecrawl_v2_serp_wa_zero_cash_gate_bps(a2, b1, c3, c4, c5)
                - firecrawl_v2_serp_wa_zero_cash_gate_bps(a1, b1, c3, c4, c5)
            )
            self.assertEqual(lhs - rhs, 2 * (a2 - a1) * (b2 - b1))
            self.assertGreater(lhs, rhs)

    def test_04_firecrawl_v2_sunset_json_alexandria_and_agent_thread(self) -> None:
        ok, code, _ = validate_firecrawl_v2_payload("/v1/scrape")
        self.assertFalse(ok)
        self.assertEqual(code, "BLOCKED_V1_SUNSET_20261210")
        ok2, code2, _ = validate_firecrawl_v2_payload("/v2/scrape", formats=["json"])
        self.assertFalse(ok2)
        self.assertEqual(code2, "BLOCKED_BARE_JSON_FORMAT_USE_V2_OBJECT")
        ok3, code3, addons = validate_firecrawl_v2_payload(
            "/v2/scrape", formats=["markdown", {"type": "json", "schema": {"type": "object"}}]
        )
        self.assertTrue(ok3)
        self.assertEqual(code3, "OK_V2")
        self.assertEqual(addons, 1)

        dec_live = evaluate_firecrawl_v2_call(
            endpoint="/v2/scrape",
            used_credits=100,
            t_rem_slices=12,
            pages_or_results=4,
            formats=[{"type": "json", "prompt": "extract dates"}],
            alexandria_index_hit=False,
        )
        self.assertTrue(dec_live.allowed)
        self.assertEqual(dec_live.billed_credits, 20)

        dec_alex = evaluate_firecrawl_v2_call(
            endpoint="/v2/scrape",
            used_credits=799,
            t_rem_slices=24,
            pages_or_results=10,
            formats=[{"type": "json", "prompt": "extract dates"}],
            alexandria_index_hit=True,
        )
        self.assertTrue(dec_alex.allowed)
        self.assertEqual(dec_alex.billed_credits, 0)

        dec_thread_missing = evaluate_firecrawl_v2_call(
            endpoint="/v2/agent",
            used_credits=100,
            t_rem_slices=6,
            thread_id="thr_01",
            agent_max_credits=None,
        )
        self.assertFalse(dec_thread_missing.allowed)
        self.assertEqual(dec_thread_missing.reason_code, "BLOCKED_AGENT_THREAD_MISSING_MAX_CREDITS")

        dec_partial_bad = evaluate_firecrawl_v2_call(
            endpoint="/v2/agent",
            used_credits=100,
            t_rem_slices=6,
            thread_id="thr_01",
            agent_max_credits=25,
            partial_schema_valid=False,
        )
        self.assertFalse(dec_partial_bad.allowed)
        self.assertEqual(dec_partial_bad.reason_code, "BLOCKED_AGENT_PARTIAL_SCHEMA_INVALID")

        dec_agent_ok = evaluate_firecrawl_v2_call(
            endpoint="/v2/agent",
            used_credits=100,
            t_rem_slices=6,
            thread_id="thr_01",
            agent_max_credits=40,
            partial_schema_valid=True,
        )
        self.assertTrue(dec_agent_ok.allowed)
        self.assertEqual(dec_agent_ok.billed_credits, 40)

        self.assertEqual(compute_dynamic_firecrawl_reserve(0), 0)
        self.assertEqual(compute_dynamic_firecrawl_reserve(24), 360)

    def test_05_brightdata_shared_pool_and_apify_888_cap(self) -> None:
        shared = compute_brightdata_shared_pool_credits(
            serp_requests=3000,
            unlocker_requests=250,
            scraper_records=100,
            studio_page_loads=50,
            mcp_server_calls=100,
            browser_traffic_mb=120,
        )
        self.assertEqual(shared, 4100)
        self.assertGreater(shared, BRIGHTDATA_SHARED_LOCK80_CREDITS)
        self.assertLess(shared, BRIGHTDATA_SHARED_FREE_CREDITS)

        prov, reason, _ = select_repaired_serp_provider(
            brightdata_shared_credits_used=shared,
            fallback_usage={},
            now_epoch_utc=1798761600,
            requested_queries=10,
        )
        self.assertEqual(prov, "decodo_serp")
        self.assertIn("LOCK80_OK", reason)
        self.assertEqual(REPAIRED_SERP_FALLBACK_CHAIN[1].payg_micro_usd_per_req, 750)
        self.assertEqual(REPAIRED_SERP_FALLBACK_CHAIN[4].lock80_cap, 888)

        prov_exhausted, code_ex, _ = select_repaired_serp_provider(
            brightdata_shared_credits_used=4000,
            fallback_usage={
                "decodo_serp": 4000,
                "exa_search": 2000,
                "serper_dev": 2000,
                "apify_serp": 890,
            },
            now_epoch_utc=1798761600,
            requested_queries=5,
        )
        self.assertEqual(prov_exhausted, "EXHAUSTED_DEFER")
        self.assertEqual(code_ex, "ALL_SERP_LOCK80_POOLS_FULL")

    def test_06_whatsapp_oct2026_no_card_hard_stop_and_business_agent_tokens(self) -> None:
        dec_no_card = evaluate_whatsapp_oct2026_route(
            now_epoch_utc=WHATSAPP_OCT2026_SERVICE_BILLING_EPOCH_UTC,
            used_service_msgs=0,
            recipients=1,
            has_payment_method=False,
        )
        self.assertEqual(dec_no_card.route, "fallback_email_or_push")
        self.assertEqual(dec_no_card.reason_code, "BLOCKED_NO_PAYMENT_METHOD_OCT2026_HARD_STOP")

        dec_fep = evaluate_whatsapp_oct2026_route(
            now_epoch_utc=WHATSAPP_OCT2026_SERVICE_BILLING_EPOCH_UTC + 86400,
            used_service_msgs=500,
            recipients=2,
            has_payment_method=True,
            is_free_entry_point_72h=True,
            is_business_agent=False,
            zero_cash_strict=True,
        )
        self.assertEqual(dec_fep.route, "whatsapp_free_entry_point_72h")
        self.assertEqual(dec_fep.estimated_cost_micro_usd, 0)

        dec_ba_strict = evaluate_whatsapp_oct2026_route(
            now_epoch_utc=WHATSAPP_BUSINESS_AGENT_TOKEN_EPOCH_UTC + 100,
            used_service_msgs=0,
            recipients=1,
            has_payment_method=True,
            is_free_entry_point_72h=True,
            is_business_agent=True,
            agent_input_tokens=15000,
            agent_output_tokens=5000,
            zero_cash_strict=True,
        )
        self.assertEqual(dec_ba_strict.route, "fallback_email_or_push")
        self.assertEqual(dec_ba_strict.estimated_cost_micro_usd, 40000)

        dec_ba_paid = evaluate_whatsapp_oct2026_route(
            now_epoch_utc=WHATSAPP_BUSINESS_AGENT_TOKEN_EPOCH_UTC + 100,
            used_service_msgs=0,
            recipients=1,
            has_payment_method=True,
            is_free_entry_point_72h=True,
            is_business_agent=True,
            agent_input_tokens=15000,
            agent_output_tokens=5000,
            zero_cash_strict=False,
        )
        self.assertEqual(dec_ba_paid.route, "whatsapp_paid_business_agent")
        self.assertEqual(dec_ba_paid.estimated_cost_micro_usd, 40000)

    def test_07_crn500_ablation_eliminates_undelivered_suspensions_and_overages(self) -> None:
        rep = run_crn500_firecrawl_serp_wa_ablation(seeds=500)
        self.assertGreater(rep["naive_whatsapp_silent_undelivered_msgs"], 4000)
        self.assertEqual(rep["repaired_whatsapp_silent_undelivered_msgs"], 0)
        self.assertGreater(rep["naive_brightdata_account_suspensions"], 25)
        self.assertEqual(rep["repaired_brightdata_account_suspensions"], 0)
        self.assertGreater(rep["naive_apify_credit_overages"], 50)
        self.assertEqual(rep["repaired_apify_credit_overages"], 0)
        self.assertLess(
            rep["mean_dynamic_firecrawl_spoilage_credits"],
            rep["mean_static_firecrawl_spoilage_credits"],
        )

    def test_08_full_url_v1_sunset_and_agent_2500_protocol_ceiling(self) -> None:
        # DW-FC2: Full HTTPS and symbolic ep:// /v1 URLs must be caught as BLOCKED_V1_SUNSET_20261210
        for legacy_url in (
            "https://api.firecrawl.dev/v1/scrape",
            "ep://firecrawl/v1/scrape",
            "https://api.firecrawl.dev/v1/deep-research",
            "https://api.firecrawl.dev/v1/llmstxt",
            "https://api.firecrawl.dev/tools/extract",
        ):
            ok_v1, code_v1, _ = validate_firecrawl_v2_payload(legacy_url)
            self.assertFalse(ok_v1, legacy_url)
            self.assertEqual(code_v1, "BLOCKED_V1_SUNSET_20261210", legacy_url)

        # Full HTTPS /v2/scrape and symbolic ep://firecrawl/v2/scrape must succeed
        self.assertEqual(normalize_firecrawl_endpoint_path("https://api.firecrawl.dev/v2/scrape"), "/v2/scrape")
        dec_v2_full = evaluate_firecrawl_v2_call(
            endpoint="https://api.firecrawl.dev/v2/scrape",
            used_credits=10,
            t_rem_slices=12,
            formats=["markdown"],
        )
        self.assertTrue(dec_v2_full.allowed)
        self.assertEqual(dec_v2_full.billed_credits, 1)

        # DW-FC1: /v2/agent maxCredits > 2500 rejected; <=5 free daily runs billed at 0 credits
        dec_over_2500 = evaluate_firecrawl_v2_call(
            endpoint="/v2/agent",
            used_credits=0,
            t_rem_slices=0,
            agent_max_credits=FIRECRAWL_AGENT_PROTOCOL_MAX_CREDITS + 1,
        )
        self.assertFalse(dec_over_2500.allowed)
        self.assertEqual(dec_over_2500.reason_code, "BLOCKED_AGENT_EXCEEDS_2500_PROTOCOL_MAX")

        dec_free_daily = evaluate_firecrawl_v2_call(
            endpoint="/v2/agent",
            used_credits=795,
            t_rem_slices=24,
            agent_max_credits=250,
            agent_daily_runs_used=FIRECRAWL_AGENT_FREE_DAILY_RUNS - 1,
        )
        self.assertTrue(dec_free_daily.allowed)
        self.assertEqual(dec_free_daily.reason_code, "OK_V2_FREE_DAILY_AGENT_RUN")
        self.assertEqual(dec_free_daily.billed_credits, 0)


if __name__ == "__main__":
    unittest.main()
