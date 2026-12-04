# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Regression & soundness tests for PR #27: kota_durum 24h vs 7d separation,
OpenRouter zero-cash 50 RPD & models[] fallback stripping, Enterprise ZDR +1
surcharge, and CLI subcommands (plan-firecrawl-cutover & reconcile-open-chain).
"""

from __future__ import annotations

import io
import json
import pathlib
import unittest
from contextlib import redirect_stderr, redirect_stdout

from drift_watch import (
    OPENROUTER_FEE_ABSORBED_MICRO_USD,
    OPENROUTER_OFFICIAL_UNLOCK_MICRO_USD,
    compute_v2_scrape_json_security_credits,
    openrouter_shared_free_rpd_cap,
    plan_firecrawl_extract_cutover,
    reconcile_legacy_sor_open_chain,
    sanitize_openrouter_chat_payload,
)
from drift_watch.cli import main as cli_main
from drift_watch.quota_ledger_24h_reweight_guard import (
    load_windows_with_pg17_fallback,
    rank_overflow_windows,
)


class _Mock11ColConn:
    def __init__(self, fail_11col: bool = False):
        self.fail_11col = fail_11col
        self._sql = ""

    def cursor(self):
        return self

    def execute(self, sql: str, params=None) -> None:
        self._sql = sql
        if self.fail_11col and "all_time_credits_micro_usd" in sql:
            raise RuntimeError("column all_time_credits_micro_usd does not exist")

    def fetchone(self):
        if "to_regclass" in self._sql:
            return ("public.alplab_konu5_kota_durum",)
        return None

    def fetchall(self):
        if "all_time_credits_micro_usd" in self._sql:
            # groq has benign 7d (95 ok, 25 fail = 20.8% <= 30%) but acute 24h burst (27 ok, 14 fail = 34.15% > 30%)
            # openrouter has rpd_limit=1000 in legacy DDL, but all_time_credits_micro_usd=0 (zero-cash -> clamp to 50 RPD)
            return [
                ("groq", 9300, 1000, 100, 95, 25, False, 27, 14, 0, "qwen/qwen3.8-27b"),
                ("openrouter", 9250, 1000, 25, 80, 2, False, 38, 0, 0, "google/gemma-4-31b-it:free"),
                ("openrouter", 9500, 1000, 25, 80, 2, False, 10, 0, 0, "anthropic/claude-sonnet-4"),
            ]
        return [
            ("groq", 9300, 1000, 100, 27, 14, False),
            ("openrouter", 9250, 50, 25, 38, 0, False),
        ]


class TestPr27KotaDurumZdrModelsCli(unittest.TestCase):
    def test_01_kota_durum_separates_24h_from_7d_and_clamps_zero_cash_openrouter(self) -> None:
        mode, arms = load_windows_with_pg17_fallback(_Mock11ColConn(fail_11col=False))
        self.assertEqual(mode, "kota_durum_table")
        self.assertEqual(len(arms), 3)
        groq_arm, or_free_arm, or_paid_arm = arms[0], arms[1], arms[2]
        self.assertEqual((groq_arm.successes_24h, groq_arm.failures_24h), (27, 14))
        self.assertEqual((groq_arm.successes_7d, groq_arm.failures_7d), (95, 25))
        # Zero-cash :free OpenRouter clamped from 1000 -> 50 RPD, so used=25 gives 50% (5000 bps) headroom
        self.assertEqual(or_free_arm.headroom_bps, 5000)
        # Paid non-:free OpenRouter row is NOT clamped to 50 RPD (used=25/1000 -> 9750 bps)
        self.assertEqual(or_paid_arm.headroom_bps, 9750)

        ranked = rank_overflow_windows([groq_arm, or_free_arm])
        self.assertEqual(ranked[0]["provider"], "openrouter")
        self.assertEqual(ranked[1]["status"], "DEGRADED_24H_OVER_30PCT")

    def test_02_kota_durum_savepoint_falls_back_cleanly_to_7col_schema(self) -> None:
        mode, arms = load_windows_with_pg17_fallback(_Mock11ColConn(fail_11col=True))
        self.assertEqual(mode, "kota_durum_table")
        self.assertEqual(len(arms), 2)
        self.assertEqual((arms[0].successes_24h, arms[0].failures_24h), (27, 14))

    def test_03_openrouter_nominal_10_vs_fee_absorbed_9_and_zero_cash(self) -> None:
        self.assertEqual(OPENROUTER_FEE_ABSORBED_MICRO_USD, 9_000_000)
        self.assertEqual(OPENROUTER_OFFICIAL_UNLOCK_MICRO_USD, 10_000_000)
        self.assertEqual(openrouter_shared_free_rpd_cap(0), 50)
        self.assertEqual(openrouter_shared_free_rpd_cap(0, strict_nominal_credits=True), 50)
        self.assertEqual(openrouter_shared_free_rpd_cap(9_500_000, strict_nominal_credits=False), 1000)
        self.assertEqual(openrouter_shared_free_rpd_cap(9_500_000, strict_nominal_credits=True), 50)
        self.assertEqual(openrouter_shared_free_rpd_cap(10_000_000, strict_nominal_credits=True), 1000)

    def test_04_enterprise_zdr_additive_credit_and_default_non_enterprise(self) -> None:
        # Official Firecrawl Billing: JSON + ZDR = 1 + 4 + 1 = 6 credits/page
        self.assertEqual(
            compute_v2_scrape_json_security_credits(pages=1, json_mode=True, zero_data_retention=False),
            5,
        )
        self.assertEqual(
            compute_v2_scrape_json_security_credits(pages=1, json_mode=True, zero_data_retention=True),
            6,
        )
        self.assertEqual(
            compute_v2_scrape_json_security_credits(pages=3, json_mode=True, lockdown=True, zero_data_retention=True),
            30,
        )
        p_non_zdr = plan_firecrawl_extract_cutover(urls=["https://example.org/a"], prompt="extract")
        self.assertEqual(p_non_zdr.billed_credits, 5)
        self.assertNotIn("zeroDataRetention", p_non_zdr.payload)
        p_zdr = plan_firecrawl_extract_cutover(
            urls=["https://example.org/a"],
            prompt="extract",
            zero_data_retention=True,
        )
        self.assertEqual(p_zdr.billed_credits, 6)
        self.assertIs(p_zdr.payload.get("zeroDataRetention"), True)

    def test_05_sanitize_openrouter_payload_strips_models_without_mutating_caller(self) -> None:
        orig = {
            "models": ["google/gemma-4-31b-it:free", "nvidia/nemotron-3.5-lightning:free"],
            "route": "fallback",
            "messages": [{"role": "user", "content": "check proof"}],
        }
        cleaned = sanitize_openrouter_chat_payload(orig, high_rigor_task=True)
        # Input dict MUST NOT be mutated
        self.assertIn("models", orig)
        self.assertNotIn("model", orig)
        # Cleaned copy promotes models[0] -> model, strips models/route, pins allow_fallbacks=False
        self.assertEqual(cleaned["model"], "google/gemma-4-31b-it:free")
        self.assertNotIn("models", cleaned)
        self.assertNotIn("route", cleaned)
        self.assertIs(cleaned["provider"]["allow_fallbacks"], False)

        with self.assertRaises(ValueError):
            sanitize_openrouter_chat_payload({"model": "openrouter/free"}, high_rigor_task=True)

    def test_06_cli_subcommands_plan_cutover_and_reconcile_open_chain(self) -> None:
        buf_out = io.StringIO()
        with redirect_stdout(buf_out):
            rc = cli_main(
                [
                    "plan-firecrawl-cutover",
                    "--url",
                    "https://docs.firecrawl.dev/billing",
                    "--prompt",
                    "extract pricing",
                    "--zero-data-retention",
                ]
            )
        self.assertEqual(rc, 0)
        doc = json.loads(buf_out.getvalue())
        self.assertTrue(doc["allowed"])
        self.assertEqual(doc["target_endpoint"], "/v2/scrape")
        self.assertEqual(doc["billed_credits"], 6)

        buf_block = io.StringIO()
        with redirect_stdout(buf_block):
            rc_b = cli_main(
                [
                    "plan-firecrawl-cutover",
                    "--url",
                    "https://docs.firecrawl.dev/billing",
                    "--prompt",
                    "extract",
                    "--proposed-endpoint",
                    "https://api.firecrawl.dev/v1/scrape",
                ]
            )
        self.assertEqual(rc_b, 1)
        self.assertEqual(json.loads(buf_block.getvalue())["reason_code"], "BLOCKED_V1_SCRAPE_OR_EXTRACT_SUNSET_TRAP")

        buf_chain = io.StringIO()
        with redirect_stdout(buf_chain), redirect_stderr(io.StringIO()):
            rc_c = cli_main(["reconcile-open-chain", "--no-strict-nominal-credits", "--all-time-credits-micro-usd", "0"])
        self.assertEqual(rc_c, 0)
        cdoc = json.loads(buf_chain.getvalue())
        self.assertEqual(cdoc["effective_openrouter_free_rpd"], 50)
        self.assertNotIn("sambanova", cdoc["repaired_chain"])

    def test_07_zero_ascii36_across_modified_files(self) -> None:
        root = pathlib.Path(__file__).resolve().parents[1]
        for rel in (
            "src/drift_watch/openrouter_substitution_overflow_guard.py",
            "src/drift_watch/quota_ledger_24h_reweight_guard.py",
            "src/drift_watch/firecrawl_extract_cutover_and_sor_chain_guard.py",
            "src/drift_watch/cli.py",
            "formal/DriftWatchFirecrawlV2SerpWaSoundness.lean",
            "tests/test_pr27_kota_durum_24h_zdr_models_cli.py",
        ):
            self.assertNotIn(chr(36), (root / rel).read_text(encoding="utf-8"), rel)


if __name__ == "__main__":
    unittest.main()
