# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for Firecrawl Dec 10, 2026 /extract cutover, RFC 3986 host guard, and sor.py chain repair."""

from __future__ import annotations

import pathlib
import unittest

from drift_watch.firecrawl_extract_cutover_and_sor_chain_guard import (
    FIRECRAWL_DEC10_CUTOVER_EPOCH_UTC,
    compute_v2_scrape_json_security_credits,
    cutover_sor_readiness_gate4_bps,
    is_strict_firecrawl_host,
    plan_firecrawl_extract_cutover,
    reconcile_legacy_sor_open_chain,
    run_crn500_extract_cutover_and_sor_chain_ablation,
)
from drift_watch.firecrawl_v2_serp_wa_guard import (
    normalize_firecrawl_endpoint_path,
    validate_firecrawl_v2_payload,
)


class TestFirecrawlExtractCutoverAndSorChainGuard(unittest.TestCase):
    def test_01_rfc3986_host_spoof_and_port_handling(self) -> None:
        self.assertEqual(FIRECRAWL_DEC10_CUTOVER_EPOCH_UTC, 1796914800)
        # Evil suffix spoofing and userinfo injection MUST fail closed
        for spoofed in (
            "https://evilfirecrawl.dev/v2/scrape",
            "https://api-firecrawl.dev/v2/scrape",
            "https://attacker.example@api.firecrawl.dev/v2/scrape",
            "javascript://api.firecrawl.dev/v2/scrape",
        ):
            self.assertFalse(is_strict_firecrawl_host(spoofed), spoofed)
            self.assertEqual(normalize_firecrawl_endpoint_path(spoofed), "", spoofed)
            ok, code, _ = validate_firecrawl_v2_payload(spoofed)
            self.assertFalse(ok, spoofed)
            self.assertEqual(code, "UNSUPPORTED_FIRECRAWL_ENDPOINT", spoofed)

        # Explicit port :443 on canonical api.firecrawl.dev MUST succeed
        self.assertTrue(is_strict_firecrawl_host("https://api.firecrawl.dev:443/v2/scrape"))
        self.assertEqual(
            normalize_firecrawl_endpoint_path("https://api.firecrawl.dev:443/v2/scrape"),
            "/v2/scrape",
        )

    def test_02_v2_extract_and_v1_scrape_sunset_blocked(self) -> None:
        for sunset_url in (
            "/v2/extract",
            "https://api.firecrawl.dev/v2/extract",
            "https://api.firecrawl.dev/v2/extract/3c90c3cc-0d44",
            "https://api.firecrawl.dev/v1/scrape",
            "https://api.firecrawl.dev/v1/extract",
        ):
            ok, code, _ = validate_firecrawl_v2_payload(sunset_url)
            self.assertFalse(ok, sunset_url)
            self.assertEqual(code, "BLOCKED_V1_SUNSET_20261210", sunset_url)

        # Attempting to migrate /extract -> /v1/scrape is caught as a secondary 410 trap
        trap = plan_firecrawl_extract_cutover(
            urls=["https://example.org/pricing"],
            prompt="extract tiers",
            proposed_target_endpoint="https://api.firecrawl.dev/v1/scrape",
        )
        self.assertFalse(trap.allowed)
        self.assertEqual(trap.reason_code, "BLOCKED_V1_SCRAPE_OR_EXTRACT_SUNSET_TRAP")

    def test_03_single_url_vs_wildcard_multi_url_cutover_partition(self) -> None:
        # Single concrete URL -> /v2/scrape JSON mode; lockdown adds +4 on top of 5 = 9 credits
        single = plan_firecrawl_extract_cutover(
            urls=["https://apartresearch.com/sprints/agent-attribution-2026"],
            prompt="extract prize pool and AoE deadline",
            schema={"type": "object", "properties": {"prize_usd": {"type": "number"}}},
            used_credits=100,
            t_rem_slices=12,
            lockdown=True,
        )
        self.assertTrue(single.allowed)
        self.assertEqual(single.target_endpoint, "/v2/scrape")
        self.assertEqual(single.billed_credits, 9)
        self.assertEqual(
            compute_v2_scrape_json_security_credits(
                pages=1,
                json_mode=True,
                lockdown=True,
                check_prompt_injection=True,
                redact_pii=True,
            ),
            17,
        )

        # Wildcard URL -> /v2/agent with clamped maxCredits <= min(2500, usable)
        wild = plan_firecrawl_extract_cutover(
            urls=["https://apartresearch.com/sprints/*"],
            prompt="list upcoming sprints",
            used_credits=500,
            t_rem_slices=12,  # dyn_res = 180, lock80_rem = 300 -> usable = 120
            requested_agent_max_credits=400,
        )
        self.assertTrue(wild.allowed)
        self.assertEqual(wild.target_endpoint, "/v2/agent")
        self.assertEqual(wild.clamped_max_credits, 120)
        self.assertEqual(wild.billed_credits, 120)
        self.assertEqual(wild.usable_lock80_after, 0)

        # Free daily /v2/agent run (< 5) burns 0 Lock-80 credits
        free_run = plan_firecrawl_extract_cutover(
            urls=["https://a.org", "https://b.org"],
            prompt="compare terms",
            used_credits=795,
            t_rem_slices=24,
            requested_agent_max_credits=150,
            agent_daily_runs_used=3,
        )
        self.assertTrue(free_run.allowed)
        self.assertEqual(free_run.target_endpoint, "/v2/agent")
        self.assertEqual(free_run.billed_credits, 0)

    def test_04_sor_and_ai_router_open_chain_reconciliation(self) -> None:
        dec = reconcile_legacy_sor_open_chain(
            groq_qwen_success_24h=27,
            groq_qwen_quota_fail_24h=14,  # 14/41 = 34.15% > 30%
            sambanova_http_fail_24h=2,
            sambanova_success_24h=0,
            high_rigor_task=True,
            zero_card_strict=True,
        )
        self.assertNotIn("sambanova", dec.repaired_chain)
        self.assertIn("sambanova", dec.removed_providers)
        self.assertIn("llama-3.3-70b-versatile", dec.removed_models)
        self.assertTrue(dec.groq_qwen_demoted_24h)
        self.assertEqual(dec.groq_models[0], "openai/gpt-oss-120b")
        self.assertEqual(dec.groq_models[-1], "qwen/qwen3.8-27b")
        self.assertFalse(dec.openrouter_payload_flags["provider"]["allow_fallbacks"])
        self.assertEqual(dec.busy_backoff_total_sec, 140)
        self.assertTrue(dec.busy_budget_isolated)

    def test_05_pure_ast_supermodular_gate_and_crn500_ablation(self) -> None:
        self.assertEqual(cutover_sor_readiness_gate4_bps.__code__.co_names, ())
        self.assertEqual(cutover_sor_readiness_gate4_bps(True, 50, 50, 50), -35000)
        self.assertEqual(cutover_sor_readiness_gate4_bps(-1, 50, 50, 50), -31000)
        d_cross = (
            cutover_sor_readiness_gate4_bps(80, 90, 70, 60)
            - cutover_sor_readiness_gate4_bps(40, 90, 70, 60)
        ) - (
            cutover_sor_readiness_gate4_bps(80, 30, 70, 60)
            - cutover_sor_readiness_gate4_bps(40, 30, 70, 60)
        )
        self.assertEqual(d_cross, 2 * (80 - 40) * (90 - 30))

        ab = run_crn500_extract_cutover_and_sor_chain_ablation(seeds=500)
        self.assertEqual(ab["total_calls"], 20000)
        self.assertEqual(ab["legacy_http_410_post_dec10"], 20000)
        self.assertEqual(ab["repaired_http_410_post_dec10"], 0)
        self.assertGreater(ab["legacy_security_credit_undercount"], 20000)
        self.assertEqual(ab["repaired_security_credit_undercount"], 0)
        self.assertLess(ab["repaired_llm_429_and_402_events"], ab["legacy_llm_429_and_402_events"] // 20)
        self.assertEqual(ab["repaired_silent_substitution_events"], 0)

    def test_06_zero_ascii36_compliance_across_module_and_lean(self) -> None:
        root = pathlib.Path(__file__).resolve().parents[1]
        for rel in (
            "src/drift_watch/firecrawl_extract_cutover_and_sor_chain_guard.py",
            "formal/DriftWatchFirecrawlV2SerpWaSoundness.lean",
            "tests/test_firecrawl_extract_cutover_and_sor_chain_guard.py",
        ):
            p = root / rel
            if p.exists():
                txt = p.read_text(encoding="utf-8")
                self.assertNotIn(chr(36), txt, rel)


    def test_07_lockdown_zdr_waiver_cache_miss_mcp_and_openrouter_dec11_expiry(self) -> None:
        from drift_watch.firecrawl_extract_cutover_and_sor_chain_guard import (
            evaluate_openrouter_expiration_and_suffix,
            normalize_firecrawl_agent_and_mcp_guard,
        )

        c_with_zdr = compute_v2_scrape_json_security_credits(
            pages=2,
            json_mode=True,
            lockdown=True,
            zero_data_retention=True,
            cache_hit=True,
            waive_lockdown_zdr=True,
        )
        c_no_zdr = compute_v2_scrape_json_security_credits(
            pages=2, json_mode=True, lockdown=True, zero_data_retention=False, cache_hit=True
        )
        self.assertEqual(c_with_zdr, c_no_zdr)
        self.assertEqual(c_with_zdr, 18)
        self.assertEqual(
            compute_v2_scrape_json_security_credits(
                pages=3, json_mode=True, lockdown=True, zero_data_retention=True, cache_hit=False
            ),
            3,
        )

        ok_sp, eff_sp, r_sp = normalize_firecrawl_agent_and_mcp_guard(
            "spark-1-mini", mcp_version="3.23.7"
        )
        self.assertTrue(ok_sp)
        self.assertEqual(eff_sp, "spark-2")
        self.assertEqual(r_sp, "REDIRECTED_SPARK1_TO_SPARK2")
        ok_mcp, _, r_mcp = normalize_firecrawl_agent_and_mcp_guard(
            "spark-2", mcp_version="3.23.6"
        )
        self.assertFalse(ok_mcp)
        self.assertEqual(r_mcp, "BLOCKED_FIRECRAWL_MCP_BELOW_3_23_7")

        ok_pre, base_pre, _, extra_pre = evaluate_openrouter_expiration_and_suffix(
            "openai/gpt-5.1-codex:online", "2026-12-10"
        )
        self.assertTrue(ok_pre)
        self.assertEqual(base_pre, "openai/gpt-5.1-codex")
        self.assertEqual(extra_pre["plugins"], [{"id": "web"}])
        ok_exp, _, r_exp, _ = evaluate_openrouter_expiration_and_suffix(
            "openai/gpt-5.1-codex", "2026-12-11"
        )
        self.assertFalse(ok_exp)
        self.assertEqual(r_exp, "BLOCKED_OPENROUTER_MODEL_EXPIRED_2026-12-11")


if __name__ == "__main__":
    unittest.main()
