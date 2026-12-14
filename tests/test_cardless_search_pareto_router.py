"""Unit tests for drift_watch.cardless_search_pareto_router.

Covers:
  - CE-1..CE-6 (BLG-51A19FA3): shared-pool Pareto frontier, exact per-op cost check,
    Firecrawl v2 10/2 RPM limits, daily 5-run /v2/agent cap, URL/endpoint fail-closed guard,
    zero ast.Assert (-O safe) and zero ASCII-36 (USD only).
  - CE-8327-1..CE-8327-6 (IS-BLG-83277B4C): Google CSE host/siterestrict/symbolic blocks,
    Firecrawl v1 multi-slash/percent-encoding/dot-segment traversal blocks, zero-credit
    /v2/agent escape remediation, dynamic num_results > 10 & strict int/bool/NaN/Inf checks,
    Method-1 vs Method-2 (fractions.Fraction) parity & comparative-advantage Pareto dominance,
    batch extract burst RPM & Brave pagination RPM checks.
  - Transport-layer hardening: plaintext http:// rejection, URL userinfo (@) rejection,
    non-443 port rejection, and Firecrawl /v2/extract deprecation guard.
"""

from __future__ import annotations

import ast
from fractions import Fraction
import math
from pathlib import Path
import unittest

import drift_watch
from drift_watch.cardless_search_pareto_router import (
    PROVIDERS_V2_DEC12_2026,
    QuotaSnapshot,
    build_pareto_capacity_receipt_v2,
    can_route_agent_v2,
    check_endpoint_allowed,
    exa_search_cost_usd,
    firecrawl_v2_search_credits,
    is_pareto_feasible_lock80,
    max_pareto_extract_urls_for_searches_lock80,
    normalize_url_path,
    pareto_dominates_lock80,
    pareto_lock80_method2_fraction,
    route_workload_hardened,
    tavily_extract_credits,
    tavily_search_credits,
    verify_zero_ascii36,
)


class CardlessSearchParetoRouterTests(unittest.TestCase):
    def test_01_top_level_exports_present(self) -> None:
        for sym in (
            "PROVIDERS_V2_DEC12_2026",
            "QuotaSnapshot",
            "check_endpoint_allowed",
            "is_pareto_feasible_lock80",
            "route_workload_hardened",
            "build_pareto_capacity_receipt_v2",
        ):
            self.assertTrue(hasattr(drift_watch, sym), f"Missing top-level export: {sym}")

    def test_02_ce1_pareto_frontier_and_comparative_dominance(self) -> None:
        self.assertFalse(is_pareto_feasible_lock80(2000, 800, 4000, 400, 800))
        self.assertTrue(is_pareto_feasible_lock80(2000, 800, 0, 400, 0))
        self.assertTrue(is_pareto_feasible_lock80(2000, 0, 4000, 0, 800))
        self.assertTrue(is_pareto_feasible_lock80(2000, 0, 4000, 400, 0))
        self.assertTrue(
            pareto_dominates_lock80((2000, 200, 3000, 400, 0), (2000, 400, 2000, 200, 400))
        )
        self.assertFalse(
            pareto_dominates_lock80((2000, 400, 2000, 200, 400), (2000, 200, 3000, 400, 0))
        )
        self.assertEqual(max_pareto_extract_urls_for_searches_lock80(2600, num_results=10), 3000)
        self.assertEqual(max_pareto_extract_urls_for_searches_lock80(3200, num_results=10), 0)
        self.assertEqual(max_pareto_extract_urls_for_searches_lock80(2000, num_results=10), 4800)

    def test_03_ce2_exact_per_operation_credit_cost(self) -> None:
        snap_fc1 = QuotaSnapshot(
            exa_usd_remaining=Fraction(0, 1),
            tavily_credits_remaining=0,
            firecrawl_credits_remaining=1,
        )
        prov, reason = route_workload_hardened("search", snap_fc1, num_results=10)
        self.assertEqual(prov, "EXHAUSTED_WAIT_RESET")
        self.assertEqual(reason, "ERR_INSUFFICIENT_CREDITS_OR_RPM")

        snap_tav1 = QuotaSnapshot(
            exa_usd_remaining=Fraction(0, 1),
            tavily_credits_remaining=1,
            firecrawl_credits_remaining=2,
        )
        prov2, _ = route_workload_hardened("search", snap_tav1, tavily_depth="advanced", num_results=10)
        self.assertEqual(prov2, "firecrawl_v2")

    def test_04_ce3_ce4_and_ce8327_3_firecrawl_agent_hardening(self) -> None:
        snap_free = QuotaSnapshot(firecrawl_daily_agent_runs_used=4, firecrawl_credits_remaining=0)
        prov, reason = route_workload_hardened("agent_research", snap_free)
        self.assertEqual(prov, "firecrawl_v2")
        self.assertEqual(reason, "OK_FIRECRAWL_AGENT_FREE_DAILY_SLOT")

        snap_rpm = QuotaSnapshot(
            firecrawl_daily_agent_runs_used=0,
            firecrawl_agent_rpm_used=2,
            firecrawl_credits_remaining=800,
        )
        prov_rpm, reason_rpm = route_workload_hardened("agent_research", snap_rpm)
        self.assertEqual(prov_rpm, "EXHAUSTED_WAIT_RESET")
        self.assertEqual(reason_rpm, "ERR_FIRECRAWL_AGENT_2RPM_CAP")

        self.assertFalse(can_route_agent_v2(5, 5, 0, 0, 1, 0, 2))
        self.assertFalse(can_route_agent_v2(5, 5, 0, 0, 0, 0, 2))
        with self.assertRaises(ValueError):
            route_workload_hardened(
                "agent_research",
                QuotaSnapshot(firecrawl_daily_agent_runs_used=5, firecrawl_credits_remaining=0),
                agent_credit_reserve=0,
            )

    def test_05_ce5_ce8327_1_ce8327_2_and_transport_hardening(self) -> None:
        blocked_cases = [
            "https://www.googleapis.com/customsearch/v1",
            "https://www.googleapis.com/customsearch/v1/siterestrict?q=test",
            "https://customsearch.googleapis.com/customsearch/v1",
            "google:cse",
            "google:custom-search-json",
            "https://api.firecrawl.dev/v1/scrape",
            "https://api.firecrawl.dev//v1/scrape",
            "https://api.firecrawl.dev/v2/../v1/scrape",
            "https://api.firecrawl.dev/%761/scrape",
            "https://api.firecrawl.dev/%25761/crawl",
            "firecrawl:/v1/crawl",
            "firecrawl:/v1/map",
            "firecrawl:/v1/batch/scrape",
            "https://api.firecrawl.dev/v2/extract",
            "firecrawl:/v2/extract",
            "https://s.jina.ai/test",
            "jina:s.jina.ai/search",
            "https://r.jina.ai/jina-ocr-v1/doc",
            "https://api.search.brave.com/res/v1/web/search",
            "brave:search",
            "serper:search",
            "http://api.exa.ai/search",
            "https://evil.com@api.exa.ai/search",
            "https://user:pass@api.tavily.com/search",
            "https://api.exa.ai:8443/search",
            "api.exa.ai:8080/search",
            "evil.com@api.exa.ai/search",
            "",
            "https://api.exa.ai/search\r\nX-Injected: 1",
        ]
        for ep in blocked_cases:
            ok, reason = check_endpoint_allowed(ep)
            self.assertFalse(ok, f"Expected BLOCKED for {ep!r}, got ALLOWED ({reason})")

        allowed_cases = [
            "https://api.exa.ai/search",
            "https://api.exa.ai:443/search",
            "https://api.tavily.com/extract",
            "https://api.firecrawl.dev/v2/search",
            "https://api.firecrawl.dev/v2/agent",
            "https://r.jina.ai/https://example.com",
            "exa:/search",
            "tavily:/extract",
            "firecrawl:/v2/scrape",
            "jina:r.jina.ai/https://example.com",
        ]
        for ep in allowed_cases:
            ok, reason = check_endpoint_allowed(ep)
            self.assertTrue(ok, f"Expected ALLOWED for {ep!r}, got {reason}")

        ok_dep, _ = check_endpoint_allowed(
            "https://api.firecrawl.dev/v2/extract",
            allow_deprecated_firecrawl_v2_extract=True,
        )
        self.assertTrue(ok_dep)

    def test_06_ce8327_4_dynamic_num_results_and_strict_validation(self) -> None:
        self.assertEqual(exa_search_cost_usd("lite", 10), Fraction(4, 1000))
        self.assertEqual(exa_search_cost_usd("lite", 20), Fraction(14, 1000))
        self.assertEqual(firecrawl_v2_search_credits(10), 2)
        self.assertEqual(firecrawl_v2_search_credits(11), 4)
        self.assertEqual(firecrawl_v2_search_credits(20), 4)
        self.assertFalse(is_pareto_feasible_lock80(2000, 800, 0, 400, 0, num_results=20))
        self.assertTrue(is_pareto_feasible_lock80(571, 800, 0, 200, 0, num_results=20))

        for bad_val in (True, False, -1, 1.5, float("nan"), float("inf")):
            with self.assertRaises(ValueError):
                QuotaSnapshot(tavily_credits_remaining=bad_val)  # type: ignore[arg-type]
        for bad_usd in (True, -1, 8.0, float("nan"), float("inf"), Fraction(-1, 10)):
            with self.assertRaises(ValueError):
                QuotaSnapshot(exa_usd_remaining=bad_usd)  # type: ignore[arg-type]

    def test_07_ce8327_5_method1_vs_method2_grid_parity(self) -> None:
        grid = [
            (2000, 800, 0, 400, 0, 10),
            (2000, 200, 3000, 400, 0, 10),
            (2000, 0, 4000, 0, 800, 10),
            (2000, 800, 4000, 400, 800, 10),
            (571, 800, 0, 200, 0, 20),
            (572, 800, 0, 200, 0, 20),
            (0, 0, 1, 0, 0, 10),
            (0, 799, 5, 0, 0, 10),
            (0, 799, 6, 0, 0, 10),
        ]
        for s_e, s_t, e_t, s_f, e_f, n_res in grid:
            m1 = is_pareto_feasible_lock80(s_e, s_t, e_t, s_f, e_f, num_results=n_res)
            m2, _ = pareto_lock80_method2_fraction(s_e, s_t, e_t, s_f, e_f, num_results=n_res)
            self.assertEqual(m1, m2)

    def test_08_ce8327_6_batch_extract_burst_rpm_and_brave_pagination(self) -> None:
        snap = QuotaSnapshot(firecrawl_credits_remaining=800, firecrawl_search_rpm_used=0, jina_rpm_used=0)
        prov, reason = route_workload_hardened("extract", snap, extract_urls=11, needs_js_render=True)
        self.assertEqual(prov, "jina_reader")
        self.assertEqual(reason, "OK_JINA_KEYLESS_FALLBACK")

        prov_comm, _ = route_workload_hardened(
            "extract", snap, extract_urls=11, needs_js_render=True, commercial_only=True
        )
        self.assertEqual(prov_comm, "EXHAUSTED_WAIT_RESET")

        snap_brave = QuotaSnapshot(
            exa_usd_remaining=Fraction(0, 1),
            tavily_credits_remaining=0,
            firecrawl_credits_remaining=0,
            brave_usd_remaining=Fraction(4, 1),
            brave_rpm_used=2999,
        )
        prov_b, _ = route_workload_hardened("search", snap_brave, num_results=40, cardless_only=False)
        self.assertEqual(prov_b, "EXHAUSTED_WAIT_RESET")

    def test_09_deterministic_receipt_and_hygiene_zero_assert_zero_ascii36(self) -> None:
        r1 = build_pareto_capacity_receipt_v2()
        r2 = build_pareto_capacity_receipt_v2()
        self.assertEqual(r1["sha256"], r2["sha256"])
        self.assertEqual(len(str(r1["sha256"])), 64)

        root = Path(__file__).resolve().parent.parent
        mod_path = root / "src" / "drift_watch" / "cardless_search_pareto_router.py"
        test_path = Path(__file__).resolve()
        lean_path = root / "formal" / "DriftWatchCardlessSearchParetoRouterSoundness.lean"

        for p in (mod_path, test_path, lean_path):
            txt = p.read_text(encoding="utf-8")
            self.assertTrue(verify_zero_ascii36(txt), f"ASCII-36 found in {p.name}")

        for py_p in (mod_path, test_path):
            tree = ast.parse(py_p.read_text(encoding="utf-8"))
            asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(asserts), 0, f"ast.Assert found in {py_p.name}")

        self.assertEqual(normalize_url_path("/v2/../v1/scrape"), "/v1/scrape")
        self.assertEqual(tavily_search_credits("basic"), 1)
        self.assertEqual(tavily_search_credits("advanced"), 2)
        self.assertEqual(tavily_extract_credits(0), 0)
        self.assertEqual(tavily_extract_credits(6), 2)
        self.assertEqual(PROVIDERS_V2_DEC12_2026["firecrawl_v2"].lock80_credits(), 800)


    def test_10_ce5eb2_residual_encoding_semicolon_and_jina_ssrf_hardening(self) -> None:
        enc7 = "%2525252525252e"
        blocked_new = [
            # CE-5EB2-1: Residual multi-round percent-encoding traversal
            f"https://api.firecrawl.dev/v2/{enc7}{enc7}/v1/scrape",
            f"firecrawl:/v2/{enc7}{enc7}/v1/scrape",
            # CE-5EB2-2: RFC 3986 semicolon path-parameter bypass
            "firecrawl:/v2/extract;foo=bar",
            "https://api.firecrawl.dev/v2/extract;foo=bar/sub",
            "https://api.firecrawl.dev/v2/extract;v=1",
            # CE-5EB2-3: Jina Reader embedded target SSRF & non-HTTP scheme
            "https://r.jina.ai/http://169.254.169.254/latest/meta-data/",
            "https://r.jina.ai/http://127.0.0.1:8080/admin",
            "jina:r.jina.ai/http://localhost:8790/internal",
            "https://r.jina.ai/http://[::1]:8000/secret",
            "https://r.jina.ai/http://10.0.0.1/internal",
            "https://r.jina.ai/http://2130706433/admin",
            "https://r.jina.ai/http://0x7f000001/admin",
            "https://r.jina.ai/http://0177.0.0.1/admin",
            "https://r.jina.ai/http://metadata.google.internal/computeMetadata/v1/",
            "https://r.jina.ai/file:///etc/passwd",
            "https://r.jina.ai/http://user:pass@example.com/private",
        ]
        for ep in blocked_new:
            ok, reason = check_endpoint_allowed(ep)
            self.assertFalse(ok, f"Expected BLOCKED for {ep!r}, got ALLOWED ({reason})")

        allowed_new = [
            "https://r.jina.ai/https://example.com/article?q=hello%20world",
            "jina:r.jina.ai/https://docs.firecrawl.dev/rate-limits",
            "https://api.exa.ai/search?q=percent%20encoded%20query",
            "https://r.jina.ai",
            "jina:r.jina.ai",
        ]
        for ep in allowed_new:
            ok, reason = check_endpoint_allowed(ep)
            self.assertTrue(ok, f"Expected ALLOWED for {ep!r}, got {reason}")


if __name__ == "__main__":
    unittest.main()
