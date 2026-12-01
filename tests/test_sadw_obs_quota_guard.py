# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit and adversarial red-team test suite for `sadw_obs_quota_guard`."""

from __future__ import annotations

import ast
import inspect
import pathlib
import unittest

try:
    from drift_watch import sadw_obs_quota_guard as m
except ImportError:
    try:
        from tools import is_amahmut_f59978_af459e_sadw_cf_obs_guard as m  # type: ignore[no-redef]
    except ImportError:
        import sadw_obs_quota_guard as m  # type: ignore[no-redef]


FORBIDDEN_PURE_AST_NODES = (
    ast.Call,
    ast.Attribute,
    ast.Subscript,
    ast.For,
    ast.While,
    ast.AsyncFor,
    ast.ListComp,
    ast.SetComp,
    ast.DictComp,
    ast.GeneratorExp,
    ast.FloorDiv,
    ast.Div,
    ast.Mod,
)


class TestSadwObsQuotaGuard(unittest.TestCase):
    def test_01_zero_ascii36_in_module_and_tests(self) -> None:
        mod_text = pathlib.Path(m.__file__).read_text(encoding="utf-8")
        test_text = pathlib.Path(__file__).read_text(encoding="utf-8")
        self.assertNotIn(chr(36), mod_text)
        self.assertNotIn(chr(36), test_text)

    def test_02_pure_ast_co_names_and_zero_forbidden_nodes(self) -> None:
        for fn in (m.sadw_obs_zero_cash_bin_gate_bps, m.sadw_obs_zero_cash_gate_bps):
            self.assertEqual(fn.__code__.co_names, ())
            src = inspect.getsource(fn)
            tree = ast.parse(src)
            for node in ast.walk(tree):
                self.assertFalse(
                    isinstance(node, FORBIDDEN_PURE_AST_NODES),
                    f"Forbidden AST node {type(node).__name__} in {fn.__name__}",
                )

    def test_03_guard_rejection_codes_and_precedence(self) -> None:
        self.assertEqual(m.sadw_obs_zero_cash_bin_gate_bps(True, 5, 5, 1, 0), -35000)
        self.assertEqual(m.sadw_obs_zero_cash_bin_gate_bps(5, 5, 5, True, 0), -35000)
        self.assertEqual(m.sadw_obs_zero_cash_gate_bps(8000, False, 8000, 1, 0), -35000)
        self.assertEqual(m.sadw_obs_zero_cash_bin_gate_bps(-1, 5, 5, 1, 0), -31000)
        self.assertEqual(m.sadw_obs_zero_cash_bin_gate_bps(5, 11, 5, 1, 0), -31000)
        self.assertEqual(m.sadw_obs_zero_cash_gate_bps(10001, 5000, 5000, 1, 0), -31000)
        self.assertEqual(m.sadw_obs_zero_cash_bin_gate_bps(8, 8, 8, 0, 0), -29000)
        self.assertEqual(m.sadw_obs_zero_cash_bin_gate_bps(8, 8, 1, 1, 0), -28000)
        self.assertEqual(m.sadw_obs_zero_cash_gate_bps(8000, 8000, 1999, 1, 0), -28000)
        self.assertEqual(m.sadw_obs_zero_cash_bin_gate_bps(8, 8, 8, 1, 3), -27000)

    def test_04_exhaustive_grid_positivity_monotonicity_and_supermodularity(self) -> None:
        admitted_scores = []
        for s in (0, 1, 2):
            for b0 in range(11):
                for b1 in range(11):
                    for b2 in range(2, 11):
                        val = m.sadw_obs_zero_cash_bin_gate_bps(b0, b1, b2, 1, s)
                        admitted_scores.append(val)
                        if b0 < 10:
                            self.assertGreater(
                                m.sadw_obs_zero_cash_bin_gate_bps(b0 + 1, b1, b2, 1, s), val
                            )
                        if b1 < 10:
                            self.assertGreater(
                                m.sadw_obs_zero_cash_bin_gate_bps(b0, b1 + 1, b2, 1, s), val
                            )
                        if b2 < 10:
                            self.assertGreater(
                                m.sadw_obs_zero_cash_bin_gate_bps(b0, b1, b2 + 1, 1, s), val
                            )
                        if s < 2:
                            self.assertLess(
                                m.sadw_obs_zero_cash_bin_gate_bps(b0, b1, b2, 1, s + 1), val
                            )
                        if b0 < 10 and b1 < 10:
                            d01 = (
                                m.sadw_obs_zero_cash_bin_gate_bps(b0 + 1, b1 + 1, b2, 1, s)
                                - m.sadw_obs_zero_cash_bin_gate_bps(b0 + 1, b1, b2, 1, s)
                                - m.sadw_obs_zero_cash_bin_gate_bps(b0, b1 + 1, b2, 1, s)
                                + val
                            )
                            self.assertEqual(d01, 12)
                        if b1 < 10 and b2 < 10:
                            d12 = (
                                m.sadw_obs_zero_cash_bin_gate_bps(b0, b1 + 1, b2 + 1, 1, s)
                                - m.sadw_obs_zero_cash_bin_gate_bps(b0, b1 + 1, b2, 1, s)
                                - m.sadw_obs_zero_cash_bin_gate_bps(b0, b1, b2 + 1, 1, s)
                                + val
                            )
                            self.assertEqual(d12, 10)
                        if b0 < 10 and b2 < 10:
                            d02 = (
                                m.sadw_obs_zero_cash_bin_gate_bps(b0 + 1, b1, b2 + 1, 1, s)
                                - m.sadw_obs_zero_cash_bin_gate_bps(b0 + 1, b1, b2, 1, s)
                                - m.sadw_obs_zero_cash_bin_gate_bps(b0, b1, b2 + 1, 1, s)
                                + val
                            )
                            self.assertEqual(d02, 10)
        self.assertEqual(len(admitted_scores), 3267)
        self.assertEqual(min(admitted_scores), 340)
        self.assertEqual(max(admitted_scores), 10000)

    def test_05_deepseek_offpeak_133h_week_schedule_and_midnight_wrap(self) -> None:
        offpeak_hours = 0
        for wd in range(7):
            for hr in range(24):
                if m.is_deepseek_offpeak_utc(wd, hr * 60):
                    offpeak_hours += 1
        self.assertEqual(offpeak_hours, 133)
        self.assertFalse(m.is_deepseek_offpeak_utc(0, 90))
        self.assertFalse(m.is_deepseek_offpeak_utc(4, 420))
        self.assertTrue(m.is_deepseek_offpeak_utc(5, 90))
        self.assertTrue(m.is_window_offpeak_utc(1020, 990, 30))
        self.assertTrue(m.is_window_offpeak_utc(15, 990, 30))
        self.assertFalse(m.is_window_offpeak_utc(600, 990, 30))

    def test_06_zombie_reaper_sse_keepalive_and_epoch_fenced_cas(self) -> None:
        arm = m.SadwProviderArm("deepseek-ocr", max_slots=2, zombie_ttl_ms=30000, base_value_bps=4000, max_lifetime_ms=70000)
        tok1 = arm.acquire_slot(1000)
        self.assertIsNotNone(tok1)
        assert tok1 is not None
        self.assertFalse(arm.record_progress(tok1, 20000, semantic_units=0))
        self.assertEqual(arm.reap_zombies(31000), [tok1])
        self.assertEqual(arm.available_slots, 2)
        self.assertFalse(arm.release_slot(tok1))
        self.assertEqual(arm.available_slots, 2)

        tok2 = arm.acquire_slot(40000)
        assert tok2 is not None
        for step_ms in (60000, 80000, 100000):
            self.assertTrue(arm.record_progress(tok2, step_ms, semantic_units=1))
        self.assertEqual(arm.reap_zombies(110000), [tok2])

    def test_07_clock_skew_quarantine_and_bool_rejection(self) -> None:
        with self.assertRaises(TypeError):
            m.SadwProviderArm("bad", max_slots=True, zombie_ttl_ms=1000, base_value_bps=1000)
        arm = m.SadwProviderArm("modal-gpu", max_slots=2, zombie_ttl_ms=30000, base_value_bps=4000)
        tok = arm.acquire_slot(50000)
        assert tok is not None
        with self.assertRaises(ValueError):
            arm.record_progress(tok, 49999, semantic_units=3)
        self.assertEqual(arm.reap_zombies(49999), [tok])
        self.assertEqual(arm.clock_skew_quarantines, 2)

    def test_08_http200_embedded_ocr_error_and_right_censored_429(self) -> None:
        self.assertEqual(
            m.classify_upstream_http_outcome(200, {"error": {"code": "gateway_timeout_error"}}),
            "HTTP200_EMBEDDED_ERROR",
        )
        arm = m.SadwProviderArm("fireworks-flex", max_slots=4, zombie_ttl_ms=60000, base_value_bps=5000)
        h0 = arm.hazard_429_bps
        self.assertEqual(arm.observe_outcome(True, 429), "RATE_LIMIT_429")
        h1 = arm.hazard_429_bps
        self.assertGreater(h1, h0)
        for _ in range(10):
            self.assertEqual(arm.observe_outcome(False), "CENSORED_IDLE")
        self.assertEqual(arm.hazard_429_bps, h1)

    def test_09_router_whittle_selection_and_fail_closed_persist(self) -> None:
        a1 = m.SadwProviderArm("deepseek", max_slots=15, zombie_ttl_ms=180000, base_value_bps=5200)
        a2 = m.SadwProviderArm("fireworks", max_slots=15, zombie_ttl_ms=180000, base_value_bps=4800)
        router = m.SadwZombieOffPeakRouter([a1, a2])
        best_ok, _ = router.select_arm(0, 2, 1200, 8000, 1)
        self.assertEqual(best_ok, "deepseek")
        for _ in range(3):
            a1.observe_outcome(True, 429)
        best_after_429, scores = router.select_arm(1000, 2, 1200, 8000, 1)
        self.assertEqual(scores["deepseek"], -27000)
        self.assertEqual(best_after_429, "fireworks")
        best_leak, scores_leak = router.select_arm(2000, 2, 1200, 8000, 0)
        self.assertIsNone(best_leak)
        self.assertEqual(scores_leak["fireworks"], -29000)

    def test_10_cloudflare_32gib_stepdown_schedule(self) -> None:
        g = m.CloudflareObservabilityGuard
        self.assertEqual(g.recommended_sampling_rate_bps(0, 1), 1000)
        self.assertEqual(g.recommended_sampling_rate_bps(16383, 1), 1000)
        self.assertEqual(g.recommended_sampling_rate_bps(16384, 1), 250)
        self.assertEqual(g.recommended_sampling_rate_bps(26213, 1), 250)
        self.assertEqual(g.recommended_sampling_rate_bps(26214, 1), 100)
        self.assertEqual(g.recommended_sampling_rate_bps(30719, 1), 100)
        self.assertEqual(g.recommended_sampling_rate_bps(30720, 1), 0)
        self.assertEqual(g.recommended_sampling_rate_bps(1000, 0), 0)
        self.assertGreaterEqual(g.lock80_headroom_bps(26214), 2000)
        self.assertLess(g.lock80_headroom_bps(26215), 2000)

    def test_11_wrangler_toml_safe_render_and_redteam_bypasses(self) -> None:
        safe_toml = m.CloudflareObservabilityGuard.render_safe_observability_toml(1000, "otel-logs-sink")
        res_safe = m.CloudflareObservabilityGuard.audit_wrangler_toml(safe_toml)
        self.assertTrue(res_safe["compliant"], res_safe["violations"])
        self.assertEqual(res_safe["obs_persist_off_flag"], 1)

        bad_missing_persist = (
            "[observability]\nenabled = true\nhead_sampling_rate = 0.10\n"
            "[observability.logs]\nenabled = true\nhead_sampling_rate = 0.10\ninvocation_logs = false\n"
            "[observability.traces]\nenabled = false\n"
        )
        r1 = m.CloudflareObservabilityGuard.audit_wrangler_toml(bad_missing_persist)
        self.assertFalse(r1["compliant"])
        self.assertIn("LOGS_PERSIST_NOT_FALSE:root.observability.logs.persist", r1["violations"])

        bad_env_override = safe_toml + (
            "\n[env.production.observability.traces]\nenabled = true\ndestinations = [\"otel-prod\"]\n"
        )
        r2 = m.CloudflareObservabilityGuard.audit_wrangler_toml(bad_env_override)
        self.assertFalse(r2["compliant"])
        self.assertIn("TRACES_PERSIST_NOT_FALSE:env.production.observability.traces.persist", r2["violations"])
        self.assertIn("LOGS_PERSIST_DEFAULT_TRUE:env.production.observability.logs_missing", r2["violations"])

        for bad_rate in ("nan", "inf", "-0.1", "1.2", "true"):
            r_nan = m.CloudflareObservabilityGuard.audit_wrangler_toml(
                f"[observability]\nenabled = false\nhead_sampling_rate = {bad_rate}\n"
                "[observability.logs]\nenabled = false\n[observability.traces]\nenabled = false\n"
            )
            self.assertFalse(r_nan["compliant"], bad_rate)

        bad_root_persist = (
            "[observability]\nenabled = true\npersist = false\n"
            "[observability.logs]\nenabled = false\n[observability.traces]\nenabled = false\n"
        )
        r3 = m.CloudflareObservabilityGuard.audit_wrangler_toml(bad_root_persist)
        self.assertIn("SCHEMA_INVALID_ROOT_KEY:root.observability.persist", r3["violations"])

    def test_12_crn_ablation_reproduces_premature_ttl_negative_finding(self) -> None:
        summary = m.run_sadw_crn_ablation(seeds=40, steps=90)
        sadw = summary["sadw_v1_fenced_180s"]
        premature = summary["premature_ttl_60s"]
        static = summary["static_no_reaper"]
        self.assertEqual(sadw["overflow_steps"], 0.0)
        self.assertLess(sadw["mean_cost_usd"], static["mean_cost_usd"])
        self.assertLess(sadw["mean_cost_usd"], premature["mean_cost_usd"])
        self.assertGreater(premature["http429"], sadw["http429"])

    def test_13_live_wrangler_toml_and_edge_mirror_persist_shield(self) -> None:
        repo_root = pathlib.Path(__file__).resolve().parent.parent
        wrangler_file = repo_root / "wrangler.toml"
        if wrangler_file.is_file():
            audit = m.CloudflareObservabilityGuard.audit_wrangler_toml(
                wrangler_file.read_text(encoding="utf-8")
            )
            self.assertTrue(audit["compliant"], audit["violations"])
            self.assertEqual(audit["obs_persist_off_flag"], 1)
        edge_file = repo_root / "server" / "drift_watch_edge_mirror.py"
        if edge_file.is_file():
            import importlib.util
            spec = importlib.util.spec_from_file_location("dw_edge_mirror_chk", edge_file)
            assert spec is not None and spec.loader is not None
            mod = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(mod)
            shield = mod.parse_observability_shield(wrangler_file)
            self.assertTrue(shield["shield_compliant"], shield)
            self.assertIs(shield["logs_persist"], False)
            self.assertIs(shield["traces_persist"], False)
            self.assertEqual(shield["logs_destinations"], ["otel-logs-sink"])

    def test_14_py310_fallback_toml_parser_parity(self) -> None:
        import sys
        saved = sys.modules.get("tomllib", "__MISSING__")
        try:
            sys.modules["tomllib"] = None  # type: ignore[assignment]
            safe_toml = m.CloudflareObservabilityGuard.render_safe_observability_toml(
                1000, "otel-logs-sink"
            )
            res = m.CloudflareObservabilityGuard.audit_wrangler_toml(safe_toml)
            self.assertTrue(res["compliant"], res["violations"])
            bad = safe_toml + "\n[env.staging.observability.logs]\nenabled = true\n"
            res_bad = m.CloudflareObservabilityGuard.audit_wrangler_toml(bad)
            self.assertFalse(res_bad["compliant"])
        finally:
            if saved == "__MISSING__":
                sys.modules.pop("tomllib", None)
            else:
                sys.modules["tomllib"] = saved


if __name__ == "__main__":
    unittest.main()
