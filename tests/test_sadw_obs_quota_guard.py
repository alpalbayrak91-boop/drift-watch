# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit and adversarial red-team test suite for `sadw_obs_quota_guard` (SADW-v1 + SADW-v2)."""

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

    def test_07_clock_skew_immediate_eviction_and_bool_rejection(self) -> None:
        with self.assertRaises(TypeError):
            m.SadwProviderArm("bad", max_slots=True, zombie_ttl_ms=1000, base_value_bps=1000)
        arm = m.SadwProviderArm("modal-gpu", max_slots=2, zombie_ttl_ms=30000, base_value_bps=4000)
        tok = arm.acquire_slot(50000)
        assert tok is not None
        self.assertEqual(arm.available_slots, 1)
        with self.assertRaises(ValueError):
            arm.record_progress(tok, 49999, semantic_units=3)
        self.assertEqual(arm.available_slots, 2)
        self.assertEqual(arm.active_slots, 0)
        self.assertEqual(arm.reap_zombies(49999), [])
        self.assertEqual(arm.clock_skew_quarantines, 1)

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
            a1.observe_outcome(True, 429, now_ms=500)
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

    def test_12_crn_ablation_reproduces_premature_ttl_negative_finding_without_spec_gaming(self) -> None:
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

    def test_15_cx1_external_streak_mutation_blocked(self) -> None:
        arm = m.SadwProviderArm("deepseek-flash", max_slots=4, zombie_ttl_ms=60000, base_value_bps=5000)
        with self.assertRaises(AttributeError):
            arm.http429_streak = 0  # type: ignore[misc]
        with self.assertRaises(AttributeError):
            arm.credit_exhausted = False  # type: ignore[misc]

    def test_16_cx1_half_open_cooldown_recovery_and_single_flight_herd_block(self) -> None:
        a1 = m.SadwProviderArm(
            "deepseek-flash", max_slots=10, zombie_ttl_ms=60000,
            base_value_bps=6000, cooldown_ms=30000, probe_lease_ttl_ms=15000,
        )
        a2 = m.SadwProviderArm(
            "backup-flat", max_slots=10, zombie_ttl_ms=60000,
            base_value_bps=4000, offpeak_eligible=False,
        )
        router = m.SadwZombieOffPeakRouter([a1, a2])
        for _ in range(3):
            a1.observe_outcome(True, 429, now_ms=1000)
        self.assertEqual(a1.cooldown_until_ms, 31000)
        # Before cooldown: locked at -27000
        c0, sc0 = router.select_arm(20000, 2, 1200, 8000, 1)
        self.assertEqual(c0, "backup-flat")
        self.assertEqual(sc0["deepseek-flash"], -27000)

        # At t=31000: 1st call gets HALF_OPEN probe; 2nd and 3rd calls before observe_outcome blocked at -27500
        c1, sc1 = router.select_arm(31000, 2, 1200, 8000, 1)
        self.assertEqual(c1, "deepseek-flash")
        self.assertGreater(sc1["deepseek-flash"], 0)
        self.assertTrue(a1.probe_in_flight)
        ep1 = a1.probe_epoch
        assert ep1 is not None

        c2, sc2 = router.select_arm(31005, 2, 1200, 8000, 1)
        c3, sc3 = router.select_arm(31010, 2, 1200, 8000, 1)
        self.assertEqual(c2, "backup-flat")
        self.assertEqual(c3, "backup-flat")
        self.assertEqual(sc2["deepseek-flash"], -27500)
        self.assertEqual(sc3["deepseek-flash"], -27500)

        # Probe succeeds -> streak resets to 0
        self.assertEqual(a1.observe_outcome(True, 200, now_ms=31500, probe_epoch=ep1), "OK")
        self.assertEqual(a1.http429_streak, 0)
        self.assertFalse(a1.probe_in_flight)

    def test_17_cx1_failed_half_open_probe_and_abandoned_probe_self_heal(self) -> None:
        arm = m.SadwProviderArm(
            "fireworks-flex", max_slots=4, zombie_ttl_ms=60000,
            base_value_bps=5000, cooldown_ms=20000, probe_lease_ttl_ms=10000,
        )
        router = m.SadwZombieOffPeakRouter([arm])
        for _ in range(3):
            arm.observe_outcome(True, 429, now_ms=1000)
        c1, _ = router.select_arm(21000, 2, 1200, 8000, 1)
        self.assertEqual(c1, "fireworks-flex")
        ep1 = arm.probe_epoch
        # Probe fails with HTTP 503 -> streak=4, exponential backoff 40000ms -> cooldown_until=61500
        arm.observe_outcome(True, 503, now_ms=21500, probe_epoch=ep1)
        self.assertEqual(arm.http429_streak, 4)
        self.assertEqual(arm.cooldown_until_ms, 61500)
        c_mid, _ = router.select_arm(50000, 2, 1200, 8000, 1)
        self.assertIsNone(c_mid)

        # At t=61500, acquire probe 2 and abandon it without calling observe_outcome
        c2, _ = router.select_arm(61500, 2, 1200, 8000, 1)
        self.assertEqual(c2, "fireworks-flex")
        stale_ep = arm.probe_epoch
        assert stale_ep is not None
        # After probe_lease_ttl_ms (61500 + 10000 = 71500), probe self-heals to cooldown
        c_expired, sc_exp = router.select_arm(72000, 2, 1200, 8000, 1)
        self.assertIsNone(c_expired)
        self.assertEqual(sc_exp["fireworks-flex"], -27000)
        # Late arrival of stale_ep is rejected cleanly
        self.assertEqual(arm.observe_outcome(True, 200, now_ms=72100, probe_epoch=stale_ep), "STALE_PROBE_EPOCH")
        self.assertEqual(arm.stale_probe_rejections, 1)

    def test_18_cx2_http402_quarantine_and_topup_anti_replay(self) -> None:
        arm = m.SadwProviderArm("mistral-free", max_slots=4, zombie_ttl_ms=60000, base_value_bps=7000)
        self.assertEqual(arm.observe_outcome(True, 402, now_ms=1000), "PAYMENT_REQUIRED_402")
        self.assertTrue(arm.credit_exhausted)
        self.assertEqual(arm.whittle_index_bps(True, 8000, 1, now_ms=9999999), -30000)
        # Late pre-trip 200 OK cannot clear 402 quarantine
        self.assertEqual(arm.observe_outcome(True, 200, now_ms=2000), "QUARANTINED_402")
        self.assertTrue(arm.credit_exhausted)

        # Verified top-up clears quarantine; replaying same tx_id raises ValueError
        self.assertTrue(arm.reset_credit_quarantine("tx-20261202-001", 5_000_000))
        self.assertFalse(arm.credit_exhausted)
        self.assertGreater(arm.whittle_index_bps(True, 8000, 1, now_ms=3000), 0)
        with self.assertRaises(ValueError):
            arm.reset_credit_quarantine("tx-20261202-001", 5_000_000)

    def test_19_cx2_envelope_safe_json_error_vs_benign_null_envelope(self) -> None:
        self.assertEqual(
            m.classify_upstream_http_outcome(200, {"data": "error analysis ok", "error": None}),
            "OK",
        )
        self.assertEqual(
            m.classify_upstream_http_outcome(200, {"status": "FAILED", "result": None}),
            "HTTP200_EMBEDDED_ERROR",
        )
        self.assertEqual(
            m.classify_upstream_http_outcome(200, {"errors": [{"message": "timeout"}]}),
            "HTTP200_EMBEDDED_ERROR",
        )
        self.assertEqual(
            m.classify_upstream_http_outcome(200, {"error": {"code": "insufficient_quota"}}),
            "PAYMENT_REQUIRED_402",
        )

    def test_20_cx2_http200_embedded_error_and_503_trip_circuit_breaker(self) -> None:
        a_bad = m.SadwProviderArm("ocr-200err", max_slots=8, zombie_ttl_ms=60000, base_value_bps=6500)
        a_good = m.SadwProviderArm("ocr-clean", max_slots=8, zombie_ttl_ms=60000, base_value_bps=5000)
        router = m.SadwZombieOffPeakRouter([a_bad, a_good])
        a_bad.observe_outcome(True, 200, {"error": "upstream_timeout"}, now_ms=100)
        a_bad.observe_outcome(True, 503, now_ms=200)
        a_bad.observe_outcome(True, 200, {"status": "TIMED_OUT"}, now_ms=300)
        chosen, scores = router.select_arm(500, 2, 1200, 8000, 1)
        self.assertEqual(scores["ocr-200err"], -27000)
        self.assertEqual(chosen, "ocr-clean")

    def test_21_cx3_flat_rate_provider_offpeak_invariance_and_baseten_canary_suppression(self) -> None:
        flat_ocr = m.SadwProviderArm(
            "deepseek-ocr-flat", max_slots=15, zombie_ttl_ms=60000,
            base_value_bps=5000, offpeak_bonus_bps=2500, offpeak_eligible=False,
        )
        s_off = flat_ocr.whittle_index_bps(True, 8000, 1, now_ms=1000)
        s_peak = flat_ocr.whittle_index_bps(False, 8000, 1, now_ms=1000)
        self.assertEqual(s_off, s_peak)

        draining = m.SadwProviderArm(
            "baseten-l4", max_slots=4, zombie_ttl_ms=60000,
            base_value_bps=6000, offpeak_eligible=False, baseten_draining=True,
        )
        self.assertEqual(draining.whittle_index_bps(False, 8000, 1, is_canary_probe=True), -25000)
        self.assertGreater(draining.whittle_index_bps(False, 8000, 1, is_canary_probe=False), 0)

    def test_22_baseten_scaledown_exact_trajectories_and_ieee754_safety(self) -> None:
        d = 900
        self.assertEqual(m.baseten_scaledown_tail_replica_seconds(0, d, 50), 0)
        self.assertEqual(m.baseten_scaledown_tail_replica_seconds(1, d, 50), 1 * d)
        self.assertEqual(m.baseten_scaledown_tail_replica_seconds(2, d, 50), 3 * d)
        self.assertEqual(m.baseten_scaledown_tail_replica_seconds(3, d, 50), 6 * d)
        self.assertEqual(m.baseten_scaledown_tail_replica_seconds(4, d, 50), 7 * d)
        self.assertEqual(m.baseten_scaledown_tail_replica_seconds(5, d, 50), 11 * d)
        self.assertEqual(m.baseten_scaledown_tail_replica_seconds(6, d, 50), 12 * d)
        self.assertEqual(m.baseten_scaledown_tail_replica_seconds(7, d, 50), 14 * d)
        self.assertEqual(m.baseten_scaledown_tail_replica_seconds(8, d, 50), 15 * d)
        # IEEE-754 trap: math.floor(100 * 0.29) == 28, whereas integer (100 * 29) // 100 == 29 -> 71 left
        self.assertEqual(m.baseten_scaledown_tail_replica_seconds(100, 1, 29, min_replicas=71), 100)
        # Low rate Zeno freedom: R=3, pct=20 -> 3 + 2 + 1 = 6 * d
        self.assertEqual(m.baseten_scaledown_tail_replica_seconds(3, d, 20), 6 * d)
        with self.assertRaises(TypeError):
            m.baseten_scaledown_tail_replica_seconds(True, d, 50)  # type: ignore[arg-type]

    def test_23_runpod_submission_ttl_window_truncation_guard(self) -> None:
        # 45 min queue wait under 60 min TTL leaves only 15 min -> 20 min job truncates
        r_bad = m.runpod_submission_ttl_window_ms(3_600_000, 2_700_000, 1_200_000)
        self.assertEqual(r_bad["remaining_exec_window_ms"], 900_000)
        self.assertFalse(r_bad["can_dispatch"])
        self.assertTrue(r_bad["truncated"])

        r_zero = m.runpod_submission_ttl_window_ms(300_000, 350_000, 10_000)
        self.assertEqual(r_zero["remaining_exec_window_ms"], 0)
        self.assertFalse(r_zero["can_dispatch"])

        r_ok = m.runpod_submission_ttl_window_ms(3_600_000, 600_000, 1_200_000)
        self.assertTrue(r_ok["can_dispatch"])
        self.assertFalse(r_ok["truncated"])
        self.assertEqual(r_ok["slack_ms"], 1_800_000)

    def test_24_elevenlabs_burst_cap_300_and_2x_convex_cost(self) -> None:
        # Pro plan sub_limit=20, active=35, 10 minutes at 80,000 micro-USD/min
        c1 = m.elevenlabs_burst_call_cost_micro_usd(35, 20, 10, 80000)
        self.assertEqual(c1["burst_cap"], 60)
        self.assertEqual(c1["standard_calls"], 20)
        self.assertEqual(c1["burst_calls"], 15)
        self.assertEqual(c1["normalized_call_units"], 50)
        self.assertEqual(c1["total_cost_micro_usd"], 40_000_000)

        # sub_limit=200 capped at 300 for non-enterprise
        c2 = m.elevenlabs_burst_call_cost_micro_usd(340, 200, 5, 80000)
        self.assertEqual(c2["burst_cap"], 300)
        self.assertEqual(c2["admitted_calls"], 300)
        self.assertEqual(c2["rejected_calls"], 40)
        self.assertEqual(c2["burst_calls"], 100)

    def test_25_sadw_v2_multimode_crn_ablation_beats_unpatched_v1(self) -> None:
        res = m.run_sadw_v2_multimode_crn_ablation(seeds=50, steps=120)
        v1 = res["sadw_v1_unpatched"]
        v2 = res["sadw_v2_guarded"]
        self.assertGreater(v2["mean_successes"], v1["mean_successes"] * 4.0)
        self.assertLess(v2["mean_cost_usd"], v1["mean_cost_usd"])
        self.assertEqual(v2["mean_wasted_402_calls"], 1.0)
        self.assertGreater(v1["mean_wasted_402_calls"], 90.0)
        self.assertGreater(v2["mean_flash_recoveries"], 50.0)

    def test_26_cx5_pre_lockout_completion_does_not_hijack_active_half_open_probe(self) -> None:
        a_primary = m.SadwProviderArm(
            'deepseek-flash', max_slots=8, zombie_ttl_ms=60000,
            base_value_bps=6200, cooldown_ms=20000, probe_lease_ttl_ms=15000,
        )
        a_backup = m.SadwProviderArm(
            'backup-ocr', max_slots=8, zombie_ttl_ms=60000,
            base_value_bps=4200, offpeak_eligible=False,
        )
        router = m.SadwZombieOffPeakRouter([a_primary, a_backup])
        for _ in range(3):
            a_primary.observe_outcome(True, 429, now_ms=1000)
        chosen, _ = router.select_arm(21000, 2, 1200, 8000, 1)
        self.assertEqual(chosen, 'deepseek-flash')
        self.assertTrue(a_primary.probe_in_flight)
        ep = a_primary.probe_epoch
        assert ep is not None

        self.assertEqual(
            a_primary.observe_outcome(True, 200, now_ms=21100, probe_epoch=None),
            'PRE_PROBE_COMPLETION_ISOLATED',
        )
        self.assertEqual(
            a_primary.observe_outcome(True, 429, now_ms=21150, probe_epoch=None),
            'PRE_PROBE_COMPLETION_ISOLATED',
        )
        self.assertEqual(a_primary.pre_probe_isolated_completions, 2)
        self.assertTrue(a_primary.probe_in_flight)
        self.assertEqual(a_primary.probe_epoch, ep)
        self.assertGreaterEqual(a_primary.http429_streak, 3)

        c_blocked, sc_blocked = router.select_arm(21200, 2, 1200, 8000, 1)
        self.assertEqual(c_blocked, 'backup-ocr')
        self.assertEqual(sc_blocked['deepseek-flash'], -27500)

        self.assertEqual(
            a_primary.observe_outcome(True, 200, now_ms=21400, probe_epoch=ep),
            'OK',
        )
        self.assertFalse(a_primary.probe_in_flight)
        self.assertEqual(a_primary.http429_streak, 0)

        for _ in range(3):
            a_primary.observe_outcome(True, 429, now_ms=30000)
        chosen2, _ = router.select_arm(50000, 2, 1200, 8000, 1)
        self.assertEqual(chosen2, 'deepseek-flash')
        ep2 = a_primary.probe_epoch
        self.assertEqual(
            a_primary.observe_outcome(True, 432, now_ms=50100, probe_epoch=None),
            'PAYMENT_REQUIRED_402',
        )
        self.assertTrue(a_primary.credit_exhausted)
        self.assertFalse(a_primary.probe_in_flight)
        self.assertEqual(a_primary.whittle_index_bps(True, 8000, 1, now_ms=50200), -30000)
        self.assertEqual(
            a_primary.observe_outcome(True, 200, now_ms=50300, probe_epoch=ep2),
            'STALE_PROBE_EPOCH',
        )

    def test_27_cx6_tavily_http_432_433_quarantine_and_434_flex_rate_limit(self) -> None:
        self.assertEqual(m.classify_upstream_http_outcome(432), 'PAYMENT_REQUIRED_402')
        self.assertEqual(m.classify_upstream_http_outcome(433), 'PAYMENT_REQUIRED_402')
        self.assertEqual(
            m.classify_upstream_http_outcome(200, {'error': {'code': 'usage_limit_exceeded'}}),
            'PAYMENT_REQUIRED_402',
        )
        self.assertEqual(m.classify_upstream_http_outcome(434), 'RATE_LIMIT_429')

        tavily_free = m.SadwProviderArm(
            'tavily-search-free', max_slots=4, zombie_ttl_ms=60000,
            base_value_bps=6400, offpeak_eligible=False, cooldown_ms=30000,
        )
        self.assertEqual(tavily_free.observe_outcome(True, 432, now_ms=1000), 'PAYMENT_REQUIRED_402')
        self.assertTrue(tavily_free.credit_exhausted)
        self.assertEqual(tavily_free.whittle_index_bps(False, 8000, 1, now_ms=2000), -30000)

        tavily_flex = m.SadwProviderArm(
            'tavily-search-flex', max_slots=4, zombie_ttl_ms=60000,
            base_value_bps=6400, offpeak_eligible=False, cooldown_ms=30000,
        )
        for step_t in (100, 200, 300):
            self.assertEqual(tavily_flex.observe_outcome(True, 434, now_ms=step_t), 'RATE_LIMIT_429')
        self.assertEqual(tavily_flex.whittle_index_bps(False, 8000, 1, now_ms=500), -27000)

    def test_28_ci_workflow_wires_all_formal_lean_files_and_zero_ascii36(self) -> None:
        repo_root = pathlib.Path(__file__).resolve().parent.parent
        ci_file = repo_root / '.github' / 'workflows' / 'ci.yml'
        formal_dir = repo_root / 'formal'
        if ci_file.is_file() and formal_dir.is_dir():
            ci_text = ci_file.read_text(encoding='utf-8')
            self.assertNotIn(chr(36), ci_text)
            wired_texts = []
            for lean_path in sorted(formal_dir.glob('*.lean')):
                if ('formal/' + lean_path.name) in ci_text:
                    wired_texts.append(lean_path.read_text(encoding='utf-8'))
            wired_joined = '\n'.join(wired_texts)
            for lean_path in sorted(formal_dir.glob('*.lean')):
                rel_ref = 'formal/' + lean_path.name
                ltxt = lean_path.read_text(encoding='utf-8')
                self.assertNotIn(chr(36), ltxt)
                if rel_ref not in ci_text:
                    axiom_checks = [
                        ln.strip() for ln in ltxt.splitlines()
                        if ln.strip().startswith('#print axioms ')
                    ]
                    self.assertGreater(len(axiom_checks), 0, f'{rel_ref} has no #print axioms checks')
                    for ax_ln in axiom_checks:
                        self.assertIn(ax_ln, wired_joined, f'{ax_ln} from {rel_ref} missing in CI-wired Lean')


    def test_29_cx11_jina_403_linkup_429_exa_402_and_firecrawl_index_429(self) -> None:
        import drift_watch.sadw_obs_quota_guard as m
        self.assertEqual(
            m.classify_upstream_http_outcome(
                403,
                {
                    "code": 403,
                    "name": "InsufficientBalanceError",
                    "message": "Account balance not enough to run this query, please recharge.",
                    "status": 40301,
                },
            ),
            "PAYMENT_REQUIRED_402",
        )
        self.assertEqual(
            m.classify_upstream_http_outcome(403, {"error": {"code": "AUTHZ_INSUFFICIENT_BALANCE"}}),
            "PAYMENT_REQUIRED_402",
        )
        self.assertEqual(
            m.classify_upstream_http_outcome(
                429,
                {
                    "error": {
                        "code": "INSUFFICIENT_FUNDS",
                        "message": "You have run out of credit or you are sending too many concurrent requests",
                    }
                },
            ),
            "PAYMENT_REQUIRED_402",
        )
        self.assertEqual(
            m.classify_upstream_http_outcome(402, {"error": "API_KEY_BUDGET_EXCEEDED"}),
            "PAYMENT_REQUIRED_402",
        )
        self.assertEqual(
            m.classify_upstream_http_outcome(429, {"error": {"code": "INDEX_DAILY_LIMIT"}}),
            "RATE_LIMIT_429",
        )
        jina_arm = m.SadwProviderArm(
            "jina-reader-free", max_slots=4, zombie_ttl_ms=60000,
            base_value_bps=6200, offpeak_eligible=False, cooldown_ms=30000,
        )
        self.assertEqual(
            jina_arm.observe_outcome(
                True,
                403,
                json_body={"name": "InsufficientBalanceError", "message": "Account balance not enough"},
                now_ms=1000,
            ),
            "PAYMENT_REQUIRED_402",
        )
        self.assertTrue(jina_arm.credit_exhausted)
        self.assertEqual(jina_arm.whittle_index_bps(False, 8000, 1, now_ms=2000), -30000)


if __name__ == "__main__":
    unittest.main()
