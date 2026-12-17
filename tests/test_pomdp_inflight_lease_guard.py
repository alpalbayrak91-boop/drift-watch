# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Comprehensive unit tests for POMDP In-Flight Lease, Auto-Expire Settlement & Sovereign GPU Guard."""

from __future__ import annotations

import ast
from pathlib import Path
import unittest

from drift_watch.pomdp_inflight_lease_guard import (
    CloudCapEnforcementMode,
    PomdpInflightLeaseTracker,
    VERIFIED_SOVEREIGN_CLOUD_SPECS,
    audit_cloud_orphan_leak,
    compute_effective_remaining,
    compute_rfc9110_304_settlement,
    evaluate_sovereign_gpu_circuit_breaker,
    pomdp_inflight_lease_gate6_bps,
    simulate_concurrent_stale_header_burst,
    verify_pomdp_guard_ast_and_opsec,
)


class TestPomdpInflightLeaseGuard(unittest.TestCase):
    """26 deterministic tests covering stale headers, auto-expire settle, 304 re-credit, GPU leaks & AST."""

    def test_01_effective_remaining_exact_and_clamped(self) -> None:
        self.assertEqual(compute_effective_remaining(100, 25, 10), 65)
        self.assertEqual(compute_effective_remaining(10, 8, 5), 0)
        self.assertEqual(compute_effective_remaining(0, 0, 0), 0)

    def test_02_strict_integer_validation_rejects_bool_and_negatives(self) -> None:
        with self.assertRaises(ValueError):
            compute_effective_remaining(True, 0, 0)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            compute_effective_remaining(10, -1, 0)
        with self.assertRaises(ValueError):
            compute_effective_remaining(10, 0, False)  # type: ignore[arg-type]

    def test_03_concurrent_stale_header_burst_prevents_429(self) -> None:
        tracker = PomdpInflightLeaseTracker(
            provider_id="github_rest",
            initial_r_obs=6,
            safety_floor=2,
            default_lease_ttl_ms=10_000,
        )
        admitted = []
        blocked = []
        for i in range(10):
            dec = tracker.acquire_lease(f"req_{i}", 1, now_ms=1_000)
            if dec.admitted:
                admitted.append(dec)
            else:
                blocked.append(dec)

        self.assertEqual(len(admitted), 4)
        self.assertEqual(len(blocked), 6)
        self.assertEqual(tracker.reserved_inflight, 4)
        self.assertEqual(tracker.effective_remaining(), 0)
        self.assertEqual(tracker.prevented_stale_429_bursts, 6)
        for b in blocked:
            self.assertEqual(b.reason, "BLOCKED_STALE_HEADER_INFLIGHT_GUARD")

    def test_04_monotonic_header_epoch_ignores_out_of_order_packets(self) -> None:
        tracker = PomdpInflightLeaseTracker(
            provider_id="groq_chat",
            initial_r_obs=50,
            safety_floor=5,
            initial_header_epoch_ms=2_000,
        )
        self.assertEqual(tracker.observe_ratelimit_header(18, 2_500), 13)
        self.assertEqual(tracker.observe_ratelimit_header(49, 2_100), 13)
        self.assertEqual(tracker.r_obs, 18)
        self.assertEqual(tracker.observed_header_epoch_ms, 2_500)

    def test_05_expire_stale_leases_reclaims_headroom_at_boundary(self) -> None:
        tracker = PomdpInflightLeaseTracker(
            provider_id="openalex",
            initial_r_obs=10,
            safety_floor=2,
            default_lease_ttl_ms=5_000,
        )
        d1 = tracker.acquire_lease("L1", 3, now_ms=1_000, ttl_ms=4_000)
        d2 = tracker.acquire_lease("L2", 4, now_ms=1_000, ttl_ms=9_000)
        self.assertTrue(d1.admitted and d2.admitted)
        self.assertEqual(tracker.effective_remaining(), 1)

        self.assertEqual(len(tracker.expire_stale_leases(4_999)), 0)
        self.assertEqual(tracker.reserved_inflight, 7)

        evicted = tracker.expire_stale_leases(5_000)
        self.assertEqual(len(evicted), 1)
        self.assertEqual(evicted[0].lease_id, "L1")
        self.assertEqual(tracker.reserved_inflight, 4)
        self.assertEqual(tracker.effective_remaining(), 4)
        self.assertEqual(tracker.expired_reclaimed_leases, 1)
        self.assertEqual(tracker.expired_reclaimed_units, 3)

    def test_06_acquire_lease_auto_expires_timed_out_workers(self) -> None:
        tracker = PomdpInflightLeaseTracker(
            provider_id="crossref",
            initial_r_obs=4,
            safety_floor=1,
            default_lease_ttl_ms=2_000,
        )
        self.assertTrue(tracker.acquire_lease("stuck_worker", 3, now_ms=100).admitted)
        self.assertFalse(tracker.acquire_lease("next_worker", 1, now_ms=500).admitted)
        recovered = tracker.acquire_lease("next_worker", 3, now_ms=2_100)
        self.assertTrue(recovered.admitted)
        self.assertEqual(tracker.active_lease_count, 1)

    def test_07_duplicate_and_unknown_lease_guards(self) -> None:
        tracker = PomdpInflightLeaseTracker("api", initial_r_obs=10)
        self.assertTrue(tracker.acquire_lease("dup_id", 2, now_ms=10).admitted)
        dup = tracker.acquire_lease("dup_id", 1, now_ms=11)
        self.assertFalse(dup.admitted)
        self.assertEqual(dup.reason, "BLOCKED_DUPLICATE_LEASE_ID")
        with self.assertRaises(KeyError):
            tracker.settle_lease("missing_id", 200, now_ms=20)

    def test_08_rfc9110_304_settlement_recredits_full_quota(self) -> None:
        next_obs, billed, recred = compute_rfc9110_304_settlement(50, 4, 304, True)
        self.assertEqual((next_obs, billed, recred), (50, 0, 4))

        tracker = PomdpInflightLeaseTracker("github_etag", initial_r_obs=10, safety_floor=2)
        dec = tracker.acquire_lease("etag_1", 5, now_ms=100, etag="\"abc123\"")
        self.assertTrue(dec.admitted)
        self.assertEqual(tracker.effective_remaining(), 3)

        out = tracker.settle_lease("etag_1", 304, now_ms=220)
        self.assertEqual(out.billed_units, 0)
        self.assertEqual(out.recredited_units, 5)
        self.assertEqual(out.updated_r_obs, 10)
        self.assertEqual(out.r_eff_after, 8)
        self.assertFalse(out.was_auto_expired)
        self.assertEqual(tracker.recredited_304_units, 5)

    def test_09_http_200_settlement_preserves_belief_invariance(self) -> None:
        tracker = PomdpInflightLeaseTracker("openai_sync", initial_r_obs=20, safety_floor=3)
        dec = tracker.acquire_lease("call_200", 6, now_ms=100)
        self.assertTrue(dec.admitted)
        r_eff_during_flight = tracker.effective_remaining()
        self.assertEqual(r_eff_during_flight, 11)

        out = tracker.settle_lease("call_200", 200, now_ms=300)
        self.assertEqual(out.billed_units, 6)
        self.assertEqual(out.recredited_units, 0)
        self.assertEqual(out.updated_r_obs, 14)
        self.assertEqual(out.reserved_inflight_after, 0)
        self.assertEqual(out.r_eff_after, r_eff_during_flight)

    def test_10_interleaved_304_and_200_multi_worker_conservation(self) -> None:
        tracker = PomdpInflightLeaseTracker("scholarly_api", initial_r_obs=15, safety_floor=3)
        for idx in range(4):
            self.assertTrue(
                tracker.acquire_lease(f"m_{idx}", 3, now_ms=100, etag=f"\"e{idx}\"").admitted
            )
        self.assertEqual(tracker.effective_remaining(), 0)

        tracker.settle_lease("m_0", 304, now_ms=200)
        tracker.settle_lease("m_1", 200, now_ms=210)
        tracker.settle_lease("m_2", 304, now_ms=220)
        tracker.settle_lease("m_3", 200, now_ms=230)

        self.assertEqual(tracker.settled_billed_units, 6)
        self.assertEqual(tracker.recredited_304_units, 6)
        self.assertEqual(tracker.r_obs, 9)
        self.assertEqual(tracker.reserved_inflight, 0)
        self.assertEqual(tracker.effective_remaining(), 6)

    def test_11_soft_alert_only_providers_fail_closed_without_killswitch(self) -> None:
        for pid in (
            "hetzner_cloud",
            "scaleway_elements",
            "digitalocean_droplets",
            "ovh_public_cloud",
            "fly_io",
        ):
            verdict = evaluate_sovereign_gpu_circuit_breaker(
                pid,
                accrued_micro_usd=0,
                inflight_micro_usd=0,
                job_worst_case_micro_usd=100_000,
                voucher_budget_micro_usd=10_000_000,
                local_kill_switch_armed=False,
                zero_card_overage_policy=True,
            )
            self.assertFalse(verdict.allowed, msg=pid)
            self.assertEqual(verdict.reason, "BLOCKED_SOFT_ALERT_ONLY_NO_HARD_CAP")
            self.assertEqual(verdict.enforcement_mode, CloudCapEnforcementMode.SOFT_ALERT_ONLY)

    def test_12_hard_stop_providers_admit_within_cap_and_block_over_cap(self) -> None:
        ok = evaluate_sovereign_gpu_circuit_breaker(
            "aws_free_plan",
            accrued_micro_usd=50_000_000,
            inflight_micro_usd=20_000_000,
            job_worst_case_micro_usd=30_000_000,
            voucher_budget_micro_usd=100_000_000,
            local_kill_switch_armed=False,
        )
        self.assertTrue(ok.allowed)
        self.assertEqual(ok.reason, "ALLOWED_HARD_STOP_BACKED")

        over = evaluate_sovereign_gpu_circuit_breaker(
            "railway_usage_limit",
            accrued_micro_usd=4_500_000,
            inflight_micro_usd=400_000,
            job_worst_case_micro_usd=200_000,
            voucher_budget_micro_usd=5_000_000,
        )
        self.assertFalse(over.allowed)
        self.assertEqual(over.reason, "BLOCKED_HARD_STOP_BUDGET_EXCEEDED")

    def test_13_hetzner_orphan_primary_ip_leak_quarantined(self) -> None:
        audit = audit_cloud_orphan_leak("hetzner_cloud", orphan_primary_ips=2, orphan_block_gb=40)
        self.assertTrue(audit.has_orphan_leak)
        self.assertGreater(audit.hourly_leak_micro_usd, 0)
        self.assertTrue(any("DELETE_ORPHAN_PRIMARY_IPS" in s for s in audit.remediation_steps))

        verdict = evaluate_sovereign_gpu_circuit_breaker(
            "hetzner_cloud",
            accrued_micro_usd=100_000,
            inflight_micro_usd=0,
            job_worst_case_micro_usd=200_000,
            voucher_budget_micro_usd=50_000_000,
            local_kill_switch_armed=True,
            orphan_primary_ips=1,
        )
        self.assertFalse(verdict.allowed)
        self.assertEqual(verdict.reason, "BLOCKED_ORPHAN_IP_OR_VOLUME_BILLING_LEAK")

    def test_14_scaleway_and_digitalocean_powered_off_compute_leak_detected(self) -> None:
        for pid in ("scaleway_elements", "digitalocean_droplets"):
            verdict = evaluate_sovereign_gpu_circuit_breaker(
                pid,
                accrued_micro_usd=0,
                inflight_micro_usd=0,
                job_worst_case_micro_usd=500_000,
                voucher_budget_micro_usd=100_000_000,
                local_kill_switch_armed=True,
                instance_powered_off=True,
            )
            self.assertFalse(verdict.allowed, msg=pid)
            self.assertTrue(verdict.orphan_audit.compute_powered_off_still_billed)
            self.assertEqual(verdict.reason, "BLOCKED_ORPHAN_IP_OR_VOLUME_BILLING_LEAK")

    def test_15_armed_soft_alert_enforces_lock80_ceiling(self) -> None:
        allowed = evaluate_sovereign_gpu_circuit_breaker(
            "scaleway_elements",
            accrued_micro_usd=5_000_000,
            inflight_micro_usd=2_000_000,
            job_worst_case_micro_usd=1_000_000,
            voucher_budget_micro_usd=10_000_000,
            local_kill_switch_armed=True,
        )
        self.assertTrue(allowed.allowed)
        self.assertEqual(allowed.effective_ceiling_micro_usd, 8_000_000)

        blocked = evaluate_sovereign_gpu_circuit_breaker(
            "scaleway_elements",
            accrued_micro_usd=5_000_000,
            inflight_micro_usd=2_000_000,
            job_worst_case_micro_usd=1_000_001,
            voucher_budget_micro_usd=10_000_000,
            local_kill_switch_armed=True,
        )
        self.assertFalse(blocked.allowed)
        self.assertEqual(blocked.reason, "BLOCKED_SOFT_ALERT_LOCK80_CEILING")

    def test_16_unknown_cloud_provider_fails_closed(self) -> None:
        verdict = evaluate_sovereign_gpu_circuit_breaker(
            "unverified_mystery_gpu_cloud",
            accrued_micro_usd=0,
            inflight_micro_usd=0,
            job_worst_case_micro_usd=1_000,
            voucher_budget_micro_usd=10_000_000,
            local_kill_switch_armed=True,
        )
        self.assertFalse(verdict.allowed)
        self.assertEqual(verdict.reason, "BLOCKED_UNKNOWN_PROVIDER_FAIL_CLOSED")
        self.assertIn("netcup_fixed_contract", VERIFIED_SOVEREIGN_CLOUD_SPECS)

    def test_17_pure_ast_gate6_zero_co_names_and_zero_forbidden_ops(self) -> None:
        audit = verify_pomdp_guard_ast_and_opsec()
        self.assertEqual(audit["co_names"], ())
        self.assertEqual(audit["forb_ast_count"], 0)
        self.assertEqual(audit["forb_ops_count"], 0)
        self.assertEqual(audit["module_div_mod_float_count"], 0)
        self.assertEqual(audit["chr36_count"], 0)
        self.assertEqual(pomdp_inflight_lease_gate6_bps.__code__.co_names, ())

    def test_18_pure_ast_gate6_rejects_booleans_floats_and_out_of_range(self) -> None:
        self.assertEqual(pomdp_inflight_lease_gate6_bps(True, 90, 90, 90, 90, 90), -31000)  # type: ignore[arg-type]
        self.assertEqual(pomdp_inflight_lease_gate6_bps(90, False, 90, 90, 90, 90), -31000)  # type: ignore[arg-type]
        self.assertEqual(pomdp_inflight_lease_gate6_bps(90, 90, None, 90, 90, 90), -31000)  # type: ignore[arg-type]
        self.assertEqual(pomdp_inflight_lease_gate6_bps(80.0, 90, 90, 90, 90, 90), -31000)  # type: ignore[arg-type]
        self.assertEqual(pomdp_inflight_lease_gate6_bps(-1, 90, 90, 90, 90, 90), -31000)
        self.assertEqual(pomdp_inflight_lease_gate6_bps(101, 90, 90, 90, 90, 90), -31000)

    def test_19_pure_ast_gate6_separation_at_least_92000_bps(self) -> None:
        sub_scores = [
            pomdp_inflight_lease_gate6_bps(59, 100, 100, 100, 100, 100),
            pomdp_inflight_lease_gate6_bps(100, 59, 100, 100, 100, 100),
            pomdp_inflight_lease_gate6_bps(100, 100, 59, 100, 100, 100),
            pomdp_inflight_lease_gate6_bps(100, 100, 100, 59, 100, 100),
            pomdp_inflight_lease_gate6_bps(100, 100, 100, 100, 59, 100),
            pomdp_inflight_lease_gate6_bps(100, 100, 100, 100, 100, 59),
        ]
        for s in sub_scores:
            self.assertEqual(s, -27000)
        min_pass = pomdp_inflight_lease_gate6_bps(60, 60, 60, 60, 60, 60)
        max_pass = pomdp_inflight_lease_gate6_bps(100, 100, 100, 100, 100, 100)
        self.assertEqual(min_pass, 65000)
        self.assertEqual(max_pass, 117800)
        self.assertGreaterEqual(min_pass - max(sub_scores), 92000)

    def test_20_pure_ast_gate6_k6_supermodularity_all_15_pairs(self) -> None:
        base = [72, 75, 78, 80, 84, 88]
        for i in range(6):
            for j in range(i + 1, 6):
                v00 = list(base)
                v10 = list(base)
                v01 = list(base)
                v11 = list(base)
                v10[i] += 1
                v01[j] += 1
                v11[i] += 1
                v11[j] += 1
                mixed_diff = (
                    pomdp_inflight_lease_gate6_bps(*v11)
                    - pomdp_inflight_lease_gate6_bps(*v10)
                    - pomdp_inflight_lease_gate6_bps(*v01)
                    + pomdp_inflight_lease_gate6_bps(*v00)
                )
                self.assertEqual(mixed_diff, 2)

    def test_21_crn_simulation_eliminates_concurrent_429_bursts(self) -> None:
        res = simulate_concurrent_stale_header_burst(
            n_seeds=80,
            server_capacity=10,
            concurrent_workers=18,
            safety_floor=2,
        )
        self.assertEqual(res["pomdp_429_total"], 0)
        self.assertGreater(res["naive_429_total"], 100)
        self.assertGreater(res["pomdp_304_recredited_total"], 0)

    def test_22_zero_ascii_36_across_module_tests_and_lean_proof(self) -> None:
        repo_root = Path(__file__).resolve().parents[1]
        targets = [
            repo_root / "src" / "drift_watch" / "pomdp_inflight_lease_guard.py",
            repo_root / "tests" / "test_pomdp_inflight_lease_guard.py",
            repo_root / "formal" / "DriftWatchPomdpInflightLeaseSoundness.lean",
        ]
        for path in targets:
            self.assertTrue(path.is_file(), msg=f"Missing expected file: {path}")
            raw = path.read_bytes()
            self.assertEqual(raw.count(bytes([36])), 0, msg=f"ASCII-36 violation in {path}")

    def test_23_settle_lease_auto_expires_stale_sibling_headroom(self) -> None:
        tracker = PomdpInflightLeaseTracker(
            provider_id="groq_qwen",
            initial_r_obs=12,
            safety_floor=2,
            default_lease_ttl_ms=5_000,
        )
        # Sibling stale_a expires at 3_000; active_b expires at 9_000
        self.assertTrue(tracker.acquire_lease("stale_a", 4, now_ms=1_000, ttl_ms=2_000).admitted)
        self.assertTrue(tracker.acquire_lease("active_b", 3, now_ms=1_000, ttl_ms=8_000, etag="\"e\"").admitted)
        self.assertEqual(tracker.reserved_inflight, 7)
        self.assertEqual(tracker.effective_remaining(), 3)

        # Settling active_b at now_ms=3_500 must auto-expire stale_a simultaneously (Lean t13)
        out = tracker.settle_lease("active_b", 304, now_ms=3_500)
        self.assertFalse(out.was_auto_expired)
        self.assertEqual(out.reserved_inflight_after, 0)
        self.assertEqual(out.r_eff_after, 10)
        self.assertEqual(tracker.expired_reclaimed_leases, 1)
        self.assertEqual(tracker.expired_reclaimed_units, 4)

    def test_24_late_settle_after_ttl_expiry_idempotent_inflight_no_underflow(self) -> None:
        tracker = PomdpInflightLeaseTracker(
            provider_id="openrouter_free",
            initial_r_obs=10,
            safety_floor=1,
            default_lease_ttl_ms=2_000,
        )
        self.assertTrue(tracker.acquire_lease("slow_req", 4, now_ms=100, ttl_ms=1_000).admitted)
        self.assertTrue(tracker.acquire_lease("live_req", 3, now_ms=100, ttl_ms=9_000).admitted)
        self.assertEqual(tracker.reserved_inflight, 7)

        # Explicit or implicit expiry at 1_500 reclaims slow_req's 4 units once -> inflight=3
        self.assertEqual(len(tracker.expire_stale_leases(1_500)), 1)
        self.assertEqual(tracker.reserved_inflight, 3)

        # Late HTTP 200 arrival for slow_req at 1_800 must NOT deduct 4 a second time from live_req (Lean t14)
        late_out = tracker.settle_lease("slow_req", 200, now_ms=1_800)
        self.assertTrue(late_out.was_auto_expired)
        self.assertEqual(late_out.reserved_inflight_after, 3)
        self.assertEqual(late_out.updated_r_obs, 6)
        self.assertEqual(tracker.late_settled_reaped_leases, 1)

    def test_25_double_settlement_and_reacquire_of_settled_id_rejected(self) -> None:
        tracker = PomdpInflightLeaseTracker("api", initial_r_obs=10, default_lease_ttl_ms=1_000)
        self.assertTrue(tracker.acquire_lease("once_id", 2, now_ms=100).admitted)
        out = tracker.settle_lease("once_id", 200, now_ms=2_000)
        self.assertTrue(out.was_auto_expired)
        with self.assertRaises(KeyError):
            tracker.settle_lease("once_id", 200, now_ms=2_100)
        reuse = tracker.acquire_lease("once_id", 1, now_ms=2_200)
        self.assertFalse(reuse.admitted)
        self.assertEqual(reuse.reason, "BLOCKED_DUPLICATE_LEASE_ID")

    def test_26_module_wide_zero_ast_div_mod_and_float_literals(self) -> None:
        repo_root = Path(__file__).resolve().parents[1]
        guard_src = (repo_root / "src" / "drift_watch" / "pomdp_inflight_lease_guard.py").read_text(
            encoding="utf-8"
        )
        tree = ast.parse(guard_src)
        bad = [
            type(n).__name__
            for n in ast.walk(tree)
            if isinstance(n, (ast.Div, ast.Mod))
            or (isinstance(n, ast.Constant) and isinstance(n.value, float))
        ]
        self.assertEqual(bad, [])


    def test_27_soft_alert_unarmed_override_uses_distinct_unarmed_labels(self) -> None:
        for pid in ("hetzner_cloud", "scaleway_elements"):
            override = evaluate_sovereign_gpu_circuit_breaker(
                pid,
                accrued_micro_usd=2_000_000,
                inflight_micro_usd=1_000_000,
                job_worst_case_micro_usd=5_000_000,
                voucher_budget_micro_usd=10_000_000,
                local_kill_switch_armed=False,
                zero_card_overage_policy=False,
            )
            self.assertTrue(override.allowed, msg=pid)
            self.assertEqual(override.circuit_state, "CIRCUIT_CLOSED_UNARMED_OVERRIDE_LOCK80", msg=pid)
            self.assertEqual(override.reason, "ALLOWED_UNARMED_OVERRIDE_LOCK80", msg=pid)
            self.assertEqual(override.effective_ceiling_micro_usd, 8_000_000, msg=pid)

            over_lock80 = evaluate_sovereign_gpu_circuit_breaker(
                pid,
                accrued_micro_usd=2_000_000,
                inflight_micro_usd=1_000_000,
                job_worst_case_micro_usd=5_000_001,
                voucher_budget_micro_usd=10_000_000,
                local_kill_switch_armed=False,
                zero_card_overage_policy=False,
            )
            self.assertFalse(over_lock80.allowed, msg=pid)
            self.assertEqual(over_lock80.circuit_state, "CIRCUIT_OPEN_LOCK80_EXCEEDED", msg=pid)
            self.assertEqual(over_lock80.reason, "BLOCKED_SOFT_ALERT_LOCK80_CEILING", msg=pid)

        armed = evaluate_sovereign_gpu_circuit_breaker(
            "hetzner_cloud",
            accrued_micro_usd=2_000_000,
            inflight_micro_usd=1_000_000,
            job_worst_case_micro_usd=5_000_000,
            voucher_budget_micro_usd=10_000_000,
            local_kill_switch_armed=True,
            zero_card_overage_policy=False,
        )
        self.assertTrue(armed.allowed)
        self.assertEqual(armed.circuit_state, "CIRCUIT_CLOSED_ARMED_LOCK80")
        self.assertEqual(armed.reason, "ALLOWED_ARMED_KILLSWITCH_LOCK80")

    def test_28_settle_lease_429_stale_header_epoch_preserves_fresh_r_obs(self) -> None:
        tracker = PomdpInflightLeaseTracker(
            provider_id="groq_chat",
            initial_r_obs=50,
            safety_floor=5,
            initial_header_epoch_ms=5_000,
            default_lease_ttl_ms=10_000,
        )
        dec = tracker.acquire_lease("stale_429_req", 3, now_ms=5_100)
        self.assertTrue(dec.admitted)
        self.assertEqual(tracker.reserved_inflight, 3)

        out = tracker.settle_lease(
            "stale_429_req",
            429,
            now_ms=5_200,
            header_epoch_ms=4_500,
        )
        self.assertEqual(out.http_status, 429)
        self.assertEqual(out.updated_r_obs, 50)
        self.assertEqual(tracker.r_obs, 50)
        self.assertEqual(tracker.observed_header_epoch_ms, 5_000)
        self.assertEqual(out.reserved_inflight_after, 0)
        self.assertEqual(out.r_eff_after, 45)
        self.assertEqual(tracker.upstream_429_count, 1)

    def test_29_settle_lease_429_fresh_missing_and_invalid_header_epoch(self) -> None:
        tracker = PomdpInflightLeaseTracker(
            provider_id="github_rest",
            initial_r_obs=40,
            safety_floor=2,
            initial_header_epoch_ms=5_000,
            default_lease_ttl_ms=10_000,
        )
        self.assertTrue(tracker.acquire_lease("eq_429", 2, now_ms=5_100).admitted)
        out_eq = tracker.settle_lease("eq_429", 429, now_ms=5_150, header_epoch_ms=5_000)
        self.assertEqual(out_eq.updated_r_obs, 0)
        self.assertEqual(tracker.observed_header_epoch_ms, 5_000)

        tracker.observe_ratelimit_header(30, 6_000)
        self.assertEqual(tracker.r_obs, 30)
        self.assertTrue(tracker.acquire_lease("new_429", 2, now_ms=6_100).admitted)
        out_new = tracker.settle_lease("new_429", 429, now_ms=6_150, header_epoch_ms=6_500)
        self.assertEqual(out_new.updated_r_obs, 0)
        self.assertEqual(tracker.observed_header_epoch_ms, 6_500)

        tracker.observe_ratelimit_header(25, 7_000)
        self.assertEqual(tracker.r_obs, 25)
        self.assertTrue(tracker.acquire_lease("none_429", 2, now_ms=7_100).admitted)
        out_none = tracker.settle_lease("none_429", 429, now_ms=7_150)
        self.assertEqual(out_none.updated_r_obs, 0)
        self.assertEqual(tracker.observed_header_epoch_ms, 7_000)

        tracker.observe_ratelimit_header(20, 8_000)
        self.assertTrue(tracker.acquire_lease("inv_429", 2, now_ms=8_100).admitted)
        with self.assertRaises(ValueError):
            tracker.settle_lease("inv_429", 429, now_ms=8_150, header_epoch_ms=-1)
        with self.assertRaises(ValueError):
            tracker.settle_lease("inv_429", 429, now_ms=8_150, header_epoch_ms=True)  # type: ignore[arg-type]
        self.assertEqual(tracker.active_lease_count, 1)
        self.assertEqual(tracker.reserved_inflight, 2)
        self.assertEqual(tracker.r_obs, 20)
        clean_out = tracker.settle_lease("inv_429", 200, now_ms=8_200)
        self.assertEqual(clean_out.updated_r_obs, 18)


if __name__ == "__main__":
    unittest.main()
