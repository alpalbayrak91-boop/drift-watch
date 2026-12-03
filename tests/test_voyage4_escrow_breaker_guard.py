# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
from __future__ import annotations

from pathlib import Path
import unittest

from drift_watch.voyage4_escrow_breaker_guard import (
    PG17_LIVE_ESCROW_SNAPSHOT_20261203,
    VOYAGE4_PER_MODEL_LOCK80_TOKENS,
    BreakerState,
    EscrowLedgerEntry,
    Voyage4AsymmetricSyncGuard,
    VoyageEndpoint,
    audit_escrow_credit_ledger,
    resolve_breaker_sync_timestamps,
    run_bitemporal_hybrid_rrf_benchmark,
    verified_spendable_micro_usd,
    verify_voyage4_guard_ast_and_opsec,
    voyage4_escrow_breaker_gate5_bps,
)


class TestVoyage4EscrowBreakerGuard(unittest.TestCase):
    def test_pure_ast_surface_and_zero_chr36(self) -> None:
        meta = verify_voyage4_guard_ast_and_opsec()
        self.assertEqual(meta["co_names"], ())
        self.assertEqual(meta["forb_ast_count"], 0)
        self.assertEqual(meta["forb_ops_count"], 0)
        self.assertEqual(meta["chr36_count"], 0)

        repo_root = Path(__file__).resolve().parents[1]
        for rel in (
            "formal/DriftWatchVoyage4EscrowBreakerSoundness.lean",
            "src/drift_watch/voyage4_escrow_breaker_guard.py",
            "tests/test_voyage4_escrow_breaker_guard.py",
        ):
            raw = (repo_root / rel).read_bytes()
            self.assertEqual(raw.count(bytes([36])), 0, f"chr(36) found in {rel}")

    def test_gate5_supermodular_cross_difference_and_bounds(self) -> None:
        self.assertEqual(voyage4_escrow_breaker_gate5_bps(60, 60, 60, 60, 60), 64000)
        self.assertEqual(voyage4_escrow_breaker_gate5_bps(59, 80, 80, 80, 80), -27000)
        self.assertEqual(voyage4_escrow_breaker_gate5_bps(-1, 80, 80, 80, 80), -31000)
        self.assertEqual(voyage4_escrow_breaker_gate5_bps(True, 80, 80, 80, 80), -31000)  # type: ignore[arg-type]

        g_hi_hi = voyage4_escrow_breaker_gate5_bps(95, 92, 85, 88, 90)
        g_lo_hi = voyage4_escrow_breaker_gate5_bps(75, 92, 85, 88, 90)
        g_hi_lo = voyage4_escrow_breaker_gate5_bps(95, 70, 85, 88, 90)
        g_lo_lo = voyage4_escrow_breaker_gate5_bps(75, 70, 85, 88, 90)
        self.assertEqual((g_hi_hi - g_lo_hi) - (g_hi_lo - g_lo_lo), 2 * (95 - 75) * (92 - 70))

    def test_voyage_batch_and_files_endpoints_fail_closed(self) -> None:
        guard = Voyage4AsymmetricSyncGuard(payment_method_added=True, opted_out_verified=True, index_dimension=1024)
        for bad_ep in (VoyageEndpoint.BATCH_API.value, VoyageEndpoint.FILES_API.value):
            dec = guard.evaluate_embedding_call(
                endpoint=bad_ep,
                model="voyage-4-large",
                input_type="document",
                output_dimension=1024,
                list_length=10,
                request_tokens=5000,
            )
            self.assertFalse(dec.allowed)
            self.assertEqual(dec.reason, "REJECT_BATCH_OR_FILES_API_BYPASSES_FREE_POOL")

    def test_voyage_opt_out_and_payment_method_required_before_first_call(self) -> None:
        for pm, opt in ((False, True), (True, False), (False, False)):
            guard = Voyage4AsymmetricSyncGuard(payment_method_added=pm, opted_out_verified=opt, index_dimension=1024)
            dec = guard.evaluate_embedding_call(
                endpoint=VoyageEndpoint.SYNC_EMBEDDINGS.value,
                model="voyage-4-lite",
                input_type="query",
                output_dimension=1024,
                list_length=1,
                request_tokens=64,
            )
            self.assertFalse(dec.allowed)
            self.assertEqual(dec.reason, "REJECT_OPT_OUT_OR_PAYMENT_METHOD_UNVERIFIED")
            self.assertEqual(dec.rpm_ceiling, 3)

    def test_voyage_dimension_parity_and_payload_caps(self) -> None:
        guard = Voyage4AsymmetricSyncGuard(payment_method_added=True, opted_out_verified=True, index_dimension=1024)
        mismatch = guard.evaluate_embedding_call(
            endpoint=VoyageEndpoint.SYNC_EMBEDDINGS.value,
            model="voyage-4-lite",
            input_type="query",
            output_dimension=512,
            list_length=1,
            request_tokens=32,
        )
        self.assertFalse(mismatch.allowed)
        self.assertEqual(mismatch.reason, "REJECT_ASYMMETRIC_DIMENSION_MISMATCH")

        over_list = guard.evaluate_embedding_call(
            endpoint=VoyageEndpoint.SYNC_EMBEDDINGS.value,
            model="voyage-4-large",
            input_type="document",
            output_dimension=1024,
            list_length=1001,
            request_tokens=50_000,
        )
        self.assertFalse(over_list.allowed)

        over_large_tok = guard.evaluate_embedding_call(
            endpoint=VoyageEndpoint.SYNC_EMBEDDINGS.value,
            model="voyage-4-large",
            input_type="document",
            output_dimension=1024,
            list_length=100,
            request_tokens=120_001,
        )
        self.assertFalse(over_large_tok.allowed)

        ok_lite_big = guard.evaluate_embedding_call(
            endpoint=VoyageEndpoint.SYNC_EMBEDDINGS.value,
            model="voyage-4-lite",
            input_type="query",
            output_dimension=1024,
            list_length=500,
            request_tokens=500_000,
        )
        self.assertTrue(ok_lite_big.allowed)
        self.assertEqual(ok_lite_big.tpm_ceiling, 16_000_000)

    def test_voyage_dual_and_conservative_shared_lock80_caps(self) -> None:
        dual_guard = Voyage4AsymmetricSyncGuard(
            payment_method_added=True,
            opted_out_verified=True,
            index_dimension=1024,
            shared_pool_conservative=False,
        )
        dual_guard.used_large_tokens = VOYAGE4_PER_MODEL_LOCK80_TOKENS - 1000
        dual_guard.used_lite_tokens = VOYAGE4_PER_MODEL_LOCK80_TOKENS - 500
        self.assertTrue(
            dual_guard.evaluate_embedding_call(
                endpoint=VoyageEndpoint.SYNC_EMBEDDINGS.value,
                model="voyage-4-large",
                input_type="document",
                output_dimension=1024,
                list_length=2,
                request_tokens=1000,
            ).allowed
        )
        self.assertFalse(
            dual_guard.evaluate_embedding_call(
                endpoint=VoyageEndpoint.SYNC_EMBEDDINGS.value,
                model="voyage-4-large",
                input_type="document",
                output_dimension=1024,
                list_length=1,
                request_tokens=1,
            ).allowed
        )

        shared_guard = Voyage4AsymmetricSyncGuard(
            payment_method_added=True,
            opted_out_verified=True,
            index_dimension=1024,
            shared_pool_conservative=True,
        )
        shared_guard.used_large_tokens = 100_000_000
        shared_guard.used_lite_tokens = 59_999_900
        self.assertFalse(
            shared_guard.evaluate_embedding_call(
                endpoint=VoyageEndpoint.SYNC_EMBEDDINGS.value,
                model="voyage-4-lite",
                input_type="query",
                output_dimension=1024,
                list_length=1,
                request_tokens=200,
            ).allowed
        )

    def test_bitemporal_hybrid_rrf_recall_and_zero_temporal_leak(self) -> None:
        bench = run_bitemporal_hybrid_rrf_benchmark(n_docs=180, n_queries=45, dim=256)
        self.assertEqual(bench["superseded_temporal_leaks"], 0)
        self.assertGreaterEqual(bench["recall_at_10"], 0.95)
        self.assertAlmostEqual(bench["storage_compression_ratio"], 3.5556, places=4)
        self.assertEqual(bench["billed_usd_str"], "0.0000 USD")

    def test_escrow_live_11_row_phantom_credit_quarantine(self) -> None:
        report = audit_escrow_credit_ledger(PG17_LIVE_ESCROW_SNAPSHOT_20261203, now_epoch_day=20790)
        self.assertEqual(report["raw_total_micro_usd"], 52_300_000_000)
        self.assertEqual(report["quarantined_phantom_micro_usd"], 52_000_000_000)
        self.assertEqual(report["verified_lock80_spendable_micro_usd"], 240_000_000)
        self.assertEqual(report["quarantined_count"], 10)
        self.assertEqual(report["verified_codes"], ("GCP-TRIAL-01EA77",))

        expired = EscrowLedgerEntry("EXP-01", "Expired Trial", 200_000_000, 0, 20790, True, True, True)
        self.assertEqual(verified_spendable_micro_usd(expired, 20790), 0)

    def test_breaker_sync_preserves_trip_and_clears_on_recovery(self) -> None:
        # Bug A fix: repeated sync while already in QUARANTINE preserves original 10:00 trip timestamp
        t0 = 1_796_290_000
        cd = t0 + 3600
        r1 = resolve_breaker_sync_timestamps(
            prev_state=BreakerState.QUARANTINE,
            prev_tripped_at_epoch=t0,
            prev_cooldown_until_epoch=cd,
            prev_error_kind="KOTA_SINIR_DOLU",
            new_state=BreakerState.QUARANTINE,
            now_epoch=t0 + 2981,
            new_cooldown_until_epoch=cd,
            new_error_kind="KOTA_SINIR_DOLU",
        )
        self.assertEqual(r1.tripped_at_epoch, t0)
        self.assertTrue(r1.preserved_existing_trip)

        # Bug B fix: recovery to CLOSED clears stale tripped_at so future trip gets fresh timestamp
        r_closed = resolve_breaker_sync_timestamps(
            prev_state=BreakerState.QUARANTINE,
            prev_tripped_at_epoch=t0,
            prev_cooldown_until_epoch=cd,
            prev_error_kind="KOTA_SINIR_DOLU",
            new_state=BreakerState.CLOSED,
            now_epoch=cd + 60,
            new_cooldown_until_epoch=0,
            new_error_kind=None,
        )
        self.assertIsNone(r_closed.tripped_at_epoch)
        self.assertIsNone(r_closed.last_error_kind)
        self.assertTrue(r_closed.cleared_on_recovery)

        # Subsequent fresh trip after recovery records new timestamp
        t_new = cd + 7200
        r_retrip = resolve_breaker_sync_timestamps(
            prev_state=r_closed.new_state,
            prev_tripped_at_epoch=r_closed.tripped_at_epoch,
            prev_cooldown_until_epoch=0,
            prev_error_kind=r_closed.last_error_kind,
            new_state=BreakerState.MODE_DOWNGRADED,
            now_epoch=t_new,
            new_cooldown_until_epoch=t_new + 1800,
            new_error_kind="DEEP_RESEARCH_SECILMEDI",
        )
        self.assertEqual(r_retrip.tripped_at_epoch, t_new)
        self.assertFalse(r_retrip.preserved_existing_trip)


if __name__ == "__main__":
    unittest.main()
