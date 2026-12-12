# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Adversarial & Cross-Method Unit Tests for Chrono-HyperMem SQLite GrantRadar Cache,
Python-Rust FFI Scorer Bridge, 7-Source LOSO Cross-Validation, and Alpess Law-as-Math Gate.
"""

from __future__ import annotations

import ast
from pathlib import Path
import sqlite3
import tempfile
from typing import Any, Dict
import unittest

from drift_watch import grant_radar_chrono_rust_gate as gate


class TestGrantRadarChronoRustGate(unittest.TestCase):
    pipeline_res: Dict[str, Any] = {}

    @classmethod
    def setUpClass(cls) -> None:
        cls.pipeline_res = gate.run_end_to_end_grant_radar_pipeline()

    def test_01_sqlite_dual_timestamps_and_ed25519_verification(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            db_file = str(Path(td) / "grant_radar_test.sqlite3")
            cache = gate.ChronoHyperMemSqliteCache(db_path=db_file)
            try:
                row = cache.upsert_record(
                    record_id="GH-TEST-01",
                    source="github",
                    query_arm="pos",
                    query_started_ns=1_797_091_000_000_000_000,
                    query_started_iso="2026-12-12T15:56:40+00:00",
                    result_completed_ns=1_797_091_000_450_000_000,
                    result_completed_iso="2026-12-12T15:56:40.450000+00:00",
                    payload={"title": "ralphtheninja/open-funding", "award": "25000.00 USD"},
                    tx_recorded_ns=1_797_091_000_500_000_000,
                    valid_from_epoch=1_764_547_200,
                    valid_until_epoch=1_806_537_600,
                )
                self.assertEqual(row.fetch_latency_ns, 450_000_000)
                self.assertEqual(row.ingest_lag_ns, 50_000_000)
                loaded = cache.get_verified("GH-TEST-01")
                self.assertIsNotNone(loaded)
                if loaded is not None:
                    self.assertEqual(loaded.payload_sha256, row.payload_sha256)
                    self.assertEqual(loaded.ed25519_sig_hex, row.ed25519_sig_hex)
            finally:
                cache.close()

    def test_02_chrono_causal_inversion_and_sqlite_kernel_check(self) -> None:
        cache = gate.ChronoHyperMemSqliteCache(db_path=":memory:")
        try:
            with self.assertRaises(gate.ChronoCausalInversionError):
                cache.upsert_record(
                    record_id="BAD-CLOCK-01",
                    source="gitlab",
                    query_arm="pos",
                    query_started_ns=2000,
                    query_started_iso="2026-12-12T15:56:40+00:00",
                    result_completed_ns=1999,
                    result_completed_iso="2026-12-12T15:56:39+00:00",
                    payload={"title": "bad"},
                )
            with self.assertRaises(sqlite3.IntegrityError):
                cache.conn.execute(
                    """
                    INSERT INTO grant_radar (
                        record_id, source, query_arm, query_started_ns, query_started_iso,
                        result_completed_ns, result_completed_iso, tx_recorded_ns,
                        valid_from_epoch, valid_until_epoch, contradiction_mask,
                        payload_json, payload_sha256, ed25519_pubkey_hex, ed25519_sig_hex
                    ) VALUES ('RAW-BAD', 'arxiv', 'neg', 500, 't0', 400, 't1', 600, 1, 2, 0, '{}', '00', '00', '00')
                    """
                )
        finally:
            cache.close()

    def test_03_ed25519_tamper_detection_on_sqlite_payload_and_timestamp(self) -> None:
        cache = gate.ChronoHyperMemSqliteCache(db_path=":memory:")
        try:
            cache.upsert_record(
                record_id="ZN-TAMPER-01",
                source="zenodo",
                query_arm="pos",
                query_started_ns=10_000,
                query_started_iso="2026-12-12T15:00:00+00:00",
                result_completed_ns=20_000,
                result_completed_iso="2026-12-12T15:00:01+00:00",
                payload={"title": "Funding open science", "amount": "10000.00 USD"},
                tx_recorded_ns=25_000,
            )
            cache.conn.execute(
                "UPDATE grant_radar SET result_completed_ns = 21000 WHERE record_id = 'ZN-TAMPER-01'"
            )
            with self.assertRaises(gate.TamperedChronoRecordError):
                cache.get_verified("ZN-TAMPER-01")
        finally:
            cache.close()

    def test_04_bitemporal_window_and_sunflower_contradiction_quarantine(self) -> None:
        cache = gate.ChronoHyperMemSqliteCache(db_path=":memory:")
        try:
            cache.upsert_record(
                record_id="CLEAN-ACTIVE",
                source="openalex",
                query_arm="pos",
                query_started_ns=100,
                query_started_iso="2026-12-12T00:00:00+00:00",
                result_completed_ns=200,
                result_completed_iso="2026-12-12T00:00:01+00:00",
                payload={"ok": True},
                valid_from_epoch=1000,
                valid_until_epoch=2000,
                contradiction_mask=0,
            )
            cache.upsert_record(
                record_id="EXPIRED-ROW",
                source="openalex",
                query_arm="pos",
                query_started_ns=100,
                query_started_iso="2026-12-12T00:00:00+00:00",
                result_completed_ns=200,
                result_completed_iso="2026-12-12T00:00:01+00:00",
                payload={"ok": False},
                valid_from_epoch=500,
                valid_until_epoch=999,
                contradiction_mask=0,
            )
            cache.upsert_record(
                record_id="CONTRADICTED-ROW",
                source="github",
                query_arm="pos",
                query_started_ns=100,
                query_started_iso="2026-12-12T00:00:00+00:00",
                result_completed_ns=200,
                result_completed_iso="2026-12-12T00:00:01+00:00",
                payload={"conflict": "global_vs_region_restricted"},
                valid_from_epoch=1000,
                valid_until_epoch=2000,
                contradiction_mask=3,
            )
            active = cache.query_consistent_as_of(as_of_epoch=1500)
            self.assertEqual([r.record_id for r in active], ["CLEAN-ACTIVE"])
        finally:
            cache.close()

    def test_05_polysemy_disambiguation_blocks_username_and_rbac_traps(self) -> None:
        by_id = {it["record_id"]: it for it in gate.LIVE_7SOURCE_79ITEMS_20261212}
        hf_trap = gate.extract_grant_features_milli(by_id["HUGGINGFACE-01"])
        gl_trap = gate.extract_grant_features_milli(by_id["GITLAB-01"])
        hn_real = gate.extract_grant_features_milli(by_id["HACKERNEWS-04"])
        self.assertEqual(hf_trap[0], 0)
        self.assertGreaterEqual(hf_trap[1], 700)
        self.assertGreaterEqual(gl_trap[1], 700)
        self.assertGreaterEqual(hn_real[0], 600)
        self.assertEqual(hn_real[1], 0)

    def test_06_seven_source_loso_cv_roc_auc_f1_and_dual_engine_parity(self) -> None:
        res = self.pipeline_res
        self.assertEqual(len(res["sources_succeeded"]), 7)
        self.assertEqual(res["sqlite_verified_rows"], 79)
        self.assertEqual(res["rust_vs_python_max_diff_bps"], 0)

        auc_info = res["loso_7cv_balanced"]["roc_auc"]
        f1_info = res["loso_7cv_balanced"]["f1_metrics"]
        self.assertEqual(auc_info["numerator"], 1179)
        self.assertEqual(auc_info["denominator"], 1180)
        self.assertGreaterEqual(auc_info["roc_auc"], 0.99)
        self.assertEqual(f1_info["tp"], 19)
        self.assertEqual(f1_info["fp"], 0)
        self.assertEqual(f1_info["fn"], 1)
        self.assertEqual(f1_info["tn"], 59)
        self.assertEqual(f1_info["f1_fraction"], "38/39")
        self.assertGreater(f1_info["f1"], res["naive_keyword_baseline"]["f1"] + 0.25)

    def test_07_alpess_law_as_math_blocks_fee_and_low_score(self) -> None:
        res = self.pipeline_res
        port = {p["proposal_id"]: p for p in res["alpess_law_as_math_portfolio"]}
        self.assertTrue(port["OBG-SNORKEL-2026Q4"]["admitted"])
        self.assertTrue(port["NLNET-FOSS-COMMONS-2027Q1"]["admitted"])
        self.assertTrue(port["OSS-BUILDER-CREDITS-2027Q1"]["admitted"])
        self.assertFalse(port["POLYSEMY-TRAP-SCOPED-AUTHZ"]["admitted"])
        self.assertFalse(port["FEE-GATED-TRAP-COUNTEREXAMPLE"]["admitted"])

    def test_08_compact_proof_report_le_650_chars_and_kural3_zero_chr36(self) -> None:
        res = self.pipeline_res
        rep = res["compact_proof_report"]
        self.assertLessEqual(len(rep), 650)
        self.assertEqual(rep.count(chr(36)), 0)
        self.assertIn("USD", rep)
        self.assertIn("ROC-AUC=0.999153", rep)
        self.assertIn("F1=0.974359", rep)

    def test_09_zero_ast_assert_and_zero_chr36_in_source_files(self) -> None:
        mod_path = Path(gate.__file__).resolve()
        this_path = Path(__file__).resolve()
        for p in (mod_path, this_path):
            src = p.read_text(encoding="utf-8")
            self.assertEqual(src.count(chr(36)), 0, msg=f"ASCII-36 found in {p}")
            tree = ast.parse(src)
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            self.assertEqual(len(assert_nodes), 0, msg=f"Bare assert found in {p}")


if __name__ == "__main__":
    unittest.main()
