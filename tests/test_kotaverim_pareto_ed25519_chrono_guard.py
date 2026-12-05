# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for KotaVerim Pareto partial order, HTTP 429 trust=0 quarantine,
zero-yield separation, RFC 8032 Ed25519 JSONL signing, and CHRONO-HYPERMEM 429 repeat rate.
"""

from __future__ import annotations

import json
from pathlib import Path
import unittest

from drift_watch.kotaverim_pareto_ed25519_chrono_guard import (
    KotaVerim,
    SOURCE_ORDER,
    _L,
    build_bitemporal_signed_records,
    classify_source_observation,
    ed25519_public_key_from_seed,
    ed25519_sign,
    ed25519_verify,
    pareto_dominates,
    pareto_le,
    serialize_jsonl,
    verify_jsonl_bundle,
)


class TestKotaVerimParetoEd25519Chrono(unittest.TestCase):
    def test_rfc8032_official_vectors_and_malleability_guard(self) -> None:
        tv1_sk = bytes.fromhex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60")
        tv1_pk = bytes.fromhex("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a")
        tv1_sig = bytes.fromhex(
            "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
            "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
        )
        self.assertEqual(ed25519_public_key_from_seed(tv1_sk), tv1_pk)
        self.assertEqual(ed25519_sign(tv1_sk, b""), tv1_sig)
        self.assertTrue(ed25519_verify(tv1_pk, b"", tv1_sig))

        tv2_sk = bytes.fromhex("4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb")
        tv2_pk = bytes.fromhex("3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c")
        tv2_sig = bytes.fromhex(
            "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da"
            "085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00"
        )
        self.assertEqual(ed25519_public_key_from_seed(tv2_sk), tv2_pk)
        self.assertEqual(ed25519_sign(tv2_sk, b"\x72"), tv2_sig)
        self.assertTrue(ed25519_verify(tv2_pk, b"\x72", tv2_sig))

        self.assertFalse(ed25519_verify(tv2_pk, b"\x73", tv2_sig))
        bad_sig = bytearray(tv2_sig)
        bad_sig[10] ^= 0x01
        self.assertFalse(ed25519_verify(tv2_pk, b"\x72", bytes(bad_sig)))

        s_orig = int.from_bytes(tv2_sig[32:], "little")
        s_malleated = (s_orig + _L).to_bytes(32, "little")
        self.assertFalse(ed25519_verify(tv2_pk, b"\x72", tv2_sig[:32] + s_malleated))

    def test_pareto_poset_axioms_and_strict_dominance(self) -> None:
        pts = [KotaVerim(ms, n) for ms in (600, 826, 1172) for n in (0, 1, 3)]
        for u in pts:
            self.assertTrue(pareto_le(u, u))
            self.assertFalse(pareto_dominates(u, u))
            for v in pts:
                if pareto_le(u, v) and pareto_le(v, u):
                    self.assertEqual(u, v)
                for w in pts:
                    if pareto_le(u, v) and pareto_le(v, w):
                        self.assertTrue(pareto_le(u, w))
                    if pareto_dominates(u, v) and pareto_dominates(v, w):
                        self.assertTrue(pareto_dominates(u, w))

    def test_trust0_429_vs_zero_yield_disjoint_classification(self) -> None:
        self.assertEqual(classify_source_observation("HATA_429_ATLANDI", 0), (0, "kanitsiz"))
        self.assertEqual(classify_source_observation("BASARILI", 0), (1, "sifir-getiri"))
        self.assertEqual(classify_source_observation("BASARILI", 3), (1, "pozitif-verimli"))

    def test_signed_jsonl_verification_tamper_detection_and_chrono_metrics(self) -> None:
        rows, receipt = build_bitemporal_signed_records()
        self.assertEqual(len(rows), 16)
        self.assertEqual(len(SOURCE_ORDER), 8)
        jsonl_text = serialize_jsonl(rows)

        ver_ok = verify_jsonl_bundle(jsonl_text, expected_merkle_root=receipt["rfc6962_merkle_root"])
        self.assertTrue(ver_ok["valid"])
        self.assertEqual(ver_ok["verified_rows"], 16)

        pk_bytes = bytes.fromhex(receipt["ed25519_pubkey"])
        self.assertTrue(
            ed25519_verify(
                pk_bytes,
                receipt["rfc6962_merkle_root"].encode("ascii"),
                bytes.fromhex(receipt["merkle_root_ed25519_sig"]),
            )
        )

        tampered_rows = [dict(r) for r in rows]
        tampered_rows[1]["trust"] = 1
        ver_bad = verify_jsonl_bundle(serialize_jsonl(tampered_rows))
        self.assertFalse(ver_bad["valid"])
        self.assertEqual(ver_bad["reason"], "bad_signature_row_1")

        ver_bad_root = verify_jsonl_bundle(jsonl_text, expected_merkle_root="0" * 64)
        self.assertFalse(ver_bad_root["valid"])
        self.assertEqual(ver_bad_root["reason"], "merkle_root_mismatch")

        self.assertEqual(receipt["scan1_pareto_frontier"], ["arxiv"])
        self.assertEqual(receipt["scan2_pareto_frontier"], ["hackernews", "zenodo"])
        chrono = receipt["chrono_429_repeat_metrics"]
        self.assertEqual(chrono["overall_429_rate_bps"], 1250)
        self.assertEqual(chrono["conditional_429_repeat_bps"], 10000)
        self.assertEqual(chrono["new_429_from_healthy_bps"], 0)
        self.assertEqual(chrono["repeated_429_sources"], ["openalex"])
        self.assertEqual(chrono["chrono_preventable_429_in_scan2"], 1)
        self.assertAlmostEqual(chrono["chrono_saved_latency_ms_in_scan2"], 759.96, places=2)
        self.assertEqual(jsonl_text.count(chr(36)), 0)
        self.assertEqual(json.dumps(receipt).count(chr(36)), 0)

        repo_root = Path(__file__).resolve().parents[1]
        for rel in (
            "src/drift_watch/kotaverim_pareto_ed25519_chrono_guard.py",
            "tests/test_kotaverim_pareto_ed25519_chrono_guard.py",
            "formal/DriftWatchKotaVerimParetoChronoSoundness.lean",
        ):
            txt = (repo_root / rel).read_text(encoding="utf-8")
            self.assertEqual(txt.count(chr(36)), 0, f"ASCII-36 found in {rel}")


if __name__ == "__main__":
    unittest.main()
