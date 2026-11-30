# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit and property tests for ``drift_watch.voice_escrow_guard`` (TLBV & PCM16 hard-stop)."""

from __future__ import annotations

import hashlib
import math
import pathlib
import random
import unittest
from typing import Any, Dict

from drift_watch.voice_escrow_guard import (
    BYTES_PER_MIN_PCM16_16K,
    DEEPGRAM_RATES_UCR_PER_MIN,
    FORBIDDEN_VOICE_FIELDS,
    TLBV_FORMAT_TAG,
    VOICE_TIER_STOPS_UCR,
    VoiceHardStopLedger,
    ceil_pcm16_chunk_ucr,
    exact_vad_active_sec,
    seal_voice_escrow_receipt,
    verify_voice_escrow_receipt,
)


def _sample_meta(draw_inner: str) -> Dict[str, Any]:
    return {
        "aligned_words": 5,
        "card_id": "TAHTA-YKS-10",
        "d": 7.3,
        "format": TLBV_FORMAT_TAG,
        "hard_stop_ucr": VOICE_TIER_STOPS_UCR["FREE_200"],
        "hesitation_count": 2,
        "s_days": 14.0,
        "spent_ucr": 1_775,
        "stroke_count": 1,
        "svg_sha256": hashlib.sha256(draw_inner.encode("utf-8")).hexdigest(),
        "tier": "FREE_200",
        "topic": "AYT-GEO-CMBR",
        "transcript_sha256": hashlib.sha256(b"merkez cember teget kiris aci").hexdigest(),
        "vad_duty_pct": 25.0,
    }


class TestVoiceEscrowGuard(unittest.TestCase):
    def test_ceil_pcm16_chunk_bounds_and_subadditivity(self) -> None:
        self.assertEqual(ceil_pcm16_chunk_ucr(0, 7_100), 0)
        self.assertEqual(ceil_pcm16_chunk_ucr(3_200, 7_100), 12)
        rng = random.Random(20261130)
        rates = tuple(DEEPGRAM_RATES_UCR_PER_MIN.values())
        for _ in range(500):
            b1 = rng.randint(1, 640_000)
            b2 = rng.randint(1, 640_000)
            rate = rng.choice(rates)
            c1 = ceil_pcm16_chunk_ucr(b1, rate)
            c2 = ceil_pcm16_chunk_ucr(b2, rate)
            c12 = ceil_pcm16_chunk_ucr(b1 + b2, rate)
            exact = (b1 * rate) / BYTES_PER_MIN_PCM16_16K
            self.assertGreaterEqual(c1, exact)
            self.assertLess(c1 - exact, 1.0)
            self.assertLessEqual(c12, c1 + c2)
            self.assertLessEqual(c1, c12)

        with self.assertRaises(TypeError):
            ceil_pcm16_chunk_ucr(True, 7_100)  # type: ignore[arg-type]

    def test_exact_vad_active_sec_es6_half_up_parity(self) -> None:
        # 90s * 25% = 22.5s -> ES6 Math.round gives 23 (Python round(22.5) would give 22)
        self.assertEqual(exact_vad_active_sec(90, 25), 23)
        for raw_s in range(1, 181):
            for vad_p in (1, 15, 25, 30, 50, 75, 100):
                got = exact_vad_active_sec(raw_s, vad_p)
                js_half_up = max(1, int(math.floor((raw_s * vad_p) / 100.0 + 0.5)))
                self.assertEqual(got, js_half_up)
                self.assertGreaterEqual(got, 1)
                self.assertLessEqual(got, raw_s)

    def test_hard_stop_ledger_zero_overage_and_absorbing_lock(self) -> None:
        for tier, cap in VOICE_TIER_STOPS_UCR.items():
            led = VoiceHardStopLedger(tier=tier, spent_ucr=cap - 10)
            self.assertFalse(led.reserve_chunk(32_000, 7_100))
            self.assertTrue(led.locked)
            self.assertEqual(led.spent_ucr, cap - 10)
            # Absorbing lock rejects even 0-byte frames once tripped
            self.assertFalse(led.reserve_chunk(0, 7_100))
            self.assertEqual(led.spent_ucr, cap - 10)

    def test_es6_jcs_canonical_root_and_svg_binding(self) -> None:
        draw_inner = '<circle cx="150" cy="150" r="40" stroke="#38bdf8" stroke-width="2.5"/>'
        svg_ok = (
            '<svg id="board" viewBox="0 0 640 330">'
            '<g id="gridLayer"></g>'
            f'<g id="drawLayer">{draw_inner}</g></svg>'
        )
        rec = seal_voice_escrow_receipt(_sample_meta(draw_inner))
        # Exact parity with browser WebCrypto jcs() & konu9_verify_all_receipts.py (14.0 -> 14, 25.0 -> 25)
        self.assertEqual(rec["receipt_id"], "TLBV-E5ED1B387A8D")
        self.assertEqual(
            rec["rfc6962_merkle_root"],
            "e5ed1b387a8d0b9fde6d3d141bb389751f4530596a5d0d4702d6692456735025",
        )
        res = verify_voice_escrow_receipt(rec, svg_text=svg_ok)
        self.assertTrue(res["verified"], res)
        self.assertEqual(res["extra"]["voice_tier_util_pct"], 0.0011)
        self.assertTrue(res["extra"]["zero_raw_transcript"])

        svg_tampered = svg_ok.replace('r="40"', 'r="41"')
        res_bad_svg = verify_voice_escrow_receipt(rec, svg_text=svg_tampered)
        self.assertFalse(res_bad_svg["verified"])
        self.assertIn("SVG_DRAW_LAYER_SHA256_MISMATCH", res_bad_svg["reasons"])

    def test_bolum2_hard_stop_vectors_and_adversarial_guards(self) -> None:
        draw_inner = '<circle cx="150" cy="150" r="40" stroke="#38bdf8" stroke-width="2.5"/>'
        base = _sample_meta(draw_inner)

        # 1) Hard-stop overage on FREE_200 (160_000_001 > 160_000_000) and STARTUP_1200 (960_000_001)
        r_ov_free = verify_voice_escrow_receipt(seal_voice_escrow_receipt({**base, "spent_ucr": 160_000_001}))
        self.assertFalse(r_ov_free["verified"])
        self.assertIn("VOICE_HARD_STOP_OVERAGE_BREACH", r_ov_free["reasons"])

        r_ov_start = verify_voice_escrow_receipt(
            seal_voice_escrow_receipt(
                {**base, "tier": "STARTUP_1200", "hard_stop_ucr": 960_000_000, "spent_ucr": 960_000_001}
            )
        )
        self.assertFalse(r_ov_start["verified"])
        self.assertIn("VOICE_HARD_STOP_OVERAGE_BREACH", r_ov_start["reasons"])

        # 2) Tier cap mismatch (200_000_000 != 160_000_000)
        r_cap = verify_voice_escrow_receipt(seal_voice_escrow_receipt({**base, "hard_stop_ucr": 200_000_000}))
        self.assertFalse(r_cap["verified"])
        self.assertIn("VOICE_TIER_HARD_STOP_MISMATCH", r_cap["reasons"])

        # 3) High VAD (>30%) circuit-breaker warning while remaining valid
        r_vad = verify_voice_escrow_receipt(seal_voice_escrow_receipt({**base, "vad_duty_pct": 38.5}))
        self.assertTrue(r_vad["verified"])
        self.assertIn("VAD_DUTY_CYCLE_BREAKER_EXCEEDED", r_vad["warnings"])

        # 4) Recursive case-insensitive forbidden raw voice & token fields
        valid_rec = seal_voice_escrow_receipt(base)
        for fkey in FORBIDDEN_VOICE_FIELDS:
            leaked = dict(valid_rec)
            leaked["rfc8785_jcs"] = {**base, "debug_nested": {fkey.upper(): "secret"}}
            r_leak = verify_voice_escrow_receipt(leaked)
            self.assertFalse(r_leak["verified"])
            self.assertIn(f"VOICE_FORBIDDEN_RAW_FIELD:{fkey}", r_leak["reasons"])

        # 5) Python bool / NaN / non-zero server_cost_usd fail-closed rejection
        r_bool = verify_voice_escrow_receipt(seal_voice_escrow_receipt({**base, "spent_ucr": True}))
        self.assertFalse(r_bool["verified"])
        self.assertIn("TAHTA_VOICE_NON_INT_OR_BOOL", r_bool["reasons"])

        r_cost = verify_voice_escrow_receipt(seal_voice_escrow_receipt(base, server_cost_usd="1.00 USD"))
        self.assertFalse(r_cost["verified"])
        self.assertIn("TAHTA_VOICE_SERVER_COST_NONZERO", r_cost["reasons"])

        r_nan = verify_voice_escrow_receipt(
            {
                "receipt_id": "TLBV-" + "0" * 12,
                "rfc8785_jcs": {**base, "vad_duty_pct": float("nan")},
                "rfc6962_merkle_root": "0" * 64,
                "server_cost_usd": "0.00 USD",
            }
        )
        self.assertFalse(r_nan["verified"])
        self.assertIn("RFC8785_NAN_INF_FORBIDDEN", r_nan["reasons"])
        self.assertIn("TAHTA_VOICE_NON_INT_OR_BOOL", r_nan["reasons"])

    def test_zero_ascii36_currency_hygiene(self) -> None:
        repo_root = pathlib.Path(__file__).resolve().parents[1]
        for rel in (
            "src/drift_watch/voice_escrow_guard.py",
            "formal/DriftWatchVoiceEscrowSoundness.lean",
            "tests/test_voice_escrow_guard.py",
        ):
            target = repo_root / rel
            if target.exists():
                self.assertEqual(target.read_text(encoding="utf-8").count(chr(36)), 0, rel)


if __name__ == "__main__":
    unittest.main()
