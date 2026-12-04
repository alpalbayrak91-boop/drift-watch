"""Tests for Drift-Watch Crow v1.1 Epoch-Aware Reset, HTTP 402/403/410 Quarantine & Multi-Dialect Guard."""

from __future__ import annotations

from pathlib import Path
import unittest

from drift_watch.crow_v1_1_epoch402_multidialect_guard import (
    MAX_RESET_SECONDS,
    crow_v1_1_dialect_gate_bps,
    normalize_crow_v1_1_quota,
    parse_epoch_aware_reset_seconds,
)


class TestCrowV11Epoch402MultiDialectGuard(unittest.TestCase):
    def test_pure_ast_gate_invariants(self) -> None:
        self.assertEqual(crow_v1_1_dialect_gate_bps.__code__.co_names, ())
        self.assertEqual(crow_v1_1_dialect_gate_bps(100, 100, 100, 100, 100, 100), 70000)
        self.assertEqual(crow_v1_1_dialect_gate_bps(60, 60, 60, 60, 60, 60), 6400)
        self.assertLessEqual(crow_v1_1_dialect_gate_bps(59, 95, 95, 95, 95, 95), -27200)
        f11 = crow_v1_1_dialect_gate_bps(81, 81, 80, 80, 80, 80)
        f10 = crow_v1_1_dialect_gate_bps(81, 80, 80, 80, 80, 80)
        f01 = crow_v1_1_dialect_gate_bps(80, 81, 80, 80, 80, 80)
        f00 = crow_v1_1_dialect_gate_bps(80, 80, 80, 80, 80, 80)
        self.assertEqual(f11 - f10 - f01 + f00, 2)

    def test_openrouter_epoch_ms_and_epoch_sec_not_clamped_to_30_days(self) -> None:
        now = 1_796_428_800.0
        or_q = normalize_crow_v1_1_quota(
            "openrouter",
            429,
            {"X-RateLimit-Remaining": "0", "X-RateLimit-Reset": str(int((now + 7.5) * 1000))},
            now_epoch=now,
        )
        self.assertEqual(or_q.classification, "rate_limited")
        self.assertAlmostEqual(or_q.freeze_seconds, 7.5, places=2)
        self.assertAlmostEqual(parse_epoch_aware_reset_seconds(str(int(now + 19)), now) or 0.0, 19.0, places=2)

    def test_http_402_403_410_and_anthropic_spend_cap_quarantined(self) -> None:
        q402 = normalize_crow_v1_1_quota("mistral", 402, {})
        self.assertFalse(q402.admitted)
        self.assertFalse(q402.should_retry)
        self.assertEqual(q402.classification, "billing_or_zero_card_blocked")

        q403 = normalize_crow_v1_1_quota("hyperbolic", 403, {})
        self.assertFalse(q403.admitted)
        self.assertFalse(q403.should_retry)
        self.assertEqual(q403.classification, "plan_or_permission_blocked")

        q410 = normalize_crow_v1_1_quota("github_models", 410, {})
        self.assertEqual(q410.classification, "endpoint_retired_410")
        self.assertEqual(q410.freeze_seconds, MAX_RESET_SECONDS)

        q_an = normalize_crow_v1_1_quota(
            "anthropic", 429, {}, error_code="enforced_spend_limit_reached"
        )
        self.assertEqual(q_an.classification, "spend_cap_429_no_retry")
        self.assertFalse(q_an.should_retry)

    def test_groq_rpd_vs_sambanova_rpm_and_fireworks_4th_header(self) -> None:
        hdrs = {
            "x-ratelimit-remaining-requests": "0",
            "x-ratelimit-reset-requests": "2m30s",
            "x-ratelimit-remaining-requests-day": "900",
        }
        g = normalize_crow_v1_1_quota("groq", 200, hdrs)
        s = normalize_crow_v1_1_quota("sambanova", 200, hdrs)
        self.assertEqual(g.rpd_remaining, 0)
        self.assertIsNone(g.rpm_remaining)
        self.assertEqual(s.rpm_remaining, 0)
        self.assertEqual(s.rpd_remaining, 900)

        fw = normalize_crow_v1_1_quota(
            "fireworks",
            200,
            {
                "X-Ratelimit-Limit-Tokens-Prompt": "600000",
                "X-Ratelimit-Limit-Tokens-Uncached-Prompt": "300000",
                "X-Ratelimit-Limit-Tokens-Cache-Adjusted-Prompt": "150000",
            },
        )
        self.assertEqual(fw.fireworks_effective_prompt_cap, 150000)
        di = normalize_crow_v1_1_quota("deepinfra", 200, {}, distinct_public_models=4)
        self.assertEqual(di.deepinfra_concurrent_cap, 800)

    def test_zero_ascii36_in_guard_and_lean_files(self) -> None:
        repo_root = Path(__file__).resolve().parents[1]
        for rel in (
            "src/drift_watch/crow_v1_1_epoch402_multidialect_guard.py",
            "formal/DriftWatchHazardWhittleDialectSoundness.lean",
            "tests/test_crow_v1_1_epoch402_multidialect_guard.py",
        ):
            txt = (repo_root / rel).read_text(encoding="utf-8")
            self.assertEqual(txt.count(chr(36)), 0, rel)
        lean_txt = (repo_root / "formal/DriftWatchHazardWhittleDialectSoundness.lean").read_text(
            encoding="utf-8"
        )
        self.assertIn("CROW18_epoch_ms_naive_float_clamps_to_30d_while_delta_exact", lean_txt)
        self.assertIn("CROW27_crow_v11_gate_supermodular_positive_hessian", lean_txt)


if __name__ == "__main__":
    unittest.main()
