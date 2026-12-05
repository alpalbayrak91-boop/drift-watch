# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for `drift_watch.agentic_web_consent_quota_guard`."""
from __future__ import annotations

import importlib.util
import json
from pathlib import Path
import sys
import unittest

MODULE_PATH = (
    Path(__file__).resolve().parents[1]
    / "src"
    / "drift_watch"
    / "agentic_web_consent_quota_guard.py"
)
_SPEC = importlib.util.spec_from_file_location("agentic_web_consent_quota_guard", MODULE_PATH)
assert _SPEC is not None and _SPEC.loader is not None
_MOD = importlib.util.module_from_spec(_SPEC)
sys.modules[_SPEC.name] = _MOD
_SPEC.loader.exec_module(_MOD)

CompositionBudget = _MOD.CompositionBudget
canonical_network_key = _MOD.canonical_network_key
dispatch_remote_with_consent_pause = _MOD.dispatch_remote_with_consent_pause
format_provider_http_error = _MOD.format_provider_http_error
peek_remote_budget = _MOD.peek_remote_budget
remote_is_in_chain_canonical = _MOD.remote_is_in_chain_canonical
run_crn500_consent_quota_ablation = _MOD.run_crn500_consent_quota_ablation


class TestAgenticWebConsentQuotaGuard(unittest.TestCase):
    def test_subpath_cycle_detected_via_canonical_key(self) -> None:
        chain = ["https://site.example/redteam::desk_b"]
        self.assertTrue(
            remote_is_in_chain_canonical(
                "https://site.example/redteam/desk_b",
                "https://site.example/redteam",
                chain,
            )
        )
        self.assertFalse(
            remote_is_in_chain_canonical(
                "https://site.example/redteam/desk_c",
                "https://site.example/redteam",
                chain,
            )
        )
        self.assertEqual(
            canonical_network_key("https://SITE.example/redteam/", "desk_b"),
            "https://site.example/redteam/desk_b",
        )

    def test_peek_before_consent_eliminates_duplicate_peer_prompt(self) -> None:
        comp = CompositionBudget(deadline_ms=90_000, max_remote_calls=4, max_calls_per_peer=1)
        peer = canonical_network_key("https://tours.example/harbor_tours")
        first = dispatch_remote_with_consent_pause(comp, peer, 0, 400, True, repaired=True)
        second = dispatch_remote_with_consent_pause(comp, peer, 400, 400, True, repaired=True)
        self.assertTrue(first["network_contacted"])
        self.assertFalse(second["prompted_consent"])
        self.assertFalse(second["skipped_after_consent"])

    def test_consent_pause_preserves_remaining_deadline(self) -> None:
        comp = CompositionBudget(deadline_ms=2_000, max_remote_calls=4, max_calls_per_peer=1)
        peer = canonical_network_key("https://tours.example/harbor_tours")
        out = dispatch_remote_with_consent_pause(comp, peer, 500, 3_500, True, repaired=True)
        self.assertTrue(out["network_contacted"])
        self.assertFalse(out["skipped_after_consent"])
        self.assertEqual(comp.deadline_ms, 5_500)
        self.assertIsNone(peek_remote_budget(comp, "https://other.example/net", 5_499))

    def test_structured_http_429_401_503_messages(self) -> None:
        body_429 = json.dumps(
            [
                {
                    "error": {
                        "code": 429,
                        "message": "You exceeded your current quota, please check your plan and billing details.",
                        "status": "RESOURCE_EXHAUSTED",
                    }
                }
            ]
        )
        formatted = format_provider_http_error(429, body_429, "generativelanguage.googleapis.com")
        self.assertIn("HTTP 429", formatted)
        self.assertNotIn("{", formatted)
        self.assertNotIn("RESOURCE_EXHAUSTED", formatted)

    def test_crn500_zero_wasted_consents(self) -> None:
        ab = run_crn500_consent_quota_ablation(500)
        self.assertEqual(ab["repaired_wasted_consents"], 0)
        self.assertGreater(ab["legacy_wasted_consents"], 500)
        self.assertGreater(ab["repaired_completed_partner_calls"], ab["legacy_completed_partner_calls"])

    def test_zero_ascii36_in_source(self) -> None:
        self.assertNotIn(chr(36), MODULE_PATH.read_text(encoding="utf-8"))
        self.assertNotIn(chr(36), Path(__file__).read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
