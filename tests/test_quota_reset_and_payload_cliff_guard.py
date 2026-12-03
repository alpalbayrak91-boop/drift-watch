#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT OR Apache-2.0
"""Tests for drift_watch.quota_reset_and_payload_cliff_guard."""

from __future__ import annotations

from datetime import datetime, timezone
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from drift_watch.quota_reset_and_payload_cliff_guard import (
    EndpointQuotaCapabilitySpec,
    evaluate_quota_vs_infra_transition,
    parse_quota_reset_text_to_utc,
    rank_zero_overage_capability_routes,
)


class TestQuotaResetAndPayloadCliffGuard(unittest.TestCase):
    def test_zero_ascii_dollar_in_module_and_tests(self) -> None:
        mod_txt = (SRC_DIR / "drift_watch" / "quota_reset_and_payload_cliff_guard.py").read_text(encoding="utf-8")
        tst_txt = Path(__file__).read_text(encoding="utf-8")
        self.assertNotIn(chr(36), mod_txt)
        self.assertNotIn(chr(36), tst_txt)

    def test_quota_exhaustion_preserves_infra_counter_and_parses_cached_utc(self) -> None:
        now_u = datetime(2026, 12, 3, 13, 40, 0, tzinfo=timezone.utc)
        res = evaluate_quota_vs_infra_transition(
            is_quota_exhausted=True,
            infra_failures=7,
            quota_deferrals=2,
            max_infra_failures=8,
            live_reset_text="",
            cached_reset_text="15:07 UTC",
            now_utc=now_u,
            account_tz_name="UTC",
        )
        self.assertEqual(res["next_infra_failures"], 7)
        self.assertEqual(res["next_quota_deferrals"], 3)
        self.assertFalse(res["dead_letter_triggered"])
        self.assertEqual(res["next_state"], "DEFERRED_QUOTA_WAIT")
        self.assertEqual(res["wait_seconds"], 5_310)

    def test_infra_failure_reaches_dead_letter_at_threshold(self) -> None:
        now_u = datetime(2026, 12, 3, 13, 40, 0, tzinfo=timezone.utc)
        res = evaluate_quota_vs_infra_transition(
            is_quota_exhausted=False,
            infra_failures=7,
            quota_deferrals=2,
            max_infra_failures=8,
            now_utc=now_u,
        )
        self.assertEqual(res["next_infra_failures"], 8)
        self.assertTrue(res["dead_letter_triggered"])
        self.assertEqual(res["next_state"], "DEAD_LETTER_MANUAL_REVIEW")

    def test_parse_same_day_and_month_day_reset_strings(self) -> None:
        now_u = datetime(2026, 12, 3, 19, 35, 0, tzinfo=timezone.utc)
        wake1, src1 = parse_quota_reset_text_to_utc(
            "Resets at 2:31 AM",
            now_utc=now_u,
            default_tz_name="America/Chicago",
            post_reset_buffer_sec=90,
        )
        self.assertEqual(src1, "PARSED_SAME_DAY_LOCAL")
        self.assertEqual(wake1.isoformat(), "2026-12-04T08:32:30+00:00")

        wake2, src2 = parse_quota_reset_text_to_utc(
            "Resets Dec 6 at 12:29 PM",
            now_utc=now_u,
            default_tz_name="UTC",
            post_reset_buffer_sec=90,
        )
        self.assertEqual(src2, "PARSED_MONTH_DAY_LOCAL")
        self.assertEqual(wake2.isoformat(), "2026-12-06T12:30:30+00:00")

    def test_capability_router_enforces_zdr_sunset_and_lock80_tpm(self) -> None:
        specs = [
            EndpointQuotaCapabilitySpec(
                route_id="groq_120b_free",
                card_required=False,
                hard_cap_zero_overage=True,
                commercial_allowed=True,
                zdr_compliant=True,
                has_active_sunset=False,
                rpm_cap=30,
                tpm_cap=8_000,
                rpd_cap=1_000,
                max_payload_bytes=20_480,
                p95_latency_10kb_sec=2.4,
                error_rate_24h=0.015,
                supports_short_reply=True,
                supports_read_10kb=True,
                supports_tool_call=True,
            ),
            EndpointQuotaCapabilitySpec(
                route_id="non_zdr_free",
                card_required=False,
                hard_cap_zero_overage=True,
                commercial_allowed=True,
                zdr_compliant=False,
                has_active_sunset=False,
                rpm_cap=10,
                tpm_cap=100_000,
                rpd_cap=100,
                max_payload_bytes=65_536,
                p95_latency_10kb_sec=3.0,
                error_rate_24h=0.02,
                supports_short_reply=True,
                supports_read_10kb=True,
                supports_tool_call=True,
            ),
            EndpointQuotaCapabilitySpec(
                route_id="cliff_8kb",
                card_required=False,
                hard_cap_zero_overage=True,
                commercial_allowed=True,
                zdr_compliant=True,
                has_active_sunset=False,
                rpm_cap=20,
                tpm_cap=20_000,
                rpd_cap=500,
                max_payload_bytes=8_192,
                p95_latency_10kb_sec=5.0,
                error_rate_24h=0.05,
                supports_short_reply=True,
                supports_read_10kb=False,
                supports_tool_call=False,
            ),
        ]
        ranked = rank_zero_overage_capability_routes(
            specs,
            probe_kind="read_10kb",
            payload_bytes=10_240,
            estimated_tokens=3_000,
            requires_zdr=True,
            commercial_workload=True,
        )
        self.assertEqual([r["route_id"] for r in ranked], ["groq_120b_free"])
        self.assertEqual(ranked[0]["lock80_tpm"], 6_400)
        self.assertEqual(ranked[0]["safe_calls_per_min"], 2)


if __name__ == "__main__":
    unittest.main(verbosity=2)
