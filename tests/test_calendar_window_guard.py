# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
from __future__ import annotations

import json
import shutil
import subprocess
import unittest

from drift_watch import (
    EPOCH_2026_START_MS,
    EPOCH_2100_END_MS,
    QuotaWindowLedger,
    civil_from_days,
    days_from_civil,
    is_valid_gregorian_date,
    is_within_symmetric_day_window,
    lock80_daily_cap_allows,
    parse_strict_iso8601_utc,
)


class TestCalendarWindowGuard(unittest.TestCase):
    def test_gregorian_bijection_exhaustive_era(self) -> None:
        self.assertEqual(days_from_civil(1970, 1, 1), 0)
        self.assertEqual(days_from_civil(2026, 1, 1) * 86_400_000, EPOCH_2026_START_MS)
        self.assertEqual(days_from_civil(2100, 1, 1) * 86_400_000, EPOCH_2100_END_MS)
        start = days_from_civil(1999, 1, 1)
        end = days_from_civil(2101, 12, 31)
        for z in range(start, end + 1, 17):
            y, m, d = civil_from_days(z)
            self.assertTrue(is_valid_gregorian_date(y, m, d))
            self.assertEqual(days_from_civil(y, m, d), z)

    def test_regex_bypass_dates_and_invisible_chars_rejected(self) -> None:
        bad_inputs = [
            "2026-02-29T02:45:00Z",
            "2026-02-30T02:45:00Z",
            "2026-02-31T02:45:00Z",
            "2026-04-31T02:45:00Z",
            "2026-11-31T02:45:00Z",
            "2100-02-29T00:00:00Z",
            "2026-11-28T24:00:00Z",
            "2026-11-28T02:45:00XXXXZ",
            "2026-11-28T02:45:00Z\u200b",
            "1999-12-31T23:59:59Z",
            "2100-01-01T00:00:00Z",
        ]
        for bad in bad_inputs:
            with self.assertRaises(ValueError, msg=bad):
                parse_strict_iso8601_utc(bad)
        ok_leap = parse_strict_iso8601_utc("2028-02-29T12:34:56.789Z")
        self.assertEqual(ok_leap.utc_day, "2028-02-29")
        self.assertFalse(is_valid_gregorian_date(True, 1, 1))

    def test_symmetric_cooldown_blocks_forward_and_backdated_replays(self) -> None:
        ledger = QuotaWindowLedger(free_tier_daily_writes=100, writes_per_event=3, cooldown_days=90)
        r1 = ledger.record_event(
            subject_id="sub_alpha",
            cycle_id="2026-11",
            action="pause_30d",
            created_at_utc="2026-11-28T02:45:00Z",
            enforce_cooldown=True,
        )
        self.assertEqual(r1["status"], 201)
        self.assertEqual(r1["billed_writes"], 3)

        r_dup = ledger.record_event(
            subject_id="sub_alpha",
            cycle_id="2026-11",
            action="pause_30d",
            created_at_utc="2026-11-28T02:45:00Z",
            enforce_cooldown=True,
        )
        self.assertEqual(r_dup["status"], 200)
        self.assertEqual(r_dup["billed_writes"], 0)
        self.assertEqual(r_dup["jcs_sha256"], r1["jcs_sha256"])

        r_conflict = ledger.record_event(
            subject_id="sub_alpha",
            cycle_id="2026-11",
            action="confirm_cancel",
            created_at_utc="2026-11-28T02:46:00Z",
            enforce_cooldown=False,
        )
        self.assertEqual(r_conflict["status"], 409)

        r_fwd89 = ledger.record_event(
            subject_id="sub_alpha",
            cycle_id="2027-02a",
            action="pause_30d",
            created_at_utc="2027-02-25T02:45:00Z",
            enforce_cooldown=True,
        )
        self.assertEqual(r_fwd89["status"], 409)
        r_back79 = ledger.record_event(
            subject_id="sub_alpha",
            cycle_id="2026-09",
            action="pause_30d",
            created_at_utc="2026-09-10T02:45:00Z",
            enforce_cooldown=True,
        )
        self.assertEqual(r_back79["status"], 409)
        r_ok90 = ledger.record_event(
            subject_id="sub_alpha",
            cycle_id="2027-02b",
            action="pause_30d",
            created_at_utc="2027-02-26T02:45:00Z",
            enforce_cooldown=True,
        )
        self.assertEqual(r_ok90["status"], 201)

    def test_lock80_cap_and_node_utc_parity(self) -> None:
        self.assertTrue(lock80_daily_cap_allows(79_997, 3, 100_000))
        self.assertFalse(lock80_daily_cap_allows(79_998, 3, 100_000))
        self.assertTrue(is_within_symmetric_day_window(100, 11, 90))
        self.assertFalse(is_within_symmetric_day_window(100, 10, 90))
        node_bin = shutil.which("node")
        if node_bin:
            ts = parse_strict_iso8601_utc("2028-02-29T23:59:59.999Z")
            proc = subprocess.run(
                [node_bin, "-e", "console.log(JSON.stringify(Date.UTC(2028, 1, 29, 23, 59, 59, 999)))"],
                capture_output=True,
                text=True,
                check=True,
            )
            self.assertEqual(ts.epoch_ms, json.loads(proc.stdout.strip()))


if __name__ == "__main__":
    unittest.main()
