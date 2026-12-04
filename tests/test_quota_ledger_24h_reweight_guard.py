# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for `drift_watch.quota_ledger_24h_reweight_guard`."""

from __future__ import annotations

import unittest

from drift_watch.quota_ledger_24h_reweight_guard import (
    ProviderLedgerWindow,
    beta_posterior_healthy,
    exceeds_30pct_24h_cliff,
    load_windows_with_pg17_fallback,
    rank_overflow_windows,
    resolve_pg17_quota_source,
    score_window_with_24h_guard,
)


class _MockCursor:
    def __init__(self, exists: bool):
        self.exists = exists
        self._sql = ""

    def execute(self, sql: str, params=None) -> None:
        self._sql = sql

    def fetchone(self):
        if "to_regclass" in self._sql:
            return ("public.alplab_konu5_kota_durum",) if self.exists else (None,)
        return None

    def fetchall(self):
        if self.exists:
            return [
                ("groq", 8800, 1000, 100, 25, 14, False),
                ("openrouter", 8600, 1000, 50, 40, 0, False),
            ]
        return [
            ("groq", 25, 14, 90, 32),
            ("openrouter", 40, 0, 60, 1),
            ("sambanova", 0, 2, 0, 5),
        ]


class _MockConn:
    def __init__(self, exists: bool):
        self._cur = _MockCursor(exists)

    def cursor(self) -> _MockCursor:
        return self._cur


class TestQuotaLedger24hReweightGuard(unittest.TestCase):
    def test_missing_table_fallback_avoids_undefined_table(self) -> None:
        self.assertEqual(resolve_pg17_quota_source(None), "quota_ledger_24h_fallback")
        mode, arms = load_windows_with_pg17_fallback(_MockConn(exists=False))
        self.assertEqual(mode, "quota_ledger_24h_fallback")
        self.assertEqual([a.provider for a in arms], ["groq", "openrouter", "sambanova"])

    def test_present_table_uses_primary(self) -> None:
        mode, arms = load_windows_with_pg17_fallback(_MockConn(exists=True))
        self.assertEqual(mode, "kota_durum_table")
        self.assertEqual(len(arms), 2)

    def test_groq_over_30pct_promotes_openrouter_and_quarantines_sambanova(self) -> None:
        arms = [
            ProviderLedgerWindow("groq", 8800, 9200, 25, 14, 90, 32),
            ProviderLedgerWindow("openrouter", 8600, 9500, 40, 0, 60, 1),
            ProviderLedgerWindow("sambanova", 8900, 10000, 0, 2, 0, 5),
        ]
        ranked = rank_overflow_windows(arms)
        self.assertEqual(ranked[0]["provider"], "openrouter")
        self.assertEqual(ranked[1]["provider"], "groq")
        self.assertEqual(ranked[1]["status"], "DEGRADED_24H_OVER_30PCT")
        self.assertGreater(ranked[0]["score_bps"], ranked[1]["score_bps"])
        self.assertFalse(ranked[2]["eligible"])

    def test_small_sample_and_exact_30pct_boundary(self) -> None:
        self.assertFalse(exceeds_30pct_24h_cliff(2, 5))
        self.assertFalse(exceeds_30pct_24h_cliff(7, 3))
        self.assertTrue(exceeds_30pct_24h_cliff(6, 4))

    def test_billing_and_beta_quarantine(self) -> None:
        self.assertFalse(beta_posterior_healthy(0, 4))
        ok, score, status = score_window_with_24h_guard(
            ProviderLedgerWindow("openrouter", 8600, 9500, 10, 0, 50, 0, billing_quarantined=True)
        )
        self.assertFalse(ok)
        self.assertEqual(score, -100000)
        self.assertEqual(status, "BILLING_QUARANTINE_402")


if __name__ == "__main__":
    unittest.main()
