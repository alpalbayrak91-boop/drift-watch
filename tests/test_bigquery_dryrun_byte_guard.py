import unittest

from drift_watch.bigquery_dryrun_byte_guard import (
    BQ_DEFAULT_QUERY_CAP_BYTES,
    BQ_FREE_TIER_BYTES,
    BQ_LOCK80_BYTES,
    BQ_MIN_QUERY_BILLED_BYTES,
    BigQueryDryRunSpec,
    bq_overage_micro_usd,
    detect_heavy_blob_sql,
    effective_billed_bytes,
    evaluate_bigquery_dryrun,
    replay_31_query_patent_scan_trace,
)


class TestBigQueryDryRunByteGuard(unittest.TestCase):
    def test_heavy_blob_sql_rejected_before_billing(self) -> None:
        for sql in (
            "SELECT * FROM `patents-public-data.patents.publications` LIMIT 10",
            "SELECT p.* FROM `patents-public-data.patents.publications` p",
            "SELECT publication_number, description_localized FROM tbl",
            "SELECT publication_number, claims_localized FROM tbl",
        ):
            self.assertTrue(detect_heavy_blob_sql(sql))
            dec = evaluate_bigquery_dryrun(
                used_bytes=0,
                spec=BigQueryDryRunSpec(query_id="blob", sql=sql, dry_run_bytes=1024),
            )
            self.assertFalse(dec.allowed)
            self.assertEqual(dec.reason, "REJECT_HEAVY_UNPROJECTED_BLOB_COLUMN")
            self.assertEqual(dec.maximum_bytes_billed, 0)
            self.assertEqual(dec.projected_cumulative_bytes, 0)

    def test_per_query_cap_and_10mb_minimum_floor(self) -> None:
        self.assertEqual(effective_billed_bytes(0), 0)
        self.assertEqual(effective_billed_bytes(512), BQ_MIN_QUERY_BILLED_BYTES)

        small = evaluate_bigquery_dryrun(
            used_bytes=100,
            spec=BigQueryDryRunSpec(
                query_id="tiny",
                sql="SELECT publication_number FROM tbl WHERE country_code='US'",
                dry_run_bytes=512,
            ),
        )
        self.assertTrue(small.allowed)
        self.assertEqual(small.effective_billed_bytes, BQ_MIN_QUERY_BILLED_BYTES)
        self.assertEqual(small.maximum_bytes_billed, BQ_MIN_QUERY_BILLED_BYTES)
        self.assertEqual(small.projected_cumulative_bytes, 100 + BQ_MIN_QUERY_BILLED_BYTES)

        over_cap = evaluate_bigquery_dryrun(
            used_bytes=0,
            spec=BigQueryDryRunSpec(
                query_id="wide",
                sql="SELECT publication_number FROM tbl",
                dry_run_bytes=BQ_DEFAULT_QUERY_CAP_BYTES + 1,
            ),
        )
        self.assertFalse(over_cap.allowed)
        self.assertEqual(over_cap.reason, "REJECT_PER_QUERY_BYTE_CAP_EXCEEDED")

    def test_lock80_preserves_20pct_free_tier_headroom_and_zero_overage(self) -> None:
        near_cap = BQ_LOCK80_BYTES - 20 * BQ_MIN_QUERY_BILLED_BYTES
        ok_dec = evaluate_bigquery_dryrun(
            used_bytes=near_cap,
            spec=BigQueryDryRunSpec(
                query_id="fit",
                sql="SELECT publication_number FROM tbl",
                dry_run_bytes=15 * BQ_MIN_QUERY_BILLED_BYTES,
            ),
        )
        self.assertTrue(ok_dec.allowed)
        self.assertLessEqual(5 * ok_dec.projected_cumulative_bytes, 4 * BQ_FREE_TIER_BYTES)
        self.assertEqual(bq_overage_micro_usd(ok_dec.projected_cumulative_bytes), 0)

        blocked_dec = evaluate_bigquery_dryrun(
            used_bytes=ok_dec.projected_cumulative_bytes,
            spec=BigQueryDryRunSpec(
                query_id="overflow",
                sql="SELECT publication_number FROM tbl",
                dry_run_bytes=6 * BQ_MIN_QUERY_BILLED_BYTES,
            ),
        )
        self.assertFalse(blocked_dec.allowed)
        self.assertEqual(blocked_dec.reason, "REJECT_MONTHLY_LOCK80_CAP_EXCEEDED")

    def test_31_query_4260gb_replay_saves_17_965297_usd(self) -> None:
        summary = replay_31_query_patent_scan_trace()
        self.assertEqual(summary["total_queries"], 31)
        self.assertEqual(summary["unguarded_total_bytes"], 4_260_000_000_000)
        self.assertEqual(summary["unguarded_overage_micro_usd"], 17_965_297)
        self.assertEqual(summary["guarded_total_bytes"], 560_000_000_000)
        self.assertEqual(summary["guarded_overage_micro_usd"], 0)
        self.assertEqual(summary["saved_micro_usd"], 17_965_297)
        self.assertEqual(summary["blocked_heavy_blob"], 2)
        self.assertEqual(summary["blocked_per_query_cap"], 14)
        self.assertEqual(summary["blocked_monthly_lock80"], 0)
        self.assertEqual(summary["allowed_queries"], 15)

    def test_monotonicity_and_negative_input_fail_closed(self) -> None:
        spec = BigQueryDryRunSpec(
            query_id="mono",
            sql="SELECT publication_number FROM tbl",
            dry_run_bytes=25 * BQ_MIN_QUERY_BILLED_BYTES,
        )
        high = evaluate_bigquery_dryrun(used_bytes=500_000_000_000, spec=spec)
        low = evaluate_bigquery_dryrun(used_bytes=100_000_000_000, spec=spec)
        self.assertTrue(high.allowed)
        self.assertTrue(low.allowed)
        with self.assertRaises(ValueError):
            evaluate_bigquery_dryrun(used_bytes=-1, spec=spec)


if __name__ == "__main__":
    unittest.main()
