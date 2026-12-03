# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for `quota_reset_and_index_cliff_guard.py` (CX-9, CX-10, TRT-940FE6FA, TRT-AED6AF03)."""

from __future__ import annotations

import pathlib
import unittest

from drift_watch.quota_reset_and_index_cliff_guard import (
    FIRECRAWL_AGENT_DEFAULT_PAID_CAP,
    FIRECRAWL_GOV_RPM,
    FIRECRAWL_INDEX_DAILY_LIMIT,
    FIRECRAWL_INDEX_LOCK80_DAILY,
    FIRECRAWL_RESEARCH_RPM,
    WorkerCounterState,
    compute_firecrawl_scrape_page_credits,
    evaluate_firecrawl_research_index_vs_scrape,
    parse_quota_reset_epoch_s,
    reconcile_firecrawl_v2_agent_settlement,
    run_quota_reset_and_index_cliff_crn,
    step_quota_vs_infra_state,
)


class TestQuotaResetAndIndexCliffGuard(unittest.TestCase):
    def test_01_cx9_research_and_gov_index_zero_credit_below_lock80(self) -> None:
        for ep, expected_rpm in (
            ("/v2/search/research/papers", FIRECRAWL_RESEARCH_RPM),
            ("/v2/search/research/papers/details", FIRECRAWL_RESEARCH_RPM),
            ("/v2/search/research/proteins", FIRECRAWL_RESEARCH_RPM),
            ("/v2/search/gov", FIRECRAWL_GOV_RPM),
        ):
            dec = evaluate_firecrawl_research_index_vs_scrape(
                endpoint=ep,
                daily_index_calls_used=799,
                available_paid_credits=0,
            )
            self.assertTrue(dec.allowed)
            self.assertEqual(dec.billed_credits, 0)
            self.assertEqual(dec.index_call_counted, 1)
            self.assertEqual(dec.rpm_ceiling, expected_rpm)

    def test_02_cx9_alexandria_search_source_zero_credit_vs_research_category_billed(self) -> None:
        free_dec = evaluate_firecrawl_research_index_vs_scrape(
            endpoint="/v2/search",
            daily_index_calls_used=120,
            available_paid_credits=0,
            sources=("alexandria",),
        )
        self.assertTrue(free_dec.allowed)
        self.assertEqual(free_dec.billed_credits, 0)

        paid_cat = evaluate_firecrawl_research_index_vs_scrape(
            endpoint="/v2/search",
            daily_index_calls_used=120,
            available_paid_credits=10,
            categories=("research",),
            pages=15,
        )
        self.assertTrue(paid_cat.allowed)
        self.assertEqual(paid_cat.billed_credits, 4)
        self.assertEqual(paid_cat.reason_code, "OK_BILLED_RESEARCH_CATEGORY_SEARCH")

    def test_03_cx9_index_daily_lock80_and_hard_1000_cap(self) -> None:
        blocked_800 = evaluate_firecrawl_research_index_vs_scrape(
            endpoint="/v2/search/research/papers",
            daily_index_calls_used=FIRECRAWL_INDEX_LOCK80_DAILY,
            available_paid_credits=500,
            enforce_lock80=True,
        )
        self.assertFalse(blocked_800.allowed)
        self.assertEqual(blocked_800.reason_code, "BLOCKED_INDEX_DAILY_LOCK80")

        blocked_1000 = evaluate_firecrawl_research_index_vs_scrape(
            endpoint="/v2/search/gov",
            daily_index_calls_used=FIRECRAWL_INDEX_DAILY_LIMIT,
            available_paid_credits=500,
            enforce_lock80=False,
        )
        self.assertFalse(blocked_1000.allowed)
        self.assertEqual(blocked_1000.reason_code, "BLOCKED_INDEX_DAILY_LIMIT_1000")

    def test_04_cx9_scrape_academic_pdf_bills_per_page_unless_parsers_empty(self) -> None:
        parsed_cost = compute_firecrawl_scrape_page_credits(
            pages=1, is_pdf=True, pdf_pages=18, pdf_parser_enabled=True
        )
        raw_cost = compute_firecrawl_scrape_page_credits(
            pages=1, is_pdf=True, pdf_pages=18, pdf_parser_enabled=False
        )
        self.assertEqual(parsed_cost, 18)
        self.assertEqual(raw_cost, 1)

        surcharged = compute_firecrawl_scrape_page_credits(
            pages=2,
            is_pdf=False,
            json_addons=1,
            zero_data_retention=True,
            redact_pii=True,
        )
        self.assertEqual(surcharged, 2 * (1 + 4 + 1 + 4))

    def test_05_cx10_agent_credit_limit_reached_full_refund_and_schema_gate(self) -> None:
        self.assertEqual(FIRECRAWL_AGENT_DEFAULT_PAID_CAP, 2500)
        s_valid = reconcile_firecrawl_v2_agent_settlement(
            escrowed_credits=80,
            status="failed",
            reported_credits_used=0,
            stop_reason="credit_limit_reached",
            has_partial=True,
            partial_schema_valid=True,
        )
        self.assertEqual(s_valid.billed_credits, 0)
        self.assertEqual(s_valid.refunded_credits, 80)
        self.assertTrue(s_valid.accept_partial)
        self.assertEqual(s_valid.reason_code, "REFUNDED_CREDIT_LIMIT_REACHED")

        s_invalid = reconcile_firecrawl_v2_agent_settlement(
            escrowed_credits=80,
            status="failed",
            reported_credits_used=0,
            stop_reason="credit_limit_reached",
            has_partial=True,
            partial_schema_valid=False,
        )
        self.assertFalse(s_invalid.accept_partial)

    def test_06_cx10_agent_completed_conservation_and_overbill_anomaly(self) -> None:
        s_ok = reconcile_firecrawl_v2_agent_settlement(
            escrowed_credits=100,
            status="completed",
            reported_credits_used=37,
        )
        self.assertEqual(s_ok.billed_credits, 37)
        self.assertEqual(s_ok.refunded_credits, 63)
        self.assertEqual(s_ok.overbill_credits, 0)
        self.assertEqual(s_ok.reason_code, "SETTLED_COMPLETED")

        s_over = reconcile_firecrawl_v2_agent_settlement(
            escrowed_credits=80,
            status="completed",
            reported_credits_used=95,
        )
        self.assertEqual(s_over.billed_credits, 80)
        self.assertEqual(s_over.refunded_credits, 0)
        self.assertEqual(s_over.overbill_credits, 15)
        self.assertEqual(s_over.reason_code, "AGENT_OVERBILL_ANOMALY")

    def test_07_trt_940fe6fa_parse_all_7_quota_reset_formats(self) -> None:
        now_s = 1796306400  # 2026-12-03T14:00:00Z

        p1 = parse_quota_reset_epoch_s("15:07 UTC", now_s, safety_buffer_s=90)
        self.assertTrue(p1.parsed_ok)
        self.assertEqual(p1.format_tag, "HHMM_UTC")
        self.assertEqual(p1.target_reset_epoch_s, 1796310420)
        self.assertEqual(p1.scheduled_epoch_s, 1796310510)

        p2 = parse_quota_reset_epoch_s(
            "Resets at 2:32 AM", now_s, tz_offset_minutes=-480, safety_buffer_s=90
        )
        self.assertTrue(p2.parsed_ok)
        self.assertEqual(p2.format_tag, "RESETS_AT_12H")
        self.assertGreater(p2.scheduled_epoch_s, now_s + 90)

        p3 = parse_quota_reset_epoch_s(
            "Resets Dec 6 at 12:29 PM", now_s, tz_offset_minutes=0, safety_buffer_s=90
        )
        self.assertTrue(p3.parsed_ok)
        self.assertEqual(p3.format_tag, "RESETS_MON_DAY_12H")
        self.assertGreater(p3.target_reset_epoch_s, now_s + 2 * 86400)

        p4 = parse_quota_reset_epoch_s(
            "08.12 11:07", now_s, tz_offset_minutes=180, safety_buffer_s=90
        )
        self.assertTrue(p4.parsed_ok)
        self.assertEqual(p4.format_tag, "DDMM_HHMM")

        p5 = parse_quota_reset_epoch_s("2026-12-03T16:30:00Z", now_s, safety_buffer_s=90)
        self.assertTrue(p5.parsed_ok)
        self.assertEqual(p5.format_tag, "ISO8601_UTC")
        self.assertEqual(p5.target_reset_epoch_s, now_s + 9000)

        p6 = parse_quota_reset_epoch_s("in 2h 15m", now_s, safety_buffer_s=90)
        self.assertTrue(p6.parsed_ok)
        self.assertEqual(p6.format_tag, "RELATIVE_DURATION")
        self.assertEqual(p6.target_reset_epoch_s, now_s + 8100)

        p7 = parse_quota_reset_epoch_s(str(now_s + 5000), now_s, safety_buffer_s=90)
        self.assertTrue(p7.parsed_ok)
        self.assertEqual(p7.format_tag, "UNIX_EPOCH")
        self.assertEqual(p7.scheduled_epoch_s, now_s + 5090)

        p_fb = parse_quota_reset_epoch_s("unparseable text", now_s, fallback_s=3600)
        self.assertFalse(p_fb.parsed_ok)
        self.assertEqual(p_fb.scheduled_epoch_s, now_s + 3600)

    def test_08_trt_aed6af03_and_6d10ac4f_quota_and_sohbet_never_bump_infra(self) -> None:
        now_s = 1796306400
        st = WorkerCounterState("BEKLIYOR", "SOHBET", 7, 0, 0, now_s)
        for step_i in range(25):
            st = step_quota_vs_infra_state(
                st, "KOTA_SINIR_DOLU", now_s + step_i * 60, reset_text="15:07 UTC"
            )
        self.assertEqual(st.infra_deneme, 7)
        self.assertEqual(st.kota_bekleme, 25)
        self.assertEqual(st.status, "BEKLIYOR_KOTA")

        st = step_quota_vs_infra_state(st, "MODEL_REDDI_SOHBET", now_s + 2000)
        self.assertEqual(st.dispatch_mode, "SOHBET")
        self.assertEqual(st.infra_deneme, 7)
        st = step_quota_vs_infra_state(st, "MODEL_REDDI_SOHBET", now_s + 2100)
        self.assertEqual(st.dispatch_mode, "ARGON_TASK")
        self.assertEqual(st.infra_deneme, 7)

        st_inf = step_quota_vs_infra_state(st, "INFRA_HATA", now_s + 2200)
        self.assertEqual(st_inf.infra_deneme, 8)
        self.assertEqual(st_inf.status, "ELLE_INCELEME")

    def test_09_crn_200_seeds_zero_false_manual_review_and_zero_premature_polls(self) -> None:
        res = run_quota_reset_and_index_cliff_crn(200)
        self.assertGreater(res["naive_false_manual_review_tasks"], 30)
        self.assertEqual(res["guarded_false_manual_review_tasks"], 0)
        self.assertGreater(res["naive_premature_polls"], 300)
        self.assertEqual(res["guarded_premature_polls"], 0)
        self.assertEqual(res["guarded_academic_credits_total"], 200)
        self.assertGreater(res["naive_academic_credits_total"], 2500)
        self.assertEqual(res["guarded_agent_phantom_billed_credits"], 0)
        self.assertGreater(res["naive_agent_phantom_billed_credits"], 4000)

    def test_10_strict_bool_rejection_and_zero_ascii36(self) -> None:
        with self.assertRaises(TypeError):
            compute_firecrawl_scrape_page_credits(pages=True)  # type: ignore[arg-type]
        with self.assertRaises(TypeError):
            parse_quota_reset_epoch_s("15:07 UTC", now_epoch_s=False)  # type: ignore[arg-type]
        mod_file = (
            pathlib.Path(__file__).resolve().parent.parent
            / "src"
            / "drift_watch"
            / "quota_reset_and_index_cliff_guard.py"
        )
        self.assertNotIn(chr(36), mod_file.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
