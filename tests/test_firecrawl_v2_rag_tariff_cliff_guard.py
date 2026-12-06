# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit, boundary, KURAL-3 zero-chr36, and CRN-500 ablation tests for
firecrawl_v2_rag_tariff_cliff_guard.
"""

from __future__ import annotations

import pathlib
import sys
import unittest

try:
    from drift_watch.firecrawl_v2_rag_tariff_cliff_guard import (
        audit_firecrawl_v2_scrape_cost,
        compute_deepseek_flash_cost_micro_usd,
        compute_firecrawl_effective_payg_cap_usd,
        compute_firecrawl_search_credits,
        evaluate_pinecone_starter_guard,
        evaluate_voyage_v4_admission,
        is_deepseek_utc_peak,
        pinecone_starter_monthly_embed_quota,
        route_llamaparse_payg_job,
        run_crn500_firecrawl_v2_rag_tariff_ablation,
    )
except ModuleNotFoundError:
    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
    from firecrawl_v2_rag_tariff_cliff_guard import (  # type: ignore[no-redef]
        audit_firecrawl_v2_scrape_cost,
        compute_deepseek_flash_cost_micro_usd,
        compute_firecrawl_effective_payg_cap_usd,
        compute_firecrawl_search_credits,
        evaluate_pinecone_starter_guard,
        evaluate_voyage_v4_admission,
        is_deepseek_utc_peak,
        pinecone_starter_monthly_embed_quota,
        route_llamaparse_payg_job,
        run_crn500_firecrawl_v2_rag_tariff_ablation,
    )


class TestFirecrawlV2RagTariffCliffGuard(unittest.TestCase):
    def test_firecrawl_x_com_30x_grok_surcharge(self) -> None:
        base = audit_firecrawl_v2_scrape_cost(
            "https://x.com/openai/status/1",
            remaining_credits=500,
            json_format=False,
            allow_premium_domains=False,
        )
        self.assertFalse(base.allowed)
        self.assertEqual(base.estimated_credits, 30)
        self.assertEqual(base.route_kind, "x_grok_enrichment")
        self.assertIn("X_COM_30X_GROK_SURCHARGE", base.reason_codes)
        self.assertIn("BLOCKED_PREMIUM_ENRICHMENT_DOMAIN", base.reason_codes)

        with_json = audit_firecrawl_v2_scrape_cost(
            "https://mobile.twitter.com/user/status/2",
            remaining_credits=500,
            json_format=True,
            allow_premium_domains=True,
            per_call_credit_cap=50,
        )
        self.assertTrue(with_json.allowed)
        self.assertEqual(with_json.estimated_credits, 34)

    def test_firecrawl_linkedin_enrichment_tiers_and_no_idempotency(self) -> None:
        expected = [
            ("full_enrich", False, 5),
            ("data_legion_base", False, 10),
            ("apollo", False, 30),
            ("data_legion_premium", True, 44),
        ]
        for provider, json_flag, exp_credits in expected:
            res = audit_firecrawl_v2_scrape_cost(
                "https://www.linkedin.com/in/founder-profile",
                remaining_credits=500,
                json_format=json_flag,
                linkedin_provider=provider,
                allow_premium_domains=True,
                per_call_credit_cap=50,
            )
            self.assertEqual(res.estimated_credits, exp_credits)
            self.assertFalse(res.idempotency_key_effective)
            self.assertIn("LINKEDIN_ENRICHMENT_NO_IDEMPOTENCY", res.reason_codes)

    def test_firecrawl_zero_doc_security_scan_charges(self) -> None:
        both = audit_firecrawl_v2_scrape_cost(
            "https://example.org/empty",
            remaining_credits=100,
            doc_returned=False,
            check_prompt_injection=True,
            threat_scan=True,
        )
        self.assertEqual(both.estimated_credits, 7)
        self.assertIn("ZERO_DOC_SECURITY_SCAN_SURCHARGE", both.reason_codes)

        none_on = audit_firecrawl_v2_scrape_cost(
            "https://example.org/empty",
            remaining_credits=100,
            doc_returned=False,
            check_prompt_injection=False,
            threat_scan=False,
        )
        self.assertEqual(none_on.estimated_credits, 0)

    def test_firecrawl_pdf_redact_pii_1_plus_5p_stacking(self) -> None:
        res = audit_firecrawl_v2_scrape_cost(
            "https://example.org/report.pdf",
            remaining_credits=500,
            pdf_pages=20,
            redact_pii=True,
            per_call_credit_cap=15,
        )
        self.assertEqual(res.estimated_credits, 1 + 5 * 20)
        self.assertFalse(res.allowed)
        self.assertEqual(res.recommended_action, "reroute_llamaparse_fast_local_pii")

    def test_firecrawl_http_404_still_bills_and_flags_discard(self) -> None:
        res = audit_firecrawl_v2_scrape_cost(
            "https://example.org/missing-page",
            remaining_credits=100,
            json_format=True,
            doc_returned=True,
            upstream_status_code=404,
        )
        self.assertTrue(res.allowed)
        self.assertEqual(res.estimated_credits, 5)
        self.assertIn("UPSTREAM_HTTP_404_STILL_BILLED_ON_DOC", res.reason_codes)
        self.assertEqual(res.recommended_action, "discard_error_doc_do_not_cache_or_retry")

    def test_firecrawl_search_ceil_and_payg_5usd_rounding(self) -> None:
        self.assertEqual(compute_firecrawl_search_credits(0), 0)
        self.assertEqual(compute_firecrawl_search_credits(10), 2)
        self.assertEqual(compute_firecrawl_search_credits(11), 4)
        self.assertEqual(compute_firecrawl_effective_payg_cap_usd(19), 15)
        self.assertEqual(compute_firecrawl_effective_payg_cap_usd(20), 20)

    def test_pinecone_dec31_cliff_and_rerank_gates(self) -> None:
        self.assertEqual(pinecone_starter_monthly_embed_quota(20261231), 10_000_000)
        self.assertEqual(pinecone_starter_monthly_embed_quota(20270101), 5_000_000)

        ok = evaluate_pinecone_starter_guard(
            yyyymmdd=20270102,
            used_embed_tokens=3_900_000,
            requested_embed_tokens=100_000,
            rerank_model="bge-reranker-v2-m3",
            used_rerank_requests=399,
        )
        self.assertTrue(ok.allowed)

        bad_cohere = evaluate_pinecone_starter_guard(
            yyyymmdd=20261206,
            used_embed_tokens=100_000,
            requested_embed_tokens=10_000,
            rerank_model="cohere-rerank-4-fast",
        )
        self.assertFalse(bad_cohere.allowed)
        self.assertIn("RERANK_MODEL_UNAVAILABLE_ON_STARTER", bad_cohere.reason_codes)

        bad_v0 = evaluate_pinecone_starter_guard(
            yyyymmdd=20261206,
            used_embed_tokens=100_000,
            requested_embed_tokens=10_000,
            rerank_model="pinecone-rerank-v0",
        )
        self.assertFalse(bad_v0.allowed)
        self.assertIn("RERANK_MODEL_DEPRECATED_512_TOK_TRAP", bad_v0.reason_codes)

    def test_llamaparse_payg_tiers_and_storage_gate(self) -> None:
        fast = route_llamaparse_payg_job(pages=50, has_native_text_layer=True)
        self.assertTrue(fast.allowed)
        self.assertEqual(fast.selected_tier, "fast")
        self.assertEqual(fast.estimated_credits, 50)

        plus = route_llamaparse_payg_job(
            pages=400,
            has_native_text_layer=False,
            is_handwritten_or_complex_scan=True,
        )
        self.assertEqual(plus.selected_tier, "agentic_plus")
        self.assertEqual(plus.estimated_credits, 10_000)
        self.assertFalse(plus.allowed)
        self.assertIn("PAYG_LOCK80_8000_CREDITS_EXCEEDED", plus.reason_codes)

    def test_voyage_v4_card_gate_and_multimodal_pixel_bounds(self) -> None:
        no_card = evaluate_voyage_v4_admission(
            model="voyage-4-lite",
            payment_method_added=False,
            requested_tokens=10_000,
        )
        self.assertFalse(no_card.allowed)
        self.assertIn("VOYAGE_TIER1_PAYMENT_METHOD_REQUIRED", no_card.reason_codes)

        thumb = evaluate_voyage_v4_admission(
            model="voyage-multimodal-3.5",
            payment_method_added=True,
            requested_tokens=1_000,
            image_dimensions=(100, 100),
        )
        self.assertTrue(thumb.allowed)
        self.assertEqual(thumb.billed_pixels, 50_000)

        huge = evaluate_voyage_v4_admission(
            model="voyage-multimodal-3.5",
            payment_method_added=True,
            requested_tokens=1_000,
            image_dimensions=(4000, 3000),
        )
        self.assertTrue(huge.allowed)
        self.assertEqual(huge.billed_pixels, 2_000_000)

    def test_deepseek_133_of_168_offpeak_and_exact_2x_rates(self) -> None:
        peak_count = sum(
            1 for wd in range(7) for hr in range(24) if is_deepseek_utc_peak(wd, hr)
        )
        self.assertEqual(peak_count, 35)
        self.assertEqual(168 - peak_count, 133)

        offpeak_cost = compute_deepseek_flash_cost_micro_usd(
            weekday_mon0=5,
            hour_utc=12,
            cache_hit_tokens=1_000_000,
            cache_miss_tokens=1_000_000,
            output_tokens=1_000_000,
        )
        peak_cost = compute_deepseek_flash_cost_micro_usd(
            weekday_mon0=0,
            hour_utc=2,
            cache_hit_tokens=1_000_000,
            cache_miss_tokens=1_000_000,
            output_tokens=1_000_000,
        )
        self.assertEqual(offpeak_cost, 753_000)
        self.assertEqual(peak_cost, 1_506_000)
        self.assertEqual(peak_cost, 2 * offpeak_cost)

    def test_strict_bool_rejection_and_crn500_determinism(self) -> None:
        with self.assertRaises(TypeError):
            compute_firecrawl_search_credits(True)  # type: ignore[arg-type]

        r1 = run_crn500_firecrawl_v2_rag_tariff_ablation(500)
        r2 = run_crn500_firecrawl_v2_rag_tariff_ablation(500)
        self.assertEqual(r1["crn_sha256"], r2["crn_sha256"])
        self.assertGreater(float(r1["firecrawl_credit_reduction_pct"]), 75.0)
        self.assertEqual(r1["guarded_error_doc_retries_billed"], 0)
        self.assertEqual(r1["guarded_pinecone_post_cliff_429_hits"], 0)


if __name__ == "__main__":
    unittest.main()
