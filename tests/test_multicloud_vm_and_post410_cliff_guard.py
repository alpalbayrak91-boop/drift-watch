# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for multi-cloud free-tier VM billing cliffs and post-410 endpoint guard."""

from __future__ import annotations

import ast
from pathlib import Path
import unittest

import drift_watch as dw
from drift_watch.multicloud_vm_and_post410_cliff_guard import (
    AWS_FREE_PLAN_MAX_MONTHS,
    AWS_FREE_PLAN_MAX_TOTAL_MICRO_USD,
    FIRECRAWL_V1_SUNSET_EPOCH_SEC,
    FIREWORKS_COMPANION_CREDIT_MICRO_USD,
    FIREWORKS_COMPANION_VALIDITY_DAYS,
    GPU_ALLOWED_WORKLOADS,
    GPU_CREDIT_VALIDITY_HOURS,
    GPU_DEV_CREDIT_POOL_MICRO_USD,
    GPU_MI300X_HOURLY_RATE_MICRO_USD,
    HOURS_IN_30_DAY_MONTH,
    HOURS_IN_31_DAY_MONTH,
    OCI_A1_FLEX_MAX_RAM_GB_PER_OCPU,
    OCI_A1_FLEX_MIN_RAM_GB_PER_OCPU,
    OCI_A1_FREE_GB_HOURS_MONTHLY,
    OCI_A1_FREE_OCPU_HOURS_MONTHLY,
    OCI_A1_MAX_ZERO_USD_OCPUS_31D,
    OCI_A1_MAX_ZERO_USD_RAM_GB_31D,
    OCI_BLOCK_FREE_TOTAL_GB,
    OCI_BOOT_MIN_VOLUME_GB,
    OCI_OBJECT_FREE_TOTAL_GB,
    classify_and_route_post410_endpoint,
    compute_gpu_credit_burn_micro_usd,
    compute_oci_a1_monthly_overage_micro_usd,
    evaluate_aws_free_plan_bridge,
    evaluate_gpu_cloud_dispatch,
    evaluate_oci_always_free_topology,
    normalize_firecrawl_endpoint_path,
    normalize_gpu_workload_slug,
)


class TestMulticloudVmAndPost410CliffGuard(unittest.TestCase):
    """Comprehensive deterministic tests for OCI, GPU Cloud, AWS, and post-410 guards."""

    def test_oci_a1_post_june2026_exact_2x12_vs_stale_4x24_overage(self) -> None:
        self.assertEqual(OCI_A1_FREE_OCPU_HOURS_MONTHLY, 1_500)
        self.assertEqual(OCI_A1_FREE_GB_HOURS_MONTHLY, 9_000)
        self.assertEqual(OCI_A1_MAX_ZERO_USD_OCPUS_31D, 2)
        self.assertEqual(OCI_A1_MAX_ZERO_USD_RAM_GB_31D, 12)
        self.assertEqual(
            compute_oci_a1_monthly_overage_micro_usd(2, 12, HOURS_IN_31_DAY_MONTH), 0
        )
        self.assertEqual(
            compute_oci_a1_monthly_overage_micro_usd(4, 24, HOURS_IN_31_DAY_MONTH),
            28_044_000,
        )
        self.assertEqual(
            compute_oci_a1_monthly_overage_micro_usd(4, 24, HOURS_IN_30_DAY_MONTH),
            26_220_000,
        )
        self.assertEqual(
            compute_oci_a1_monthly_overage_micro_usd(3, 12, HOURS_IN_31_DAY_MONTH),
            7_320_000,
        )
        self.assertEqual(
            compute_oci_a1_monthly_overage_micro_usd(2, 13, HOURS_IN_31_DAY_MONTH),
            1_008_000,
        )

    def test_oci_always_free_topology_safe_14gb_200gb_layout(self) -> None:
        decision = evaluate_oci_always_free_topology(
            a1_ocpus=2,
            a1_ram_gb=12,
            e2_micro_instances=2,
            boot_volumes_gb=(100, 50, 50),
            extra_block_gb=0,
            object_storage_gb=15,
            payg_upgraded=True,
            card_is_prepaid_or_virtual=False,
            compartment_quota_locked=True,
        )
        self.assertTrue(decision.admissible_zero_usd)
        self.assertEqual(decision.monthly_overage_micro_usd, 0)
        self.assertEqual(decision.total_block_gb, OCI_BLOCK_FREE_TOTAL_GB)
        self.assertFalse(decision.object_trial_deletion_risk)
        self.assertFalse(decision.card_rejected)
        self.assertEqual(decision.violation_codes, ())

    def test_oci_rejects_prepaid_card_unlocked_payg_boot_min_and_object_cliff(self) -> None:
        rejected = evaluate_oci_always_free_topology(
            a1_ocpus=4,
            a1_ram_gb=24,
            e2_micro_instances=3,
            boot_volumes_gb=(46, 50, 50, 60),
            extra_block_gb=10,
            object_storage_gb=25,
            payg_upgraded=False,
            card_is_prepaid_or_virtual=True,
            compartment_quota_locked=False,
        )
        self.assertFalse(rejected.admissible_zero_usd)
        self.assertEqual(rejected.monthly_overage_micro_usd, 28_044_000)
        self.assertTrue(rejected.object_trial_deletion_risk)
        self.assertTrue(rejected.card_rejected)
        self.assertIn("OCI_BOOT_VOLUME_BELOW_47GB_MIN", rejected.violation_codes)
        self.assertIn("OCI_A1_OCPU_HOURS_EXCEED_1500_CAP", rejected.violation_codes)
        self.assertIn("OCI_A1_GB_HOURS_EXCEED_9000_CAP", rejected.violation_codes)
        self.assertIn("OCI_E2_MICRO_EXCEEDS_2_INSTANCE_CAP", rejected.violation_codes)
        self.assertIn("OCI_BLOCK_STORAGE_EXCEEDS_200GB_CAP", rejected.violation_codes)
        self.assertIn("OCI_OBJECT_STORAGE_TRIAL_DELETION_CLIFF", rejected.violation_codes)
        self.assertIn("OCI_PREPAID_OR_VIRTUAL_CARD_REJECTED", rejected.violation_codes)
        self.assertEqual(OCI_BOOT_MIN_VOLUME_GB, 47)
        self.assertEqual(OCI_OBJECT_FREE_TOTAL_GB, 20)

        unlocked_payg = evaluate_oci_always_free_topology(
            a1_ocpus=2,
            a1_ram_gb=12,
            e2_micro_instances=0,
            boot_volumes_gb=(50,),
            payg_upgraded=True,
            card_is_prepaid_or_virtual=False,
            compartment_quota_locked=False,
        )
        self.assertFalse(unlocked_payg.admissible_zero_usd)
        self.assertEqual(
            unlocked_payg.violation_codes, ("OCI_PAYG_COMPARTMENT_QUOTA_UNLOCKED",)
        )

    def test_oci_rejects_phantom_shape_flex_ratio_short_month_and_over_month_hours(self) -> None:
        self.assertEqual(OCI_A1_FLEX_MIN_RAM_GB_PER_OCPU, 1)
        self.assertEqual(OCI_A1_FLEX_MAX_RAM_GB_PER_OCPU, 64)

        phantom_zero_ram = evaluate_oci_always_free_topology(
            a1_ocpus=2,
            a1_ram_gb=0,
            e2_micro_instances=0,
            boot_volumes_gb=(50,),
        )
        self.assertFalse(phantom_zero_ram.admissible_zero_usd)
        self.assertIn(
            "OCI_A1_DEGENERATE_SHAPE_OCPU_RAM_MISMATCH", phantom_zero_ram.violation_codes
        )

        phantom_zero_ocpu = evaluate_oci_always_free_topology(
            a1_ocpus=0,
            a1_ram_gb=12,
            e2_micro_instances=0,
            boot_volumes_gb=(50,),
        )
        self.assertFalse(phantom_zero_ocpu.admissible_zero_usd)
        self.assertIn(
            "OCI_A1_DEGENERATE_SHAPE_OCPU_RAM_MISMATCH", phantom_zero_ocpu.violation_codes
        )

        bad_flex_ratio = evaluate_oci_always_free_topology(
            a1_ocpus=2,
            a1_ram_gb=1,
            e2_micro_instances=0,
            boot_volumes_gb=(50,),
        )
        self.assertFalse(bad_flex_ratio.admissible_zero_usd)
        self.assertIn(
            "OCI_A1_FLEX_RAM_PER_OCPU_OUT_OF_RANGE", bad_flex_ratio.violation_codes
        )

        # Sub-month window gaming: 13 GB passes 672h February (8,736 <= 9,000) but bills in 744h March
        feb_trap = evaluate_oci_always_free_topology(
            a1_ocpus=2,
            a1_ram_gb=13,
            e2_micro_instances=0,
            boot_volumes_gb=(50,),
            hours_in_month=672,
        )
        self.assertFalse(feb_trap.admissible_zero_usd)
        self.assertEqual(feb_trap.monthly_overage_micro_usd, 0)
        self.assertIn("OCI_A1_NON_SUSTAINABLE_31D_24X7_WINDOW", feb_trap.violation_codes)

        one_hour_game = evaluate_oci_always_free_topology(
            a1_ocpus=1500,
            a1_ram_gb=9000,
            e2_micro_instances=0,
            boot_volumes_gb=(50,),
            hours_in_month=1,
        )
        self.assertFalse(one_hour_game.admissible_zero_usd)
        self.assertIn(
            "OCI_A1_NON_SUSTAINABLE_31D_24X7_WINDOW", one_hour_game.violation_codes
        )

        # CE-5B: hours_in_month > 744 (impossible Gregorian month) must raise ValueError
        for invalid_hours in (0, 745, 800):
            with self.assertRaises(ValueError):
                compute_oci_a1_monthly_overage_micro_usd(2, 12, invalid_hours)
            with self.assertRaises(ValueError):
                evaluate_oci_always_free_topology(
                    a1_ocpus=2,
                    a1_ram_gb=12,
                    e2_micro_instances=0,
                    boot_volumes_gb=(50,),
                    hours_in_month=invalid_hours,
                )

        with self.assertRaises(TypeError):
            evaluate_oci_always_free_topology(
                a1_ocpus=2,
                a1_ram_gb=12,
                e2_micro_instances=0,
                boot_volumes_gb=[50],  # type: ignore[arg-type]
            )

    def test_gpu_cloud_powered_off_full_rate_burn_and_patent_tou_block(self) -> None:
        self.assertEqual(GPU_DEV_CREDIT_POOL_MICRO_USD, 100_000_000)
        self.assertEqual(GPU_MI300X_HOURLY_RATE_MICRO_USD, 1_990_000)
        self.assertEqual(GPU_CREDIT_VALIDITY_HOURS, 720)
        self.assertEqual(FIREWORKS_COMPANION_CREDIT_MICRO_USD, 50_000_000)
        self.assertEqual(FIREWORKS_COMPANION_VALIDITY_DAYS, 90)
        self.assertEqual(len(GPU_ALLOWED_WORKLOADS), 3)

        self.assertEqual(
            compute_gpu_credit_burn_micro_usd(50, 0, destroyed_hours=500), 99_500_000
        )
        ok_job = evaluate_gpu_cloud_dispatch(
            workload_kind="lean_formal_verification",
            active_hours=50,
            powered_off_hours=0,
            elapsed_hours_since_activation=240,
            teardown_action="destroy",
        )
        self.assertTrue(ok_job.dispatch_allowed)
        self.assertEqual(ok_job.remaining_credit_micro_usd, 500_000)
        self.assertEqual(ok_job.powered_off_leak_micro_usd, 0)

        leaked_job = evaluate_gpu_cloud_dispatch(
            workload_kind="patent_analysis",
            active_hours=10,
            powered_off_hours=41,
            elapsed_hours_since_activation=721,
            teardown_action="power_off",
        )
        self.assertFalse(leaked_job.dispatch_allowed)
        self.assertEqual(leaked_job.burn_micro_usd, 101_490_000)
        self.assertEqual(leaked_job.powered_off_leak_micro_usd, 81_590_000)
        self.assertIn("GPU_TOU_PATENT_WORKLOAD_PROHIBITED", leaked_job.violation_codes)
        self.assertIn(
            "GPU_TEARDOWN_MUST_BE_DESTROY_NOT_POWER_OFF", leaked_job.violation_codes
        )
        self.assertIn("GPU_POWERED_OFF_FULL_RATE_LEAK", leaked_job.violation_codes)
        self.assertIn("GPU_CREDIT_30D_WINDOW_EXPIRED", leaked_job.violation_codes)
        self.assertIn(
            "GPU_CREDIT_POOL_EXHAUSTED_DATA_DESTROY_RISK", leaked_job.violation_codes
        )

    def test_gpu_cloud_blocks_camelcase_patent_allowlist_bypass_and_temporal_paradox(self) -> None:
        self.assertEqual(normalize_gpu_workload_slug("patentAnalysis"), "patent_analysis")
        self.assertEqual(
            normalize_gpu_workload_slug("leanFormalVerification"),
            "lean_formal_verification",
        )
        for variant in ("patentAnalysis", "patent-analysis", "PATROLL_prior_art", "prior-art-search"):
            blocked = evaluate_gpu_cloud_dispatch(
                workload_kind=variant,
                active_hours=5,
                powered_off_hours=0,
                elapsed_hours_since_activation=10,
                teardown_action="destroy",
            )
            self.assertFalse(blocked.dispatch_allowed)
            self.assertIn("GPU_TOU_PATENT_WORKLOAD_PROHIBITED", blocked.violation_codes)

        unapproved = evaluate_gpu_cloud_dispatch(
            workload_kind="crypto_mining_arbitrary",
            active_hours=5,
            powered_off_hours=0,
            elapsed_hours_since_activation=10,
            teardown_action="destroy",
        )
        self.assertFalse(unapproved.dispatch_allowed)
        self.assertIn("GPU_WORKLOAD_NOT_IN_APPROVED_ALLOWLIST", unapproved.violation_codes)

        temporal_paradox = evaluate_gpu_cloud_dispatch(
            workload_kind="combinatoricsSearch",
            active_hours=50,
            powered_off_hours=0,
            elapsed_hours_since_activation=1,
            teardown_action="destroy",
        )
        self.assertFalse(temporal_paradox.dispatch_allowed)
        self.assertIn("GPU_BILLED_HOURS_EXCEED_ELAPSED_WINDOW", temporal_paradox.violation_codes)

    def test_aws_free_plan_6m_credit_bridge_non_permanence(self) -> None:
        self.assertEqual(AWS_FREE_PLAN_MAX_MONTHS, 6)
        self.assertEqual(AWS_FREE_PLAN_MAX_TOTAL_MICRO_USD, 200_000_000)

        valid_bridge = evaluate_aws_free_plan_bridge(
            months_elapsed=2,
            earned_credits_micro_usd=160_000_000,
            cumulative_compute_ebs_micro_usd=40_000_000,
            public_ipv4_hours=1488,
            requires_permanent_zero_usd=False,
        )
        self.assertTrue(valid_bridge.bridge_admissible)
        self.assertEqual(valid_bridge.ipv4_burn_micro_usd, 7_440_000)
        self.assertEqual(valid_bridge.total_burn_micro_usd, 47_440_000)

        invalid_perm = evaluate_aws_free_plan_bridge(
            months_elapsed=6,
            earned_credits_micro_usd=100_000_000,
            cumulative_compute_ebs_micro_usd=98_000_000,
            public_ipv4_hours=744,
            requires_permanent_zero_usd=True,
        )
        self.assertFalse(invalid_perm.bridge_admissible)
        self.assertIn("AWS_FREE_PLAN_NON_PERMANENT_6M_CLIFF", invalid_perm.violation_codes)
        self.assertIn("AWS_FREE_PLAN_6M_TERM_EXPIRED", invalid_perm.violation_codes)
        self.assertIn("AWS_FREE_PLAN_CREDIT_EXHAUSTED", invalid_perm.violation_codes)

    def test_post410_endpoint_router_sunset_and_no_retry_invariants(self) -> None:
        self.assertEqual(FIRECRAWL_V1_SUNSET_EPOCH_SEC, 1_796_914_800)

        post_v1 = classify_and_route_post410_endpoint(
            "/v1/scrape", FIRECRAWL_V1_SUNSET_EPOCH_SEC + 11_000, observed_http_status=410
        )
        self.assertFalse(post_v1.allow_direct_call)
        self.assertFalse(post_v1.retry_allowed)
        self.assertEqual(post_v1.target_path, "/v2/scrape")
        self.assertFalse(post_v1.requires_json_schema_format)

        post_v1_extract = classify_and_route_post410_endpoint(
            "/v1/extract?url=https://example.org", FIRECRAWL_V1_SUNSET_EPOCH_SEC
        )
        self.assertFalse(post_v1_extract.allow_direct_call)
        self.assertFalse(post_v1_extract.retry_allowed)
        self.assertEqual(post_v1_extract.target_path, "/v2/scrape")
        self.assertTrue(post_v1_extract.requires_json_schema_format)

        v2_extract = classify_and_route_post410_endpoint(
            "/v2/extract", FIRECRAWL_V1_SUNSET_EPOCH_SEC + 100
        )
        self.assertFalse(v2_extract.allow_direct_call)
        self.assertFalse(v2_extract.retry_allowed)
        self.assertEqual(v2_extract.target_path, "/v2/agent")
        self.assertTrue(v2_extract.requires_json_schema_format)

        v2_scrape_ok = classify_and_route_post410_endpoint(
            "/v2/scrape", FIRECRAWL_V1_SUNSET_EPOCH_SEC + 100, observed_http_status=429
        )
        self.assertTrue(v2_scrape_ok.allow_direct_call)
        self.assertTrue(v2_scrape_ok.retry_allowed)
        self.assertEqual(v2_scrape_ok.target_path, "/v2/scrape")

    def test_post410_router_hardened_url_transport_v2_extract_410_and_402_block(self) -> None:
        self.assertEqual(
            normalize_firecrawl_endpoint_path("https://api.firecrawl.dev:443/V1//deep-research/?q=1#top"),
            "/v1/deep-research",
        )
        full_url_route = classify_and_route_post410_endpoint(
            "https://api.firecrawl.dev/v1//deep-research", FIRECRAWL_V1_SUNSET_EPOCH_SEC + 10
        )
        self.assertFalse(full_url_route.allow_direct_call)
        self.assertEqual(full_url_route.target_path, "/v2/agent")

        # /v2/extract must map to /v2/agent both pre-check and on HTTP 410
        v2_ext_410 = classify_and_route_post410_endpoint(
            "/v2/extract", FIRECRAWL_V1_SUNSET_EPOCH_SEC + 10, observed_http_status=410
        )
        self.assertFalse(v2_ext_410.allow_direct_call)
        self.assertFalse(v2_ext_410.retry_allowed)
        self.assertEqual(v2_ext_410.target_path, "/v2/agent")
        self.assertTrue(v2_ext_410.requires_json_schema_format)

        # HTTP 402 credit exhaustion and 400/404/422 client errors must block direct calls
        for status in (400, 401, 402, 403, 404, 422):
            blocked_v2 = classify_and_route_post410_endpoint(
                "/v2/scrape", FIRECRAWL_V1_SUNSET_EPOCH_SEC + 10, observed_http_status=status
            )
            self.assertFalse(blocked_v2.allow_direct_call)
            self.assertFalse(blocked_v2.retry_allowed)
        v2_402 = classify_and_route_post410_endpoint(
            "/v2/scrape", FIRECRAWL_V1_SUNSET_EPOCH_SEC + 10, observed_http_status=402
        )
        self.assertEqual(v2_402.reason_code, "HTTP_402_QUOTA_CREDIT_EXHAUSTED")

        # CE-5A: plaintext HTTP, userinfo credentials, non-443 ports, encoded traversal, CRLF, backslash
        for bad_path in (
            "/v9/unknown",
            "/v1/nonexistent_endpoint",
            "http://api.firecrawl.dev/v1/scrape",
            "https://user:pass@api.firecrawl.dev/v1/scrape",
            "https://api.firecrawl.dev:8443/v1/scrape",
            "https://evil.example.org/v1/scrape",
            "/v1/../v2/scrape",
            "/v1/%2e%2e/v2/scrape",
            "https://api.firecrawl.dev/v1/scrape\r\nX-Inject: 1",
            "https://api.firecrawl.dev/v1\\..\\v2/scrape",
            "/",
        ):
            with self.assertRaises(ValueError):
                classify_and_route_post410_endpoint(
                    bad_path, FIRECRAWL_V1_SUNSET_EPOCH_SEC, observed_http_status=410
                )
        for bad_status in (0, 99, 600):
            with self.assertRaises(ValueError):
                classify_and_route_post410_endpoint(
                    "/v2/scrape", FIRECRAWL_V1_SUNSET_EPOCH_SEC, observed_http_status=bad_status
                )

    def test_top_level_exports_zero_assert_and_zero_dollar_hygiene(self) -> None:
        self.assertTrue(hasattr(dw, "evaluate_oci_always_free_topology"))
        self.assertTrue(hasattr(dw, "evaluate_gpu_cloud_dispatch"))
        self.assertTrue(hasattr(dw, "evaluate_aws_free_plan_bridge"))
        self.assertTrue(hasattr(dw, "classify_and_route_post410_endpoint"))

        repo_root = Path(__file__).resolve().parent.parent
        mod_path = repo_root / "src" / "drift_watch" / "multicloud_vm_and_post410_cliff_guard.py"
        lean_path = repo_root / "formal" / "DriftWatchMulticloudVmAndPost410CliffSoundness.lean"
        mod_src = mod_path.read_text(encoding="utf-8")
        lean_src = lean_path.read_text(encoding="utf-8")

        tree = ast.parse(mod_src)
        assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(len(assert_nodes), 0)
        self.assertNotIn(chr(36), mod_src)
        self.assertNotIn(chr(36), lean_src)
        self.assertNotIn(chr(36), Path(__file__).read_text(encoding="utf-8"))

    def test_input_validation_raises_under_python_optimize_flag(self) -> None:
        with self.assertRaises(ValueError):
            compute_oci_a1_monthly_overage_micro_usd(-1, 12, 744)
        with self.assertRaises(ValueError):
            compute_oci_a1_monthly_overage_micro_usd(2, 12, 0)
        with self.assertRaises(ValueError):
            compute_oci_a1_monthly_overage_micro_usd(2, 12, 745)
        with self.assertRaises(TypeError):
            compute_gpu_credit_burn_micro_usd(True, 0)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            classify_and_route_post410_endpoint("/v9/unknown", FIRECRAWL_V1_SUNSET_EPOCH_SEC)


if __name__ == "__main__":
    unittest.main()
