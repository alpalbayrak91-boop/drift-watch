# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for drift_watch.joint_zdr_pool_polymatroid_guard."""

from __future__ import annotations

import ast
from pathlib import Path
import unittest

from drift_watch.joint_zdr_pool_polymatroid_guard import (
    CgroupSliceSpec,
    JointPoolSpec,
    JointWorkloadDemand,
    allocate_joint_polymatroid_waterfall,
    allocate_joint_two_phase_maxflow,
    compute_pool_single_workload_cap,
    evaluate_cgroup_v2_slice_budget,
    joint_zdr_polymatroid_gate6_bps,
    validate_openrouter_zdr_request,
    verify_joint_zdr_guard_hygiene,
)


class JointZdrPoolPolymatroidGuardTests(unittest.TestCase):
    def _sample_pools(self) -> tuple[JointPoolSpec, ...]:
        return (
            JointPoolSpec("groq_120b", 10, 100, 8_000, 200_000, None, 0, 0, False, True, True),
            JointPoolSpec("groq_20b", 10, 100, 8_000, 200_000, None, 0, 0, False, True, True),
            JointPoolSpec("groq_qwen27b", 10, 100, 8_000, 200_000, None, 0, 0, False, True, True),
            JointPoolSpec("cf_gpt_oss_20b", 300, None, None, None, 10_000, 18_182, 27_273, False, True, True),
            JointPoolSpec("openrouter_default", 20, 50, None, None, None, 0, 0, False, False, True),
            JointPoolSpec("aistudio_flash", 10, 250, 250_000, None, None, 0, 0, False, False, True),
            JointPoolSpec("aistudio_lite", 15, 1_000, 250_000, None, None, 0, 0, False, False, True),
            JointPoolSpec("aistudio_decision1", 200, 10_000, 50_000, None, None, 0, 0, False, False, True, False),
            JointPoolSpec("nim_eval", 40, None, None, None, None, 0, 0, False, False, False),
            JointPoolSpec("cerebras_card", 5, None, 30_000, 1_000_000, None, 0, 0, True, False, True),
        )

    def _sample_workloads(self) -> tuple[JointWorkloadDemand, ...]:
        return (
            JointWorkloadDemand("Muhur", 120, 2_500, 500, requires_zdr=True, is_production=True),
            JointWorkloadDemand("Altech", 400, 700, 300, requires_zdr=False, is_production=True),
            JointWorkloadDemand("TahtaLab", 250, 2_500, 500, requires_zdr=False, is_production=True),
            JointWorkloadDemand("TasteTwin", 500, 700, 300, requires_zdr=False, is_production=True),
            JointWorkloadDemand("Kiosk", 100, 8_500, 500, requires_zdr=False, is_production=False),
        )

    def test_01_compliance_gates_and_openrouter_zdr_pinning(self) -> None:
        pools = {p.pool_id: p for p in self._sample_pools()}
        w_map = {w.workload_id: w for w in self._sample_workloads()}
        self.assertEqual(compute_pool_single_workload_cap(pools["openrouter_default"], w_map["Muhur"]), (0, "PRIVACY_NON_ZDR"))
        self.assertEqual(compute_pool_single_workload_cap(pools["aistudio_decision1"], w_map["Altech"]), (0, "NOT_GENERAL_CHAT"))
        self.assertEqual(compute_pool_single_workload_cap(pools["nim_eval"], w_map["Muhur"]), (0, "NON_PRODUCTION_LICENSE"))
        self.assertEqual(compute_pool_single_workload_cap(pools["groq_120b"], w_map["Kiosk"]), (0, "SINGLE_REQ_EXCEEDS_TPM"))
        # Exact CF Neurons for (2500 in * 18182 + 500 out * 27273)/1e6 = 59.0915 -> floor(10000 / 59.0915) = 169 RPD
        self.assertEqual(compute_pool_single_workload_cap(pools["cf_gpt_oss_20b"], w_map["Muhur"]), (169, "NEURON_POOL"))

        self.assertEqual(validate_openrouter_zdr_request("z-ai/glm-5.3:free", None, True), (False, "BLOCKED_MISSING_PROVIDER_ZDR_PREFS"))
        self.assertEqual(
            validate_openrouter_zdr_request("z-ai/glm-5.3:free", {"zdr": True, "data_collection": "allow"}, True),
            (False, "BLOCKED_DEFAULT_DATA_COLLECTION_ALLOW"),
        )
        self.assertEqual(
            validate_openrouter_zdr_request("openrouter/free", {"zdr": True, "data_collection": "deny"}, True),
            (False, "BLOCKED_MODEL_NOT_IN_FREE_ZDR_SET"),
        )
        self.assertEqual(
            validate_openrouter_zdr_request("z-ai/glm-5.3:free", {"zdr": True, "data_collection": "deny"}, True),
            (True, "OK_OPENROUTER_ZDR_PINNED"),
        )

    def test_02_maxflow_vs_polymatroid_joint_1370_rpd_parity(self) -> None:
        pools = self._sample_pools()
        workloads = self._sample_workloads()
        res_poly = allocate_joint_polymatroid_waterfall(pools, workloads)
        res_flow = allocate_joint_two_phase_maxflow(pools, workloads)
        self.assertTrue(res_poly["all_fulfilled"])
        self.assertTrue(res_flow["all_fulfilled"])
        self.assertEqual(res_poly["total_fulfilled_rpd"], 1370)
        self.assertEqual(res_flow["total_fulfilled_rpd"], 1370)
        self.assertEqual(res_poly["fulfilled_by_workload"], res_flow["fulfilled_by_workload"])

    def test_03_cgroup_v2_five_slice_zero_oom_admission(self) -> None:
        slices = (
            CgroupSliceSpec("pg17.slice", 1678, 1792),
            CgroupSliceSpec("pgdump.slice", 112, 192),
            CgroupSliceSpec("mcp-v14.slice", 544, 672),
            CgroupSliceSpec("agent-hub.slice", 336, 448),
            CgroupSliceSpec("system-daemons.slice", 384, 480),
        )
        ok = evaluate_cgroup_v2_slice_budget(slices, total_ram_mib=4096, min_kernel_margin_mib=410)
        self.assertTrue(ok["admitted"])
        self.assertEqual(ok["peak_sum_mib"], 3054)
        self.assertEqual(ok["memory_max_sum_mib"], 3584)
        self.assertEqual(ok["free_margin_mib"], 512)

        bad = evaluate_cgroup_v2_slice_budget(slices, total_ram_mib=3800, min_kernel_margin_mib=410)
        self.assertFalse(bad["admitted"])

    def test_04_pure_ast_gate6_and_kural3_zero_assert_zero_ascii36(self) -> None:
        self.assertEqual(joint_zdr_polymatroid_gate6_bps.__code__.co_names, ())
        self.assertEqual(joint_zdr_polymatroid_gate6_bps(True, True, True, True, True, True), 10_000)
        self.assertEqual(joint_zdr_polymatroid_gate6_bps(1, True, True, True, True, True), -35_000)

        hyg = verify_joint_zdr_guard_hygiene()
        self.assertEqual(hyg["ascii36_count"], 0)
        self.assertEqual(hyg["assert_count"], 0)
        self.assertTrue(hyg["gate6_co_names_empty"])

        repo_root = Path(__file__).resolve().parents[1]
        lean_sub = repo_root / "formal" / "zdr_polymatroid" / "DriftWatchJointZdrPoolPolymatroidSoundness.lean"
        lean_wired = repo_root / "formal" / "DriftWatchCardlessSearchParetoRouterSoundness.lean"
        for p in (Path(__file__).resolve(), lean_sub, lean_wired):
            raw = p.read_bytes()
            self.assertEqual(raw.count(bytes([36])), 0, f"ASCII-36 found in {p.name}")
            if p.suffix == ".py":
                tree = ast.parse(raw.decode("utf-8"))
                self.assertEqual([n for n in ast.walk(tree) if isinstance(n, ast.Assert)], [])


if __name__ == "__main__":
    unittest.main()
