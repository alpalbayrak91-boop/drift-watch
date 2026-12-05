# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit, differential boundary, and AST-hygiene tests for soroban_v30_wasmi_v29_metering_xdr_guard."""

from __future__ import annotations

import ast
from fractions import Fraction
import pathlib
import shutil
import subprocess
import unittest

from drift_watch.soroban_v30_wasmi_v29_metering_xdr_guard import (
    CONTRACT_COST_SPECS_V30_0_1,
    COST_SPEC_BY_NAME,
    DECLARED_SIZE_LAYOUT_AUDIT,
    DEFAULT_CPU_INSN_LIMIT,
    DEFAULT_HOST_DEPTH_LIMIT,
    DEFAULT_MEM_BYTES_LIMIT,
    U64_MAX,
    U64_PRE_UNSCALE_CEILING,
    BudgetDimensionMirror,
    audit_all_95_cost_models,
    audit_wasmi_v29_fuel_and_determinism,
    audit_xdr_v30_bounds_and_vecm_reserve,
    detect_undercharge_ratio,
    evaluate_exact_rational_cost,
    evaluate_rust_metered_cost_component,
    simulate_poseidon_round_metering,
    validate_contract_cost_param_entry,
    validate_mldsa_cap0087_invocation,
)


class TestSorobanV30WasmiV29MeteringXdrGuard(unittest.TestCase):
    def test_01_all_95_cost_models_contiguous_and_no_50x_undercharge(self) -> None:
        self.assertEqual(len(CONTRACT_COST_SPECS_V30_0_1), 95)
        report = audit_all_95_cost_models()
        self.assertEqual(report["variant_count"], 95)
        self.assertEqual(report["isolated_50x_alerts"], [])
        self.assertEqual(report["compound_50x_alerts"], [])
        self.assertTrue(report["max_declared_size_below_50x"])
        self.assertAlmostEqual(float(report["max_declared_size_ratio"]), 1.625, places=6)

        sub128 = report["sub128_zero_const_components"]
        assert isinstance(sub128, list)
        names_dims = {(d["name"], d["dimension"]): d["max_zero_charge_input"] for d in sub128}
        self.assertEqual(
            names_dims,
            {
                ("ParseWasmDataSegmentBytes", "cpu"): 4,
                ("InstantiateWasmDataSegmentBytes", "cpu"): 9,
                ("InstantiateWasmDataSegmentBytes", "mem"): 1,
            },
        )

    def test_02_pre_unscale_u64_saturation_ceiling_and_negative_guard(self) -> None:
        with self.assertRaises(ValueError):
            validate_contract_cost_param_entry(-1, 0)
        with self.assertRaises(ValueError):
            validate_contract_cost_param_entry(0, -5)
        with self.assertRaises(TypeError):
            evaluate_rust_metered_cost_component(True, 16, 1, 10)

        sat = evaluate_rust_metered_cost_component(0, 128, 1, U64_MAX)
        self.assertEqual(sat, U64_PRE_UNSCALE_CEILING)
        self.assertEqual(sat, 144_115_188_075_855_871)
        self.assertGreater(sat, DEFAULT_CPU_INSN_LIMIT * 1_000_000_000)
        self.assertGreater(sat, DEFAULT_MEM_BYTES_LIMIT * 3_000_000_000)

        exact = evaluate_exact_rational_cost(42, 16, 1, 63)
        charged = evaluate_rust_metered_cost_component(42, 16, 1, 63)
        self.assertEqual(charged, 49)
        self.assertEqual(exact, Fraction(42) + Fraction(16 * 63, 128))

    def test_03_synthetic_50x_undercharge_detector_fires_accurately(self) -> None:
        flagged_hi, ratio_hi = detect_undercharge_ratio(
            const_term=10,
            lin_term_scaled128=2,
            actual_unit_cost_insns=Fraction(1, 1),
            input_val=10_000,
        )
        self.assertTrue(flagged_hi)
        self.assertGreaterEqual(ratio_hi, Fraction(50, 1))

        memcpy = COST_SPEC_BY_NAME["MemCpy"]
        flagged_ok, ratio_ok = detect_undercharge_ratio(
            const_term=memcpy.cpu_const,
            lin_term_scaled128=memcpy.cpu_lin_scaled128,
            actual_unit_cost_insns=Fraction(16, 128),
            input_val=10_000,
        )
        self.assertFalse(flagged_ok)
        self.assertLess(ratio_ok, Fraction(1, 1))

    def test_04_budget_peak_memory_immune_to_frame_refund(self) -> None:
        dim = BudgetDimensionMirror(limit=1024)
        self.assertTrue(dim.charge(600))
        dim.refund(500)
        self.assertEqual(dim.net_count, 100)
        self.assertEqual(dim.peak_count, 600)
        self.assertTrue(dim.charge(700))
        self.assertEqual(dim.net_count, 800)
        self.assertEqual(dim.peak_count, 800)
        self.assertFalse(dim.charge(300))

    def test_05_declared_size_contract_code_entry_drift_exact_1_625x(self) -> None:
        cce = DECLARED_SIZE_LAYOUT_AUDIT[0]
        self.assertEqual(cce.rust_type, "ContractCodeEntry")
        self.assertEqual(cce.size_ratio, Fraction(104, 64))
        self.assertEqual(cce.size_ratio, Fraction(13, 8))
        self.assertLess(cce.size_ratio, Fraction(50, 1))

    def test_06_wasmi_v29_eager_fuel_and_stack_bounds(self) -> None:
        res = audit_wasmi_v29_fuel_and_determinism()
        self.assertFalse(res["floats_enabled"])
        self.assertTrue(res["eager_fuel_mode"])
        self.assertEqual(res["bulk_copy_63b_cpu_insns"], 16)
        self.assertTrue(res["below_50x_threshold"])
        self.assertLessEqual(float(res["max_host_slope_to_wasmi_bulk_ratio"]), 2.0)
        self.assertEqual(res["value_stack_max_bytes"], 1_048_576)
        self.assertEqual(res["max_recursion_depth"], 1024)

    def test_07_poseidon_and_cap0087_mldsa_metering_guards(self) -> None:
        with self.assertRaises(ValueError):
            simulate_poseidon_round_metering(0, 8, 56)
        pos = simulate_poseidon_round_metering(3, 8, 56, curve="BLS12_381")
        self.assertEqual(pos["total_rounds"], 64)
        self.assertEqual(pos["sbox_count"], 8 * 3 + 56)
        self.assertGreater(pos["cpu_insns_charged"], 300_000)
        self.assertGreater(pos["mem_bytes_charged_unrefunded"], 6_000)

        with self.assertRaises(ValueError):
            validate_mldsa_cap0087_invocation(44, 1312, 2420, 64, 256)
        with self.assertRaises(ValueError):
            validate_mldsa_cap0087_invocation(65, 1951, 3309, 64, 0)
        m87 = validate_mldsa_cap0087_invocation(87, 2592, 4627, 128, 32)
        self.assertGreater(m87["cpu_insns_charged"], 4_100_000)
        self.assertEqual(m87["mem_bytes_charged"], 73808 + 7176)

    def test_08_xdr_v30_depth_cap_and_lying_vecm_header_zero_alloc(self) -> None:
        eof_case = audit_xdr_v30_bounds_and_vecm_reserve(
            claimed_vecm_len=(1 << 32) - 1,
            actual_payload_elements_bytes=0,
        )
        self.assertEqual(eof_case["max_nested_scvec_xdr_depth"], 124)
        self.assertEqual(eof_case["effective_nested_scvec_host_depth"], DEFAULT_HOST_DEPTH_LIMIT)
        self.assertEqual(eof_case["heap_capacity_allocated"], 0)
        self.assertTrue(eof_case["lying_header_zero_alloc_on_eof"])
        self.assertTrue(eof_case["depth_restored_after_err"])

        five_elems = audit_xdr_v30_bounds_and_vecm_reserve(
            claimed_vecm_len=(1 << 32) - 1,
            actual_payload_elements_bytes=20,
        )
        self.assertEqual(five_elems["heap_capacity_allocated"], 8)

    def test_09_ast_hygiene_lean_trust0_and_zero_currency_symbol(self) -> None:
        root = pathlib.Path(__file__).resolve().parent.parent
        lean_file = root / "formal" / "soroban" / "DriftWatchSorobanMeteringXdrSoundness.lean"
        paths = [
            root / "src" / "drift_watch" / "soroban_v30_wasmi_v29_metering_xdr_guard.py",
            pathlib.Path(__file__).resolve(),
            lean_file,
        ]
        for p in paths:
            text = p.read_text(encoding="utf-8")
            self.assertNotIn(chr(36), text, f"Unexpected currency char in {p.name}")
            if p.suffix == ".py":
                ast.parse(text)

        lean_bin = shutil.which("lean") or str(pathlib.Path.home() / ".elan" / "bin" / "lean")
        if pathlib.Path(lean_bin).is_file():
            proc = subprocess.run(
                [lean_bin, "--trust=0", "-DwarningAsError=true", str(lean_file)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, msg=proc.stderr or proc.stdout)
            self.assertNotIn("sorryAx", proc.stdout)


if __name__ == "__main__":
    unittest.main()
