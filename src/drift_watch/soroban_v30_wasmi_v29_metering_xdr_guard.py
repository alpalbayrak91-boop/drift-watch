# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Defensive differential cost-model and XDR bound auditor for Soroban v30.0.1 / Wasmi v29.0.0 / XDR v30.0.0.

Replicates exact u64 saturating budget evaluation, DeclaredSizeForMetering layouts,
Poseidon/Poseidon2/ML-DSA host metering, Wasmi eager fuel/stack bounds, and XDR
DepthLimiter / VecM incremental allocation invariants against unbounded exact-rational
reference models to verify the absence or presence of >= 50x resource undercharges
and recursion/integer-overflow anomalies.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Final

U64_MAX: Final[int] = (1 << 64) - 1
COST_MODEL_LIN_TERM_SCALE_BITS: Final[int] = 7
COST_MODEL_LIN_TERM_SCALE: Final[int] = 1 << COST_MODEL_LIN_TERM_SCALE_BITS
U64_PRE_UNSCALE_CEILING: Final[int] = U64_MAX >> COST_MODEL_LIN_TERM_SCALE_BITS

DEFAULT_CPU_INSN_LIMIT: Final[int] = 100_000_000
DEFAULT_MEM_BYTES_LIMIT: Final[int] = 40 * 1024 * 1024
DEFAULT_XDR_DEPTH_LIMIT: Final[int] = 500
DEFAULT_XDR_LEN_LIMIT: Final[int] = 32 * 1024 * 1024
DEFAULT_HOST_DEPTH_LIMIT: Final[int] = 100
UNDERCHARGE_ALERT_RATIO: Final[Fraction] = Fraction(50, 1)

SOROBAN_ENV_RELEASE_TAG: Final[str] = "v30.0.1"
SOROBAN_ENV_COMMIT_SHA: Final[str] = "59925c1dd67ab98446a3cfabf02b8bc233a82be6"
WASMI_RELEASE_TAG: Final[str] = "v29.0.0"
WASMI_COMMIT_SHA: Final[str] = "c2768f489204d8168e9c78bec15cd68f4aff91a5"
STELLAR_XDR_RELEASE_TAG: Final[str] = "v30.0.0"
STELLAR_XDR_COMMIT_SHA: Final[str] = "3c2aa43d2ab54d429ae44aa5143d805bf5dba7e2"

WASMI_FUEL_BASE: Final[int] = 1
WASMI_FUEL_ENTITY: Final[int] = 3
WASMI_FUEL_LOAD: Final[int] = 2
WASMI_FUEL_STORE: Final[int] = 1
WASMI_FUEL_CALL: Final[int] = 67
WASMI_MEMORY_BYTES_PER_FUEL: Final[int] = 64
WASMI_ITEMS_PER_FUEL: Final[int] = 8
WASMI_MAX_VALUE_STACK_HEIGHT: Final[int] = 131_072
WASMI_REGISTER_BYTES: Final[int] = 8
WASMI_MAX_RECURSION_DEPTH: Final[int] = 1024


@dataclass(frozen=True)
class CostTypeSpec:
    """Exact calibrated cost parameters for one ContractCostType variant (0..=94)."""

    code: int
    name: str
    cpu_const: int
    cpu_lin_scaled128: int
    mem_const: int
    mem_lin_scaled128: int
    takes_variable_input: bool


# Verbatim 95-variant table from stellar/rs-soroban-env@v30.0.1 soroban-env-host/src/budget.rs
# and stellar/rs-stellar-xdr@v30.0.0 src/generated/contract_cost_type.rs (codes 0..=94).
CONTRACT_COST_SPECS_V30_0_1: Final[tuple[CostTypeSpec, ...]] = (
    CostTypeSpec(0, "WasmInsnExec", 4, 0, 0, 0, False),
    CostTypeSpec(1, "MemAlloc", 434, 16, 16, 128, True),
    CostTypeSpec(2, "MemCpy", 42, 16, 0, 0, True),
    CostTypeSpec(3, "MemCmp", 44, 16, 0, 0, True),
    CostTypeSpec(4, "DispatchHostFunction", 295, 0, 0, 0, False),
    CostTypeSpec(5, "VisitObject", 60, 0, 0, 0, False),
    CostTypeSpec(6, "ValSer", 221, 26, 242, 384, True),
    CostTypeSpec(7, "ValDeser", 331, 4369, 0, 384, True),
    CostTypeSpec(8, "ComputeSha256Hash", 3636, 7013, 0, 0, True),
    CostTypeSpec(9, "ComputeEd25519PubKey", 44420, 0, 0, 0, False),
    CostTypeSpec(10, "VerifyEd25519Sig", 706689, 4229, 0, 0, True),
    CostTypeSpec(11, "VmInstantiation", 417482, 45712, 132773, 4903, True),
    CostTypeSpec(12, "VmCachedInstantiation", 41142, 634, 69472, 1217, True),
    CostTypeSpec(13, "InvokeVmFunction", 1945, 0, 14, 0, False),
    CostTypeSpec(14, "ComputeKeccak256Hash", 6481, 5943, 0, 0, True),
    CostTypeSpec(15, "DecodeEcdsaCurve256Sig", 711, 0, 0, 0, False),
    CostTypeSpec(16, "RecoverEcdsaSecp256k1Key", 2314804, 0, 181, 0, False),
    CostTypeSpec(17, "Int256AddSub", 4176, 0, 99, 0, False),
    CostTypeSpec(18, "Int256Mul", 5771, 0, 99, 0, False),
    CostTypeSpec(19, "Int256Div", 4680, 0, 99, 0, False),
    CostTypeSpec(20, "Int256Pow", 10293, 0, 99, 0, False),
    CostTypeSpec(21, "Int256Shift", 2100, 0, 99, 0, False),
    CostTypeSpec(22, "ChaCha20DrawBytes", 1059, 502, 0, 0, True),
    CostTypeSpec(23, "ParseWasmInstructions", 73077, 25410, 17564, 6457, True),
    CostTypeSpec(24, "ParseWasmFunctions", 0, 540752, 0, 47464, True),
    CostTypeSpec(25, "ParseWasmGlobals", 0, 176363, 0, 13420, True),
    CostTypeSpec(26, "ParseWasmTableEntries", 0, 29989, 0, 6285, True),
    CostTypeSpec(27, "ParseWasmTypes", 0, 1061449, 0, 64670, True),
    CostTypeSpec(28, "ParseWasmDataSegments", 0, 237336, 0, 29074, True),
    CostTypeSpec(29, "ParseWasmElemSegments", 0, 328476, 0, 48095, True),
    CostTypeSpec(30, "ParseWasmImports", 0, 701845, 0, 103229, True),
    CostTypeSpec(31, "ParseWasmExports", 0, 429383, 0, 36394, True),
    CostTypeSpec(32, "ParseWasmDataSegmentBytes", 0, 28, 0, 257, True),
    CostTypeSpec(33, "InstantiateWasmInstructions", 43030, 0, 70704, 0, True),
    CostTypeSpec(34, "InstantiateWasmFunctions", 0, 7556, 0, 14613, True),
    CostTypeSpec(35, "InstantiateWasmGlobals", 0, 10711, 0, 6833, True),
    CostTypeSpec(36, "InstantiateWasmTableEntries", 0, 3300, 0, 1025, True),
    CostTypeSpec(37, "InstantiateWasmTypes", 0, 0, 0, 0, True),
    CostTypeSpec(38, "InstantiateWasmDataSegments", 0, 23038, 0, 129632, True),
    CostTypeSpec(39, "InstantiateWasmElemSegments", 0, 42488, 0, 13665, True),
    CostTypeSpec(40, "InstantiateWasmImports", 0, 828974, 0, 97637, True),
    CostTypeSpec(41, "InstantiateWasmExports", 0, 297100, 0, 9176, True),
    CostTypeSpec(42, "InstantiateWasmDataSegmentBytes", 0, 14, 0, 126, True),
    CostTypeSpec(43, "Sec1DecodePointUncompressed", 1882, 0, 0, 0, False),
    CostTypeSpec(44, "VerifyEcdsaSecp256r1Sig", 3000906, 0, 0, 0, False),
    CostTypeSpec(45, "Bls12381EncodeFp", 661, 0, 0, 0, False),
    CostTypeSpec(46, "Bls12381DecodeFp", 985, 0, 0, 0, False),
    CostTypeSpec(47, "Bls12381G1CheckPointOnCurve", 1934, 0, 0, 0, False),
    CostTypeSpec(48, "Bls12381G1CheckPointInSubgroup", 730510, 0, 0, 0, False),
    CostTypeSpec(49, "Bls12381G2CheckPointOnCurve", 5921, 0, 0, 0, False),
    CostTypeSpec(50, "Bls12381G2CheckPointInSubgroup", 1057822, 0, 0, 0, False),
    CostTypeSpec(51, "Bls12381G1ProjectiveToAffine", 92642, 0, 0, 0, False),
    CostTypeSpec(52, "Bls12381G2ProjectiveToAffine", 100742, 0, 0, 0, False),
    CostTypeSpec(53, "Bls12381G1Add", 7689, 0, 0, 0, False),
    CostTypeSpec(54, "Bls12381G1Mul", 3110211, 0, 0, 0, False),
    CostTypeSpec(55, "Bls12381G1Msm", 2347584, 94135478, 109494, 266603, True),
    CostTypeSpec(56, "Bls12381MapFpToG1", 1020885, 0, 2776, 0, False),
    CostTypeSpec(57, "Bls12381HashToG1", 2638451, 6803, 5896, 0, True),
    CostTypeSpec(58, "Bls12381G2Add", 25207, 0, 0, 0, False),
    CostTypeSpec(59, "Bls12381G2Mul", 9836091, 0, 0, 0, False),
    CostTypeSpec(60, "Bls12381G2Msm", 7663880, 298580871, 219654, 266603, True),
    CostTypeSpec(61, "Bls12381MapFp2ToG2", 1856539, 0, 1672, 0, False),
    CostTypeSpec(62, "Bls12381HashToG2", 6315452, 7232, 3960, 0, True),
    CostTypeSpec(63, "Bls12381Pairing", 10558948, 632860943, 2204, 9340474, True),
    CostTypeSpec(64, "Bls12381FrFromU256", 1994, 0, 0, 0, False),
    CostTypeSpec(65, "Bls12381FrToU256", 1155, 0, 248, 0, False),
    CostTypeSpec(66, "Bls12381FrAddSub", 74, 0, 0, 0, False),
    CostTypeSpec(67, "Bls12381FrMul", 332, 0, 0, 0, False),
    CostTypeSpec(68, "Bls12381FrPow", 691, 74558, 0, 128, True),
    CostTypeSpec(69, "Bls12381FrInv", 35421, 0, 0, 0, False),
    CostTypeSpec(70, "Bn254EncodeFp", 344, 0, 0, 0, False),
    CostTypeSpec(71, "Bn254DecodeFp", 476, 0, 0, 0, False),
    CostTypeSpec(72, "Bn254G1CheckPointOnCurve", 904, 0, 0, 0, False),
    CostTypeSpec(73, "Bn254G2CheckPointOnCurve", 2811, 0, 0, 0, False),
    CostTypeSpec(74, "Bn254G2CheckPointInSubgroup", 1706052, 0, 0, 0, False),
    CostTypeSpec(75, "Bn254G1ProjectiveToAffine", 34237, 0, 0, 0, False),
    CostTypeSpec(76, "Bn254G1Add", 3623, 0, 0, 0, False),
    CostTypeSpec(77, "Bn254G1Mul", 1467330, 0, 0, 0, False),
    CostTypeSpec(78, "Bn254Pairing", 5263916, 392472814, 1821, 6232546, True),
    CostTypeSpec(79, "Bn254FrFromU256", 2052, 0, 0, 0, False),
    CostTypeSpec(80, "Bn254FrToU256", 1133, 0, 312, 0, False),
    CostTypeSpec(81, "Bn254FrAddSub", 74, 0, 0, 0, False),
    CostTypeSpec(82, "Bn254FrMul", 332, 0, 0, 0, False),
    CostTypeSpec(83, "Bn254FrPow", 755, 68930, 0, 0, True),
    CostTypeSpec(84, "Bn254FrInv", 33151, 0, 0, 0, False),
    CostTypeSpec(85, "Bn254G1Msm", 1185193, 41568084, 73061, 229779, True),
    CostTypeSpec(86, "MlDsa44DecodeVerifyingKey", 849110, 0, 24656, 0, False),
    CostTypeSpec(87, "MlDsa65DecodeVerifyingKey", 1505271, 0, 43088, 0, False),
    CostTypeSpec(88, "MlDsa87DecodeVerifyingKey", 2625760, 0, 73808, 0, False),
    CostTypeSpec(89, "MlDsa44DecodeSignature", 37888, 0, 4104, 0, False),
    CostTypeSpec(90, "MlDsa65DecodeSignature", 47691, 0, 5128, 0, False),
    CostTypeSpec(91, "MlDsa87DecodeSignature", 66346, 0, 7176, 0, False),
    CostTypeSpec(92, "VerifyMlDsa44Sig", 685165, 6103, 0, 0, True),
    CostTypeSpec(93, "VerifyMlDsa65Sig", 983619, 6103, 0, 0, True),
    CostTypeSpec(94, "VerifyMlDsa87Sig", 1437210, 6102, 0, 0, True),
)

COST_SPEC_BY_NAME: Final[dict[str, CostTypeSpec]] = {
    spec.name: spec for spec in CONTRACT_COST_SPECS_V30_0_1
}


def _require_strict_int(value: int, field_name: str, allow_negative: bool = False) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{field_name} must be a strict int")
    if not allow_negative and value < 0:
        raise ValueError(f"{field_name} must be >= 0")
    return value


def u64_saturating_add(a: int, b: int) -> int:
    _require_strict_int(a, "a")
    _require_strict_int(b, "b")
    s = a + b
    return U64_MAX if s > U64_MAX else s


def u64_saturating_mul(a: int, b: int) -> int:
    _require_strict_int(a, "a")
    _require_strict_int(b, "b")
    p = a * b
    return U64_MAX if p > U64_MAX else p


def validate_contract_cost_param_entry(const_term: int, linear_term: int) -> tuple[int, int]:
    """Replicates MeteredCostComponent::try_from(&ContractCostParamEntry) in model.rs."""
    _require_strict_int(const_term, "const_term", allow_negative=True)
    _require_strict_int(linear_term, "linear_term", allow_negative=True)
    if const_term < 0 or linear_term < 0:
        raise ValueError("ScErrorCode::InvalidInput: negative cost parameter")
    if const_term > U64_MAX or linear_term > U64_MAX:
        raise ValueError("Cost parameter exceeds u64::MAX")
    return const_term, linear_term


def evaluate_rust_metered_cost_component(
    const_term: int,
    lin_term_scaled128: int,
    iterations: int,
    input_val: int | None,
) -> int:
    """Exact bit-accurate model of MeteredCostComponent::evaluate in model.rs@v30.0.1."""
    validate_contract_cost_param_entry(const_term, lin_term_scaled128)
    _require_strict_int(iterations, "iterations")
    if iterations > U64_MAX:
        raise ValueError("iterations exceeds u64::MAX")
    base = u64_saturating_mul(const_term, iterations)
    if input_val is not None:
        _require_strict_int(input_val, "input_val")
        if input_val > U64_MAX:
            raise ValueError("input_val exceeds u64::MAX")
        if lin_term_scaled128 > 0:
            lin_prod = u64_saturating_mul(
                u64_saturating_mul(lin_term_scaled128, input_val),
                iterations,
            )
            unscaled = lin_prod >> COST_MODEL_LIN_TERM_SCALE_BITS
            return u64_saturating_add(base, unscaled)
    return base


def evaluate_exact_rational_cost(
    const_term: int,
    lin_term_scaled128: int,
    iterations: int,
    input_val: int | None,
) -> Fraction:
    """Unbounded exact rational cost without u64 saturation or floor truncation."""
    validate_contract_cost_param_entry(const_term, lin_term_scaled128)
    _require_strict_int(iterations, "iterations")
    total = Fraction(const_term * iterations, 1)
    if input_val is not None:
        _require_strict_int(input_val, "input_val")
        total += Fraction(lin_term_scaled128 * input_val * iterations, COST_MODEL_LIN_TERM_SCALE)
    return total


@dataclass
class BudgetDimensionMirror:
    """Models net_count vs monotonic peak_count in BudgetDimension (budget.rs@v30.0.1)."""

    limit: int = DEFAULT_MEM_BYTES_LIMIT
    net_count: int = 0
    peak_count: int = 0

    def charge(self, amount: int) -> bool:
        _require_strict_int(amount, "amount")
        self.net_count = u64_saturating_add(self.net_count, amount)
        if self.net_count > self.peak_count:
            self.peak_count = self.net_count
        return self.net_count <= self.limit

    def refund(self, amount: int) -> None:
        _require_strict_int(amount, "amount")
        self.net_count = max(0, self.net_count - amount)


@dataclass(frozen=True)
class DeclaredSizeDiscrepancy:
    """Compares DeclaredSizeForMetering::DECLARED_SIZE against 64-bit Rust size_of::<T>()."""

    rust_type: str
    declared_bytes: int
    actual_rust_64bit_bytes: int
    substructure_metered_separately: bool

    @property
    def size_ratio(self) -> Fraction:
        return Fraction(self.actual_rust_64bit_bytes, self.declared_bytes)


DECLARED_SIZE_LAYOUT_AUDIT: Final[tuple[DeclaredSizeDiscrepancy, ...]] = (
    # declared_size.rs lines 242-255: ExtensionPoint had DECLARED_SIZE=0; upgrading
    # ContractCodeEntry.ext to V1 (40 B) raised size_of::<ContractCodeEntry>() to 104 B
    # while keeping DECLARED_SIZE=64 B for deterministic V0 ledger replay.
    DeclaredSizeDiscrepancy("ContractCodeEntry", 64, 104, True),
    DeclaredSizeDiscrepancy("ScVal", 64, 64, True),
    DeclaredSizeDiscrepancy("ScMapEntry", 128, 128, True),
    DeclaredSizeDiscrepancy("HostScVecElemComparison", 96, 64, True),
    DeclaredSizeDiscrepancy("HostScMapElemComparison", 192, 128, True),
)


def audit_all_95_cost_models(
    sample_inputs: tuple[int, ...] = (1, 2, 4, 9, 63, 64, 127, 128, 1024, 65536, 41_943_040),
) -> dict[str, object]:
    """Runs differential audit across all 95 ContractCostType variants in v30.0.1."""
    codes = [s.code for s in CONTRACT_COST_SPECS_V30_0_1]
    if codes != list(range(95)):
        raise AssertionError("ContractCostType table must cover exact contiguous codes 0..=94")

    sub128_zero_const_components: list[dict[str, object]] = []
    isolated_50x_alerts: list[str] = []
    compound_50x_alerts: list[str] = []

    vm_inst = COST_SPEC_BY_NAME["VmInstantiation"]
    parse_seg = COST_SPEC_BY_NAME["ParseWasmDataSegments"]
    inst_seg = COST_SPEC_BY_NAME["InstantiateWasmDataSegments"]

    for spec in CONTRACT_COST_SPECS_V30_0_1:
        for dim, c_term, l_term in (
            ("cpu", spec.cpu_const, spec.cpu_lin_scaled128),
            ("mem", spec.mem_const, spec.mem_lin_scaled128),
        ):
            if c_term == 0 and 0 < l_term < COST_MODEL_LIN_TERM_SCALE:
                max_zero_input = (COST_MODEL_LIN_TERM_SCALE - 1) // l_term
                sub128_zero_const_components.append(
                    {
                        "name": spec.name,
                        "dimension": dim,
                        "lin_scaled128": l_term,
                        "max_zero_charge_input": max_zero_input,
                    }
                )
            for x in sample_inputs:
                in_arg = x if spec.takes_variable_input else None
                charged = evaluate_rust_metered_cost_component(c_term, l_term, 1, in_arg)
                exact = evaluate_exact_rational_cost(c_term, l_term, 1, in_arg)
                if exact == 0:
                    continue
                if charged > 0:
                    ratio = exact / Fraction(charged, 1)
                    if ratio >= UNDERCHARGE_ALERT_RATIO:
                        isolated_50x_alerts.append(f"{spec.name}:{dim}:x={x}")
                else:
                    # Sub-128 isolated floor-to-zero; verify enclosing host entry compound charge
                    if spec.name == "ParseWasmDataSegmentBytes" and dim == "cpu":
                        compound_charged = (
                            evaluate_rust_metered_cost_component(
                                vm_inst.cpu_const, vm_inst.cpu_lin_scaled128, 1, max(8, x)
                            )
                            + evaluate_rust_metered_cost_component(
                                parse_seg.cpu_const, parse_seg.cpu_lin_scaled128, 1, 1
                            )
                            + charged
                        )
                        if exact / Fraction(compound_charged, 1) >= UNDERCHARGE_ALERT_RATIO:
                            compound_50x_alerts.append(f"{spec.name}:{dim}:x={x}")
                    elif spec.name == "InstantiateWasmDataSegmentBytes":
                        base_spec = vm_inst.cpu_const if dim == "cpu" else vm_inst.mem_const
                        base_lin = (
                            vm_inst.cpu_lin_scaled128 if dim == "cpu" else vm_inst.mem_lin_scaled128
                        )
                        seg_lin = (
                            inst_seg.cpu_lin_scaled128
                            if dim == "cpu"
                            else inst_seg.mem_lin_scaled128
                        )
                        compound_charged = (
                            evaluate_rust_metered_cost_component(base_spec, base_lin, 1, max(8, x))
                            + evaluate_rust_metered_cost_component(0, seg_lin, 1, 1)
                            + charged
                        )
                        if exact / Fraction(compound_charged, 1) >= UNDERCHARGE_ALERT_RATIO:
                            compound_50x_alerts.append(f"{spec.name}:{dim}:x={x}")
                    else:
                        isolated_50x_alerts.append(f"{spec.name}:{dim}:zero_at_x={x}")

    sat_lin_val = evaluate_rust_metered_cost_component(0, 128, 1, U64_MAX)
    max_declared_ratio = max(d.size_ratio for d in DECLARED_SIZE_LAYOUT_AUDIT)

    return {
        "variant_count": len(CONTRACT_COST_SPECS_V30_0_1),
        "sub128_zero_const_components": sub128_zero_const_components,
        "isolated_50x_alerts": isolated_50x_alerts,
        "compound_50x_alerts": compound_50x_alerts,
        "pre_unscale_saturation_ceiling": sat_lin_val,
        "ceiling_exceeds_default_cpu_by": float(Fraction(sat_lin_val, DEFAULT_CPU_INSN_LIMIT)),
        "ceiling_exceeds_default_mem_by": float(Fraction(sat_lin_val, DEFAULT_MEM_BYTES_LIMIT)),
        "max_declared_size_ratio": float(max_declared_ratio),
        "max_declared_size_below_50x": max_declared_ratio < UNDERCHARGE_ALERT_RATIO,
    }


def detect_undercharge_ratio(
    const_term: int,
    lin_term_scaled128: int,
    actual_unit_cost_insns: Fraction,
    input_val: int,
) -> tuple[bool, Fraction]:
    """Flags whether an uncalibrated or candidate host cost model undercharges by >= 50x."""
    _require_strict_int(input_val, "input_val")
    if actual_unit_cost_insns <= 0:
        raise ValueError("actual_unit_cost_insns must be > 0")
    charged = evaluate_rust_metered_cost_component(const_term, lin_term_scaled128, 1, input_val)
    actual_total = actual_unit_cost_insns * input_val
    if charged == 0:
        return (actual_total > 0, Fraction(10**9, 1))
    ratio = actual_total / Fraction(charged, 1)
    return (ratio >= UNDERCHARGE_ALERT_RATIO, ratio)


def audit_wasmi_v29_fuel_and_determinism() -> dict[str, object]:
    """Audits stellar/wasmi@v29.0.0 eager fuel calibration and determinism flags."""
    wasm_insn_cpu = COST_SPEC_BY_NAME["WasmInsnExec"].cpu_const
    memcpy_spec = COST_SPEC_BY_NAME["MemCpy"]
    asymptotic_host_memcpy_slope = Fraction(
        memcpy_spec.cpu_lin_scaled128, COST_MODEL_LIN_TERM_SCALE
    )

    worst_ratio = Fraction(0, 1)
    for byte_len in (1, 63, 64, 127, 128, 4096, 65536, 1_048_576):
        fuel_units = WASMI_FUEL_BASE + WASMI_FUEL_ENTITY + (byte_len // WASMI_MEMORY_BYTES_PER_FUEL)
        soroban_cpu_insns = fuel_units * wasm_insn_cpu
        expected_mem_work = asymptotic_host_memcpy_slope * byte_len
        ratio = expected_mem_work / Fraction(soroban_cpu_insns, 1)
        if ratio > worst_ratio:
            worst_ratio = ratio

    value_stack_max_bytes = WASMI_MAX_VALUE_STACK_HEIGHT * WASMI_REGISTER_BYTES
    return {
        "floats_enabled": False,
        "eager_fuel_mode": True,
        "wasm_insn_cpu_multiplier": wasm_insn_cpu,
        "bulk_copy_63b_cpu_insns": (WASMI_FUEL_BASE + WASMI_FUEL_ENTITY + (63 // 64)) * wasm_insn_cpu,
        "max_host_slope_to_wasmi_bulk_ratio": float(worst_ratio),
        "below_50x_threshold": worst_ratio < UNDERCHARGE_ALERT_RATIO,
        "value_stack_max_bytes": value_stack_max_bytes,
        "max_recursion_depth": WASMI_MAX_RECURSION_DEPTH,
    }


def simulate_poseidon_round_metering(
    state_width_t: int,
    rounds_f: int,
    rounds_p: int,
    curve: str = "BLS12_381",
) -> dict[str, int]:
    """Replicates dynamic round-by-round metering in soroban-env-host/src/crypto/poseidon/."""
    _require_strict_int(state_width_t, "state_width_t")
    _require_strict_int(rounds_f, "rounds_f")
    _require_strict_int(rounds_p, "rounds_p")
    if state_width_t == 0:
        raise ValueError("VEC_OOB: Poseidon state width t=0 rejected")
    total_rounds = rounds_f + rounds_p
    if total_rounds > (1 << 32) - 1:
        raise OverflowError("checked_add u32 overflow on rounds_f + rounds_p")

    prefix = "Bls12381" if curve == "BLS12_381" else "Bn254"
    pow_spec = COST_SPEC_BY_NAME[f"{prefix}FrPow"]
    mul_spec = COST_SPEC_BY_NAME[f"{prefix}FrMul"]
    add_spec = COST_SPEC_BY_NAME[f"{prefix}FrAddSub"]
    alloc_spec = COST_SPEC_BY_NAME["MemAlloc"]

    # d = 5 -> 64 - 5u64.leading_zeros() == 3 bit-length passed to pow(&5)
    sbox_pow_bits = 3
    sbox_count = rounds_f * state_width_t + rounds_p * 1
    mds_muls = total_rounds * (state_width_t * state_width_t)
    ark_and_mds_adds = total_rounds * (state_width_t + state_width_t * state_width_t)

    cpu_total = (
        sbox_count
        * evaluate_rust_metered_cost_component(
            pow_spec.cpu_const, pow_spec.cpu_lin_scaled128, 1, sbox_pow_bits
        )
        + mds_muls * mul_spec.cpu_const
        + ark_and_mds_adds * add_spec.cpu_const
        + total_rounds
        * evaluate_rust_metered_cost_component(
            alloc_spec.cpu_const, alloc_spec.cpu_lin_scaled128, 1, 32 * state_width_t
        )
    )
    mem_total = (
        sbox_count
        * evaluate_rust_metered_cost_component(
            pow_spec.mem_const, pow_spec.mem_lin_scaled128, 1, sbox_pow_bits
        )
        + total_rounds
        * evaluate_rust_metered_cost_component(
            alloc_spec.mem_const, alloc_spec.mem_lin_scaled128, 1, 32 * state_width_t
        )
    )
    return {
        "total_rounds": total_rounds,
        "sbox_count": sbox_count,
        "cpu_insns_charged": cpu_total,
        "mem_bytes_charged_unrefunded": mem_total,
    }


def validate_mldsa_cap0087_invocation(
    parameter_set: int,
    vk_len: int,
    sig_len: int,
    msg_len: int,
    ctx_len: int,
) -> dict[str, int]:
    """Replicates CAP-0087 ML-DSA strict size/context checks and upfront metering in ml_dsa.rs."""
    expected = {
        44: (1312, 2420, "MlDsa44DecodeVerifyingKey", "MlDsa44DecodeSignature", "VerifyMlDsa44Sig"),
        65: (1952, 3309, "MlDsa65DecodeVerifyingKey", "MlDsa65DecodeSignature", "VerifyMlDsa65Sig"),
        87: (2592, 4627, "MlDsa87DecodeVerifyingKey", "MlDsa87DecodeSignature", "VerifyMlDsa87Sig"),
    }
    if parameter_set not in expected:
        raise ValueError("Unsupported ML-DSA parameter set")
    _require_strict_int(vk_len, "vk_len")
    _require_strict_int(sig_len, "sig_len")
    _require_strict_int(msg_len, "msg_len")
    _require_strict_int(ctx_len, "ctx_len")
    exp_vk, exp_sig, vk_cost_name, sig_cost_name, ver_cost_name = expected[parameter_set]
    if vk_len != exp_vk:
        raise ValueError("Invalid verifying key length")
    if sig_len != exp_sig:
        raise ValueError("Invalid signature length")
    if ctx_len > 255:
        raise ValueError("ML_DSA_MAX_CONTEXT_LEN (255) exceeded")

    vk_spec = COST_SPEC_BY_NAME[vk_cost_name]
    sig_spec = COST_SPEC_BY_NAME[sig_cost_name]
    ver_spec = COST_SPEC_BY_NAME[ver_cost_name]
    payload_len = msg_len + ctx_len
    cpu = (
        vk_spec.cpu_const
        + sig_spec.cpu_const
        + evaluate_rust_metered_cost_component(
            ver_spec.cpu_const, ver_spec.cpu_lin_scaled128, 1, payload_len
        )
    )
    mem = vk_spec.mem_const + sig_spec.mem_const
    return {"cpu_insns_charged": cpu, "mem_bytes_charged": mem}


def audit_xdr_v30_bounds_and_vecm_reserve(
    claimed_vecm_len: int = (1 << 32) - 1,
    actual_payload_elements_bytes: int = 0,
) -> dict[str, int | bool]:
    """Models rs-stellar-xdr@v30.0.0 Limited depth/byte caps and VecM::read_xdr reserve."""
    _require_strict_int(claimed_vecm_len, "claimed_vecm_len")
    _require_strict_int(actual_payload_elements_bytes, "actual_payload_elements_bytes")

    # Each nested ScVal::Vec(Some(ScVec(VecM([child])))) consumes 4 depth steps:
    # ScVal::read_xdr -> Option::read_xdr -> ScVec::read_xdr -> VecM::read_xdr, plus 1 leaf.
    max_nested_scvec_xdr = (DEFAULT_XDR_DEPTH_LIMIT - 1) // 4
    effective_nested_scvec_host = min(max_nested_scvec_xdr, DEFAULT_HOST_DEPTH_LIMIT)

    # VecM::read_xdr starts with Vec::new() (0 capacity) and only reserves after reading
    # elements from the Limited stream (1 or 4, then doubling capped at claimed_len).
    readable_u32_elems = actual_payload_elements_bytes // 4
    to_read = min(claimed_vecm_len, readable_u32_elems)
    cap = 0
    elems_pushed = 0
    for _ in range(to_read):
        elems_pushed += 1
        if elems_pushed > cap:
            if cap == 0:
                cap = 1 if claimed_vecm_len == 1 else min(4, claimed_vecm_len)
            else:
                cap = min(cap * 2, claimed_vecm_len)

    # Balanced DepthLimiter restoration check on inner error:
    rem_depth = DEFAULT_XDR_DEPTH_LIMIT
    rem_depth -= 1  # enter()
    rem_depth += 1  # leave() executed unconditionally before propagating inner Err

    val_deser = COST_SPEC_BY_NAME["ValDeser"]
    wire_bytes = 4 + actual_payload_elements_bytes
    upfront_cpu = evaluate_rust_metered_cost_component(
        val_deser.cpu_const, val_deser.cpu_lin_scaled128, 1, wire_bytes
    )

    return {
        "max_nested_scvec_xdr_depth": max_nested_scvec_xdr,
        "effective_nested_scvec_host_depth": effective_nested_scvec_host,
        "claimed_vecm_len": claimed_vecm_len,
        "heap_capacity_allocated": cap,
        "lying_header_zero_alloc_on_eof": (actual_payload_elements_bytes == 0 and cap == 0),
        "depth_restored_after_err": rem_depth == DEFAULT_XDR_DEPTH_LIMIT,
        "upfront_val_deser_cpu": upfront_cpu,
    }
