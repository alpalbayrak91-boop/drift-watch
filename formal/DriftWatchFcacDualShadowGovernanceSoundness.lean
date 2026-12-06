/-
SPDX-License-Identifier: Apache-2.0
Module: DriftWatchFcacDualShadowGovernanceSoundness.lean

Scope Statement:
Pure-Init Lean 4 formal verification (--trust=0 -DwarningAsError=true, zero Mathlib
dependencies) for the integer basis-point core of
`drift_watch.fcac_dual_shadow_governance_guard`: three-factor provenance gate,
circuit-suspension blocking, maintenance freeze-step cutoff, non-negative surplus
clamping, strict negativity of ineligible dual-shadow indices, eligible-over-ineligible
dominance at equal resource cost, and antitonicity in both quota and operator shadow
prices. Continuous IEEE-754 Weibull rate-limit hazard evaluation is tested in Python.
-/

namespace DriftWatch.FcacDualShadowGovernance

structure ArmPolicyConfig where
  circuitSuspended : Bool
  freezeActive : Bool
  freezeStep : Nat
  provenanceRestricted : Bool
  humanAuthoredSpec : Bool
  repoHasGeneratedCode : Bool
  generatedCodeDisclosed : Bool
  generatedRuntimePatch : Bool
  deriving Repr, DecidableEq

def provenanceGateCompliant
    (humanSpec repoHasGen genDisclosed genRuntimePatch : Bool) : Bool :=
  humanSpec && (!repoHasGen || genDisclosed) && !genRuntimePatch

def armProvenanceOk (cfg : ArmPolicyConfig) : Bool :=
  !cfg.provenanceRestricted ||
    provenanceGateCompliant
      cfg.humanAuthoredSpec
      cfg.repoHasGeneratedCode
      cfg.generatedCodeDisclosed
      cfg.generatedRuntimePatch

def armFreezeWindowOpen (cfg : ArmPolicyConfig) (step : Nat) : Bool :=
  !cfg.freezeActive || decide (step <= cfg.freezeStep)

def isArmDispatchEligible (cfg : ArmPolicyConfig) (step : Nat) : Bool :=
  !cfg.circuitSuspended && armFreezeWindowOpen cfg step && armProvenanceOk cfg

def clampedCompliantSurplusBps (cfg : ArmPolicyConfig) (step : Nat) (grossBps : Int) : Int :=
  if isArmDispatchEligible cfg step && decide (0 < grossBps) then
    grossBps
  else
    0

def fcacDualShadowIndexBps
    (cfg : ArmPolicyConfig)
    (step : Nat)
    (grossBps urgencyBps quotaUnits operatorUnits lambdaQuota lambdaOperator : Int) : Int :=
  if isArmDispatchEligible cfg step then
    clampedCompliantSurplusBps cfg step grossBps + urgencyBps -
      quotaUnits * lambdaQuota - operatorUnits * lambdaOperator
  else
    -1 - quotaUnits * lambdaQuota - operatorUnits * lambdaOperator

theorem provenance_rejects_unauthored_spec
    (repoHasGen genDisclosed genRuntimePatch : Bool) :
    provenanceGateCompliant false repoHasGen genDisclosed genRuntimePatch = false := by
  simp [provenanceGateCompliant]

theorem provenance_rejects_undisclosed_generated_code
    (humanSpec genRuntimePatch : Bool) :
    provenanceGateCompliant humanSpec true false genRuntimePatch = false := by
  cases humanSpec <;> simp [provenanceGateCompliant]

theorem provenance_rejects_generated_runtime_patch
    (humanSpec repoHasGen genDisclosed : Bool) :
    provenanceGateCompliant humanSpec repoHasGen genDisclosed true = false := by
  cases humanSpec <;> cases repoHasGen <;> cases genDisclosed <;>
    simp [provenanceGateCompliant]

theorem provenance_accepts_disclosed_repo_human_patch :
    provenanceGateCompliant true true true false = true := by
  rfl

theorem circuit_suspended_blocks_dispatch
    (cfg : ArmPolicyConfig) (step : Nat)
    (hSusp : cfg.circuitSuspended = true) :
    isArmDispatchEligible cfg step = false := by
  simp [isArmDispatchEligible, hSusp]

theorem post_freeze_step_blocks_dispatch
    (cfg : ArmPolicyConfig) (step : Nat)
    (hFreeze : cfg.freezeActive = true)
    (hAfter : cfg.freezeStep < step) :
    isArmDispatchEligible cfg step = false := by
  have hNotLe : ¬ (step <= cfg.freezeStep) := Nat.not_le.mpr hAfter
  simp [isArmDispatchEligible, armFreezeWindowOpen, hFreeze, hNotLe]

theorem undisclosed_generated_code_blocks_dispatch
    (cfg : ArmPolicyConfig) (step : Nat)
    (hRestr : cfg.provenanceRestricted = true)
    (hHasGen : cfg.repoHasGeneratedCode = true)
    (hUndisc : cfg.generatedCodeDisclosed = false) :
    isArmDispatchEligible cfg step = false := by
  have hGate :
      provenanceGateCompliant cfg.humanAuthoredSpec cfg.repoHasGeneratedCode cfg.generatedCodeDisclosed cfg.generatedRuntimePatch = false := by
    rw [hHasGen, hUndisc]
    exact provenance_rejects_undisclosed_generated_code cfg.humanAuthoredSpec cfg.generatedRuntimePatch
  simp [isArmDispatchEligible, armProvenanceOk, hRestr, hGate]

theorem clamped_surplus_nonneg
    (cfg : ArmPolicyConfig) (step : Nat) (grossBps : Int) :
    0 <= clampedCompliantSurplusBps cfg step grossBps := by
  unfold clampedCompliantSurplusBps
  split
  · rename_i hCond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    omega
  · omega

theorem clamped_surplus_le_max_zero_gross
    (cfg : ArmPolicyConfig) (step : Nat) (grossBps : Int) :
    clampedCompliantSurplusBps cfg step grossBps <= max 0 grossBps := by
  unfold clampedCompliantSurplusBps
  split <;> omega

private theorem mul_nonneg_int {a b : Int} (ha : 0 <= a) (hb : 0 <= b) : 0 <= a * b :=
  Int.mul_nonneg ha hb

theorem ineligible_index_strictly_negative
    (cfg : ArmPolicyConfig) (step : Nat)
    (grossBps urgencyBps quotaUnits operatorUnits lambdaQuota lambdaOperator : Int)
    (hInelig : isArmDispatchEligible cfg step = false)
    (hQ : 0 <= quotaUnits) (hO : 0 <= operatorUnits)
    (hLQ : 0 <= lambdaQuota) (hLO : 0 <= lambdaOperator) :
    fcacDualShadowIndexBps cfg step grossBps urgencyBps quotaUnits operatorUnits lambdaQuota lambdaOperator < 0 := by
  have hPQ : 0 <= quotaUnits * lambdaQuota := mul_nonneg_int hQ hLQ
  have hPO : 0 <= operatorUnits * lambdaOperator := mul_nonneg_int hO hLO
  simp [fcacDualShadowIndexBps, hInelig]
  omega

theorem circuit_suspended_index_strictly_negative
    (cfg : ArmPolicyConfig) (step : Nat)
    (grossBps urgencyBps quotaUnits operatorUnits lambdaQuota lambdaOperator : Int)
    (hSusp : cfg.circuitSuspended = true)
    (hQ : 0 <= quotaUnits) (hO : 0 <= operatorUnits)
    (hLQ : 0 <= lambdaQuota) (hLO : 0 <= lambdaOperator) :
    fcacDualShadowIndexBps cfg step grossBps urgencyBps quotaUnits operatorUnits lambdaQuota lambdaOperator < 0 :=
  ineligible_index_strictly_negative cfg step grossBps urgencyBps quotaUnits operatorUnits lambdaQuota lambdaOperator
    (circuit_suspended_blocks_dispatch cfg step hSusp) hQ hO hLQ hLO

theorem undisclosed_generated_index_strictly_negative
    (cfg : ArmPolicyConfig) (step : Nat)
    (grossBps urgencyBps quotaUnits operatorUnits lambdaQuota lambdaOperator : Int)
    (hRestr : cfg.provenanceRestricted = true)
    (hHasGen : cfg.repoHasGeneratedCode = true)
    (hUndisc : cfg.generatedCodeDisclosed = false)
    (hQ : 0 <= quotaUnits) (hO : 0 <= operatorUnits)
    (hLQ : 0 <= lambdaQuota) (hLO : 0 <= lambdaOperator) :
    fcacDualShadowIndexBps cfg step grossBps urgencyBps quotaUnits operatorUnits lambdaQuota lambdaOperator < 0 :=
  ineligible_index_strictly_negative cfg step grossBps urgencyBps quotaUnits operatorUnits lambdaQuota lambdaOperator
    (undisclosed_generated_code_blocks_dispatch cfg step hRestr hHasGen hUndisc) hQ hO hLQ hLO

theorem eligible_strictly_dominates_ineligible
    (cfgOk cfgBad : ArmPolicyConfig) (step : Nat)
    (grossOk grossBad urgOk urgBad quotaUnits operatorUnits lambdaQuota lambdaOperator : Int)
    (hOk : isArmDispatchEligible cfgOk step = true)
    (hBad : isArmDispatchEligible cfgBad step = false)
    (hUrg : 0 <= urgOk) :
    fcacDualShadowIndexBps cfgBad step grossBad urgBad quotaUnits operatorUnits lambdaQuota lambdaOperator <
      fcacDualShadowIndexBps cfgOk step grossOk urgOk quotaUnits operatorUnits lambdaQuota lambdaOperator := by
  have hSurp : 0 <= clampedCompliantSurplusBps cfgOk step grossOk := clamped_surplus_nonneg cfgOk step grossOk
  simp [fcacDualShadowIndexBps, hOk, hBad]
  omega

theorem index_antitone_in_lambda_quota
    (cfg : ArmPolicyConfig) (step : Nat)
    (grossBps urgencyBps quotaUnits operatorUnits lq1 lq2 lambdaOperator : Int)
    (hQ : 0 <= quotaUnits) (hLe : lq1 <= lq2) :
    fcacDualShadowIndexBps cfg step grossBps urgencyBps quotaUnits operatorUnits lq2 lambdaOperator <=
      fcacDualShadowIndexBps cfg step grossBps urgencyBps quotaUnits operatorUnits lq1 lambdaOperator := by
  have hDiff : 0 <= quotaUnits * (lq2 - lq1) := mul_nonneg_int hQ (by omega)
  have hMul : quotaUnits * lq1 <= quotaUnits * lq2 := by
    have hEq : quotaUnits * lq2 - quotaUnits * lq1 = quotaUnits * (lq2 - lq1) := by
      rw [Int.mul_sub]
    omega
  unfold fcacDualShadowIndexBps
  split <;> omega

theorem index_antitone_in_lambda_operator
    (cfg : ArmPolicyConfig) (step : Nat)
    (grossBps urgencyBps quotaUnits operatorUnits lambdaQuota lo1 lo2 : Int)
    (hO : 0 <= operatorUnits) (hLe : lo1 <= lo2) :
    fcacDualShadowIndexBps cfg step grossBps urgencyBps quotaUnits operatorUnits lambdaQuota lo2 <=
      fcacDualShadowIndexBps cfg step grossBps urgencyBps quotaUnits operatorUnits lambdaQuota lo1 := by
  have hDiff : 0 <= operatorUnits * (lo2 - lo1) := mul_nonneg_int hO (by omega)
  have hMul : operatorUnits * lo1 <= operatorUnits * lo2 := by
    have hEq : operatorUnits * lo2 - operatorUnits * lo1 = operatorUnits * (lo2 - lo1) := by
      rw [Int.mul_sub]
    omega
  unfold fcacDualShadowIndexBps
  split <;> omega

#print axioms provenance_rejects_undisclosed_generated_code
#print axioms clamped_surplus_le_max_zero_gross
#print axioms circuit_suspended_index_strictly_negative
#print axioms eligible_strictly_dominates_ineligible
#print axioms index_antitone_in_lambda_quota
#print axioms index_antitone_in_lambda_operator

end DriftWatch.FcacDualShadowGovernance
