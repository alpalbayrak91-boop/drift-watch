-- SPDX-FileCopyrightText: 2026 Alp Albayrak
-- SPDX-License-Identifier: MIT
set_option autoImplicit false

/-
  DriftWatchCvpDec15MythosCyberGrantSoundness.lean
  Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477

  SCOPE AND HONESTY DECLARATION:
  - What this file proves (Pure-Init Lean 4.36.0, --trust=0 -DwarningAsError=true, 0 sorry, 0 decide):
    16 universally quantified discrete soundness theorems (cmg01..cmg16) over Nat, Int, and Bool
    for src/drift_watch/cvp_dec15_mythos_cyber_grant_guard.py:
      * cmg01..cmg02: Costly-State-Verification (Townsend 1979) Alpha-Omega proposal gate,
        proving rejection of >5000 bps stipend share, non-human prose, unconfirmed fiscal host,
        or solo zero-traction repos, plus exact iff characterization.
      * cmg03..cmg05: Renewal-Reward ETag-less vs live telemetry TTL resolver, proving that
        live telemetry paths (/rate-limit) and no-store responses always force 0s TTL while
        ETag-less bibliographic endpoints recover positive bounded floor TTL min(tauStar, cap).
      * cmg06..cmg10: Anthropic Cyber Verification Program (CVP) Dec 15 2026 (epoch 1797292800)
        access, seat+admin cap, ZDR conflict, and Workload Identity Federation (WIF) cutoff guard.
      * cmg11: Discrete Shiryaev-Roberts sequential drift recursion monotonicity and 2x step growth.
      * cmg12..cmg14: Mythos + Fable 50% shared weekly subcap + 1:1 regular-limit double-deduction
        and Priority-1 trunk reservation headroom conservation under zero-overage lock.
      * cmg15..cmg16: 6-slot pure-AST gate [0, 10000] bounds, exact 10000 <-> all-6-true iff,
        -35000 invalid-type separation, and universal 801-bps supermodular synergy across all
        prefix boolean states (g1..g4).
  - What this file does NOT prove:
    Live HTTP network transport, empirical OpenAlex work-count ratios, external grant committee
    discretion, or CPython runtime internals.
  - Hygiene: Zero ASCII-36 characters, zero sorryAx, zero boolean-reflection decide tactics.
-/

namespace DriftWatchCvpDec15MythosCyberGrantSoundness

theorem bleFalseOfGt {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  rw [Bool.eq_false_iff]
  intro hBle
  have hLe : a ≤ b := Nat.le_of_ble_eq_true hBle
  omega

theorem bleTrueOfLe {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := by
  exact Nat.ble_eq.mpr h

/-- Operator 1: Costly-State-Verification gate for OpenSSF Alpha-Omega proposals. -/
def admitAlphaOmegaCsv
    (isHumanAuthored fiscalHostConfirmed : Bool)
    (stipendBps humanMaintainers downstreamDeps : Nat) : Bool :=
  isHumanAuthored &&
  fiscalHostConfirmed &&
  Nat.ble stipendBps 5000 &&
  (Nat.ble 2 humanMaintainers || Nat.ble 10 downstreamDeps)

theorem cmg01_ao_stipend_or_ai_or_solo_rejected
    (isHuman fiscalOk : Bool)
    (stipendBps maintainers deps : Nat)
    (hViolation :
      isHuman = false ∨
      fiscalOk = false ∨
      5000 < stipendBps ∨
      (maintainers < 2 ∧ deps < 10)) :
    admitAlphaOmegaCsv isHuman fiscalOk stipendBps maintainers deps = false := by
  unfold admitAlphaOmegaCsv
  rcases hViolation with hH | hF | hS | ⟨hM, hD⟩
  · subst hH; simp
  · subst hF; simp
  · have hBle : Nat.ble stipendBps 5000 = false := bleFalseOfGt hS
    simp [hBle]
  · have hM2 : Nat.ble 2 maintainers = false := bleFalseOfGt hM
    have hD10 : Nat.ble 10 deps = false := bleFalseOfGt hD
    simp [hM2, hD10]

theorem cmg02_ao_compliant_proposal_iff
    (isHuman fiscalOk : Bool)
    (stipendBps maintainers deps : Nat) :
    admitAlphaOmegaCsv isHuman fiscalOk stipendBps maintainers deps = true ↔
      (isHuman = true ∧
       fiscalOk = true ∧
       stipendBps ≤ 5000 ∧
       (2 ≤ maintainers ∨ 10 ≤ deps)) := by
  unfold admitAlphaOmegaCsv
  simp [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, and_assoc]

/-- Operator 2: Renewal-Reward ETag-less vs live telemetry TTL resolver. -/
def minNat (a b : Nat) : Nat :=
  if a ≤ b then a else b

def resolveRenewalRewardTtl
    (isTelemetryPath noStore mustReval hasValidator : Bool)
    (ccMaxAgeSec tauStarSec capSec : Nat) : Nat :=
  if isTelemetryPath || noStore then
    0
  else if mustReval && hasValidator then
    0
  else if 0 < ccMaxAgeSec then
    minNat ccMaxAgeSec capSec
  else if !hasValidator then
    minNat tauStarSec capSec
  else
    0

theorem cmg03_telemetry_path_forces_zero_ttl
    (noStore mustReval hasValidator : Bool)
    (ccMaxAgeSec tauStarSec capSec : Nat) :
    resolveRenewalRewardTtl true noStore mustReval hasValidator ccMaxAgeSec tauStarSec capSec = 0 := by
  unfold resolveRenewalRewardTtl
  simp

theorem cmg04_etagless_non_telemetry_recovers_positive_tau
    (mustReval : Bool)
    (tauStarSec capSec : Nat)
    (hTau : 1 ≤ tauStarSec)
    (hCap : 1 ≤ capSec) :
    1 ≤ resolveRenewalRewardTtl false false mustReval false 0 tauStarSec capSec ∧
    resolveRenewalRewardTtl false false mustReval false 0 tauStarSec capSec ≤ capSec := by
  unfold resolveRenewalRewardTtl minNat
  simp
  by_cases hLe : tauStarSec ≤ capSec <;> simp [hLe] <;> omega

theorem cmg05_no_store_always_forces_zero_ttl
    (isTelemetry mustReval hasValidator : Bool)
    (ccMaxAgeSec tauStarSec capSec : Nat) :
    resolveRenewalRewardTtl isTelemetry true mustReval hasValidator ccMaxAgeSec tauStarSec capSec = 0 := by
  unfold resolveRenewalRewardTtl
  simp

/-- Operator 3: Anthropic CVP Dec 15 2026 (epoch 1797292800) access & WIF cutoff guard.
    tierCode: 0 = DEFENSE_ACCESS, 1 = RED_TEAM, 2 = SPECIALIZED. -/
def cvpSeatCapOk (tierCode activeSeats orgAdmins : Nat) : Bool :=
  if tierCode = 0 then
    true
  else if tierCode = 1 then
    Nat.ble (activeSeats + orgAdmins) 75
  else if tierCode = 2 then
    Nat.ble (activeSeats + orgAdmins) 25
  else
    false

def cvpAuthOk
    (tierCode nowEpoch keyTtlSec : Nat)
    (usesWif apiKeysDisabled phishingMfa : Bool) : Bool :=
  if tierCode = 0 then
    if Nat.ble 1797292800 nowEpoch then
      usesWif && apiKeysDisabled && phishingMfa
    else
      (usesWif && apiKeysDisabled) || (Nat.ble 1 keyTtlSec && Nat.ble keyTtlSec 604800)
  else if tierCode = 1 || tierCode = 2 then
    usesWif && apiKeysDisabled && phishingMfa
  else
    false

def admitCvpAccess
    (planIsPaid isOrg isDefaultWorkspace requiresZdr hasZdrExemption : Bool)
    (usesWif apiKeysDisabled phishingMfa : Bool)
    (tierCode activeSeats orgAdmins nowEpoch keyTtlSec : Nat) : Bool :=
  planIsPaid &&
  (!isDefaultWorkspace) &&
  (if tierCode = 0 then true else isOrg) &&
  (if requiresZdr then hasZdrExemption else true) &&
  cvpSeatCapOk tierCode activeSeats orgAdmins &&
  cvpAuthOk tierCode nowEpoch keyTtlSec usesWif apiKeysDisabled phishingMfa

theorem cmg06_cvp_free_plan_always_blocked
    (isOrg isDefault requiresZdr hasEx usesWif noKeys mfa : Bool)
    (tier seats admins nowEpoch ttl : Nat) :
    admitCvpAccess false isOrg isDefault requiresZdr hasEx usesWif noKeys mfa tier seats admins nowEpoch ttl = false := by
  unfold admitCvpAccess
  simp

theorem cmg07_cvp_individual_blocked_from_redteam_and_specialized
    (paid isDefault requiresZdr hasEx usesWif noKeys mfa : Bool)
    (tier seats admins nowEpoch ttl : Nat)
    (hTier : tier ≠ 0) :
    admitCvpAccess paid false isDefault requiresZdr hasEx usesWif noKeys mfa tier seats admins nowEpoch ttl = false := by
  unfold admitCvpAccess
  simp [hTier]

theorem cmg08_cvp_dec15_cutoff_blocks_non_wif_or_keys_or_no_mfa
    (paid isOrg isDefault requiresZdr hasEx usesWif noKeys mfa : Bool)
    (tier seats admins nowEpoch ttl : Nat)
    (hAfter : 1797292800 ≤ nowEpoch)
    (hMissing : usesWif = false ∨ noKeys = false ∨ mfa = false) :
    admitCvpAccess paid isOrg isDefault requiresZdr hasEx usesWif noKeys mfa tier seats admins nowEpoch ttl = false := by
  unfold admitCvpAccess cvpAuthOk
  have hBle : Nat.ble 1797292800 nowEpoch = true := bleTrueOfLe hAfter
  have hAuthFalse : (usesWif && noKeys && mfa) = false := by
    rcases hMissing with rfl | rfl | rfl <;> simp
  by_cases hT0 : tier = 0
  · subst hT0; simp [hBle, hAuthFalse]
  · by_cases hT12 : (tier = 1 || tier = 2) = true
    · simp [hT0, hT12, hAuthFalse]
    · simp [hT0, hT12]

theorem cmg09_cvp_seat_plus_admin_cap_blocks_revocation
    (paid isOrg isDefault requiresZdr hasEx usesWif noKeys mfa : Bool)
    (seats admins nowEpoch ttl : Nat) :
    (75 < seats + admins →
      admitCvpAccess paid isOrg isDefault requiresZdr hasEx usesWif noKeys mfa 1 seats admins nowEpoch ttl = false) ∧
    (25 < seats + admins →
      admitCvpAccess paid isOrg isDefault requiresZdr hasEx usesWif noKeys mfa 2 seats admins nowEpoch ttl = false) := by
  refine ⟨?_, ?_⟩
  · intro hGt75
    unfold admitCvpAccess cvpSeatCapOk
    have hBle : Nat.ble (seats + admins) 75 = false := bleFalseOfGt hGt75
    simp [hBle]
  · intro hGt25
    unfold admitCvpAccess cvpSeatCapOk
    have hBle : Nat.ble (seats + admins) 25 = false := bleFalseOfGt hGt25
    simp [hBle]

theorem cmg10_cvp_zdr_without_exemption_blocked
    (paid isOrg isDefault usesWif noKeys mfa : Bool)
    (tier seats admins nowEpoch ttl : Nat) :
    admitCvpAccess paid isOrg isDefault true false usesWif noKeys mfa tier seats admins nowEpoch ttl = false := by
  unfold admitCvpAccess
  simp

/-- Parametric Shiryaev-Roberts fixed-point sequential drift update over positive scale S. -/
def srStepScaled (scale rPrev lr : Nat) : Nat :=
  ((scale + rPrev) * lr) / scale

def srStepBps (rPrevBps lrBps : Nat) : Nat :=
  srStepScaled 10000 rPrevBps lrBps

theorem srStepScaled_monotone_and_2x
    {scale : Nat}
    (hScale : 0 < scale)
    (r1 r2 lr : Nat)
    (hLe : r1 ≤ r2) :
    srStepScaled scale r1 lr ≤ srStepScaled scale r2 lr ∧
    (2 * scale ≤ lr → r1 + 2 ≤ srStepScaled scale r1 lr) := by
  unfold srStepScaled
  refine ⟨?_, ?_⟩
  · exact Nat.div_le_div_right (Nat.mul_le_mul_right lr (by omega))
  · intro hLr
    have hMul : (r1 + 2) * scale ≤ (scale + r1) * lr := by
      have h2 : r1 + 2 ≤ 2 * (scale + r1) := by omega
      have h1 : (r1 + 2) * scale ≤ (scale + r1) * (2 * scale) := by
        calc
          (r1 + 2) * scale ≤ (2 * (scale + r1)) * scale := Nat.mul_le_mul_right scale h2
          _ = 2 * ((scale + r1) * scale) := by rw [Nat.mul_assoc]
          _ = (scale + r1) * (2 * scale) := by rw [Nat.mul_left_comm]
      exact Nat.le_trans h1 (Nat.mul_le_mul_left (scale + r1) hLr)
    have hDiv : ((r1 + 2) * scale) / scale ≤ ((scale + r1) * lr) / scale :=
      Nat.div_le_div_right hMul
    rwa [Nat.mul_div_cancel (r1 + 2) hScale] at hDiv

theorem cmg11_shiryaev_roberts_monotone_and_2x_growth
    (r1 r2 lrBps : Nat)
    (hLe : r1 ≤ r2) :
    srStepBps r1 lrBps ≤ srStepBps r2 lrBps ∧
    (20000 ≤ lrBps → r1 + 2 ≤ srStepBps r1 lrBps) := by
  unfold srStepBps
  exact srStepScaled_monotone_and_2x (by omega) r1 r2 lrBps hLe

/-- Operator 4: Mythos + Fable 50% shared weekly subcap & trunk reservation guard. -/
def admitMythosFableTrunk
    (isMaxOrUltra zeroOverageLock isMythos isP1 : Bool)
    (usedMF usedReg req wTotal rTrunk : Nat) : Bool :=
  if !zeroOverageLock then
    false
  else if req = 0 then
    false
  else if !isMaxOrUltra then
    (!isMythos) && Nat.ble (usedReg + req) wTotal
  else
    let wSub := wTotal / 2
    let capEff := if isP1 then wSub else wSub - rTrunk
    Nat.ble (usedMF + req) capEff && Nat.ble (usedReg + req) wTotal

theorem cmg12_pro_plan_mythos_blocked_under_zero_overage
    (isP1 : Bool)
    (usedMF usedReg req wTotal rTrunk : Nat) :
    admitMythosFableTrunk false true true isP1 usedMF usedReg req wTotal rTrunk = false := by
  unfold admitMythosFableTrunk
  by_cases hZ : req = 0 <;> simp [hZ]

theorem cmg13_mythos_fable_50pct_and_regular_conservation
    (isMythos isP1 : Bool)
    (usedMF usedReg req wTotal rTrunk : Nat)
    (hAdmit : admitMythosFableTrunk true true isMythos isP1 usedMF usedReg req wTotal rTrunk = true) :
    usedMF + req ≤ wTotal / 2 ∧ usedReg + req ≤ wTotal ∧ 1 ≤ req := by
  unfold admitMythosFableTrunk at hAdmit
  by_cases hReq0 : req = 0
  · simp [hReq0] at hAdmit
  · by_cases hP1 : isP1 = true
    · simp [hReq0, hP1, Bool.and_eq_true, Nat.ble_eq] at hAdmit
      omega
    · simp [hReq0, hP1, Bool.and_eq_true, Nat.ble_eq] at hAdmit
      omega

theorem cmg14_trunk_reservation_protects_p1_headroom
    (isMythos : Bool)
    (usedMF usedReg p1Req wTotal rTrunk : Nat)
    (hTrunkFit : rTrunk ≤ wTotal / 2)
    (hBelowTrunk : usedMF ≤ wTotal / 2 - rTrunk)
    (hP1Pos : 1 ≤ p1Req)
    (hP1Le : p1Req ≤ rTrunk)
    (hRegFit : usedReg + p1Req ≤ wTotal) :
    admitMythosFableTrunk true true isMythos true usedMF usedReg p1Req wTotal rTrunk = true := by
  unfold admitMythosFableTrunk
  have hReqNe : p1Req ≠ 0 := by omega
  have hSubFit : usedMF + p1Req ≤ wTotal / 2 := by omega
  have hBleSub : Nat.ble (usedMF + p1Req) (wTotal / 2) = true := bleTrueOfLe hSubFit
  have hBleReg : Nat.ble (usedReg + p1Req) wTotal = true := bleTrueOfLe hRegFit
  simp [hReqNe, hBleSub, hBleReg]

/-- Operator 5: 6-slot pure-AST readiness gate with universal supermodular synergy. -/
def bWeight (b : Bool) (w : Int) : Int :=
  if b then w else 0

def cvpGate6ValidBps (g1 g2 g3 g4 g5 g6 : Bool) : Int :=
  let base :=
    bWeight g1 1600 +
    bWeight g2 1500 +
    bWeight g3 1600 +
    bWeight g4 1500 +
    bWeight g5 1500 +
    bWeight g6 1499
  let syn := if g5 && g6 then 801 else 0
  base + syn

def cvpGate6CheckedBps (validTypes : Bool) (g1 g2 g3 g4 g5 g6 : Bool) : Int :=
  if validTypes then cvpGate6ValidBps g1 g2 g3 g4 g5 g6 else -35000

theorem cmg15_gate6_bounds_iff_and_fail_closed
    (g1 g2 g3 g4 g5 g6 : Bool) :
    0 ≤ cvpGate6CheckedBps true g1 g2 g3 g4 g5 g6 ∧
    cvpGate6CheckedBps true g1 g2 g3 g4 g5 g6 ≤ 10000 ∧
    (cvpGate6CheckedBps true g1 g2 g3 g4 g5 g6 = 10000 ↔
      (g1 = true ∧ g2 = true ∧ g3 = true ∧ g4 = true ∧ g5 = true ∧ g6 = true)) ∧
    cvpGate6CheckedBps false g1 g2 g3 g4 g5 g6 = -35000 := by
  unfold cvpGate6CheckedBps cvpGate6ValidBps bWeight
  cases g1 <;> cases g2 <;> cases g3 <;> cases g4 <;> cases g5 <;> cases g6 <;> simp

theorem cmg16_gate6_universal_supermodular_synergy
    (g1 g2 g3 g4 : Bool) :
    cvpGate6ValidBps g1 g2 g3 g4 true true +
    cvpGate6ValidBps g1 g2 g3 g4 false false -
    (cvpGate6ValidBps g1 g2 g3 g4 true false +
     cvpGate6ValidBps g1 g2 g3 g4 false true) = 801 := by
  unfold cvpGate6ValidBps bWeight
  cases g1 <;> cases g2 <;> cases g3 <;> cases g4 <;> simp

#print axioms cmg01_ao_stipend_or_ai_or_solo_rejected
#print axioms cmg02_ao_compliant_proposal_iff
#print axioms cmg03_telemetry_path_forces_zero_ttl
#print axioms cmg04_etagless_non_telemetry_recovers_positive_tau
#print axioms cmg05_no_store_always_forces_zero_ttl
#print axioms cmg06_cvp_free_plan_always_blocked
#print axioms cmg07_cvp_individual_blocked_from_redteam_and_specialized
#print axioms cmg08_cvp_dec15_cutoff_blocks_non_wif_or_keys_or_no_mfa
#print axioms cmg09_cvp_seat_plus_admin_cap_blocks_revocation
#print axioms cmg10_cvp_zdr_without_exemption_blocked
#print axioms cmg11_shiryaev_roberts_monotone_and_2x_growth
#print axioms cmg12_pro_plan_mythos_blocked_under_zero_overage
#print axioms cmg13_mythos_fable_50pct_and_regular_conservation
#print axioms cmg14_trunk_reservation_protects_p1_headroom
#print axioms cmg15_gate6_bounds_iff_and_fail_closed
#print axioms cmg16_gate6_universal_supermodular_synergy

end DriftWatchCvpDec15MythosCyberGrantSoundness
