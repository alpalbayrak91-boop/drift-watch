-- SPDX-FileCopyrightText: 2026 Alp Albayrak
-- SPDX-License-Identifier: MIT
/-
  DriftWatchSadwObsQuotaSoundness.lean
  Pure-Init Lean 4 formal soundness suite (zero external imports, zero sorry,
  zero axiom, zero decide/native_decide, zero warnings, zero ASCII-36 bytes).
-/

namespace DriftWatch.SadwObsQuota

def cfMonthlyBudgetMib : Int := 32768
def cfHalfBudgetMib    : Int := 16384
def cfLock80BudgetMib  : Int := 26214
def cfHardStopMib      : Int := 30720

def inDomain (b0 b1 b2 persistOff streak : Int) : Prop :=
  0 ≤ b0 ∧ b0 ≤ 10 ∧
  0 ≤ b1 ∧ b1 ≤ 10 ∧
  0 ≤ b2 ∧ b2 ≤ 10 ∧
  0 ≤ persistOff ∧ persistOff ≤ 1 ∧
  0 ≤ streak ∧ streak ≤ 100

def isAdmitted (b0 b1 b2 persistOff streak : Int) : Prop :=
  0 ≤ b0 ∧ b0 ≤ 10 ∧
  0 ≤ b1 ∧ b1 ≤ 10 ∧
  2 ≤ b2 ∧ b2 ≤ 10 ∧
  persistOff = 1 ∧
  0 ≤ streak ∧ streak ≤ 2

def polyScoreBps (b0 b1 b2 streak : Int) : Int :=
  500 + 210 * b0 + 220 * b1 + 200 * b2 + 12 * (b0 * b1) + 10 * (b1 * b2) + 10 * (b0 * b2) - 280 * streak

def sadwObsBinGateBps (b0 b1 b2 persistOff streak : Int) : Int :=
  if b0 < 0 || b0 > 10 || b1 < 0 || b1 > 10 || b2 < 0 || b2 > 10 ||
     persistOff < 0 || persistOff > 1 || streak < 0 || streak > 100 then
    -31000
  else if persistOff != 1 then
    -29000
  else if b2 < 2 then
    -28000
  else if streak ≥ 3 then
    -27000
  else
    polyScoreBps b0 b1 b2 streak

def cfRecommendedSamplingBps (usedMib persistOff : Int) : Int :=
  if persistOff != 1 then
    0
  else if usedMib ≥ cfHardStopMib then
    0
  else if usedMib ≥ cfLock80BudgetMib then
    100
  else if usedMib ≥ cfHalfBudgetMib then
    250
  else
    1000

def cfPersistedStorageCostMicroUsd (persistedGb rateMicroUsdPerGb persistOff : Int) : Int :=
  if persistOff == 1 then 0 else persistedGb * rateMicroUsdPerGb

theorem thm01_ood_rejects_minus_31000 (b0 b1 b2 persistOff streak : Int)
    (h : b0 < 0 ∨ b0 > 10 ∨ b1 < 0 ∨ b1 > 10 ∨ b2 < 0 ∨ b2 > 10 ∨
         persistOff < 0 ∨ persistOff > 1 ∨ streak < 0 ∨ streak > 100) :
    sadwObsBinGateBps b0 b1 b2 persistOff streak = -31000 := by
  unfold sadwObsBinGateBps
  split
  · rfl
  · next hdom =>
    exfalso
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hdom
    omega

theorem thm02_persist_leak_rejects_minus_29000 (b0 b1 b2 streak : Int)
    (hdom : inDomain b0 b1 b2 0 streak) :
    sadwObsBinGateBps b0 b1 b2 0 streak = -29000 := by
  rcases hdom with ⟨_, _, _, _, _, _, _, _, _, _⟩
  unfold sadwObsBinGateBps
  split
  · next hbad =>
    exfalso
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
    omega
  · rfl

theorem thm03_lock80_violation_rejects_minus_28000 (b0 b1 b2 streak : Int)
    (hdom : inDomain b0 b1 b2 1 streak) (_hb2 : b2 < 2) :
    sadwObsBinGateBps b0 b1 b2 1 streak = -28000 := by
  rcases hdom with ⟨_, _, _, _, _, _, _, _, _, _⟩
  unfold sadwObsBinGateBps
  split
  · next hbad =>
    exfalso
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
    omega
  · split
    · next hp => contradiction
    · rfl

theorem thm04_http429_streak_rejects_minus_27000 (b0 b1 b2 streak : Int)
    (hdom : inDomain b0 b1 b2 1 streak) (hb2 : 2 ≤ b2) (_hs : 3 ≤ streak) :
    sadwObsBinGateBps b0 b1 b2 1 streak = -27000 := by
  rcases hdom with ⟨_, _, _, _, _, _, _, _, _, _⟩
  unfold sadwObsBinGateBps
  split
  · next hbad =>
    exfalso
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
    omega
  · split
    · next hp => contradiction
    · split
      · omega
      · rfl

theorem thm05_admitted_eval_poly (b0 b1 b2 persistOff streak : Int)
    (hadm : isAdmitted b0 b1 b2 persistOff streak) :
    sadwObsBinGateBps b0 b1 b2 persistOff streak = polyScoreBps b0 b1 b2 streak := by
  rcases hadm with ⟨_, _, _, _, _, _, hp, _, _⟩
  subst hp
  unfold sadwObsBinGateBps
  split
  · next hbad =>
    exfalso
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
    omega
  · split
    · next hp1 => contradiction
    · split
      · omega
      · split
        · omega
        · rfl

theorem thm06_admitted_score_ge_340 (b0 b1 b2 persistOff streak : Int)
    (hadm : isAdmitted b0 b1 b2 persistOff streak) :
    340 ≤ sadwObsBinGateBps b0 b1 b2 persistOff streak := by
  rw [thm05_admitted_eval_poly b0 b1 b2 persistOff streak hadm]
  rcases hadm with ⟨hb0l, _, hb1l, _, hb2l, _, _, _, _⟩
  unfold polyScoreBps
  have h01 : 0 ≤ b0 * b1 := Int.mul_nonneg hb0l hb1l
  have h2pos : 0 ≤ b2 := by omega
  have h12 : 0 ≤ b1 * b2 := Int.mul_nonneg hb1l h2pos
  have h02 : 0 ≤ b0 * b2 := Int.mul_nonneg hb0l h2pos
  omega

theorem thm07_admitted_score_le_10000 (b0 b1 b2 persistOff streak : Int)
    (hadm : isAdmitted b0 b1 b2 persistOff streak) :
    sadwObsBinGateBps b0 b1 b2 persistOff streak ≤ 10000 := by
  rw [thm05_admitted_eval_poly b0 b1 b2 persistOff streak hadm]
  rcases hadm with ⟨_, hb0u, hb1l, hb1u, _, hb2u, _, _, _⟩
  unfold polyScoreBps
  have hb2nn : 0 ≤ b2 := by omega
  have h01 : b0 * b1 ≤ 100 := by
    have : b0 * b1 ≤ 10 * b1 := Int.mul_le_mul_of_nonneg_right hb0u hb1l
    omega
  have h12 : b1 * b2 ≤ 100 := by
    have : b1 * b2 ≤ 10 * b2 := Int.mul_le_mul_of_nonneg_right hb1u hb2nn
    omega
  have h02 : b0 * b2 ≤ 100 := by
    have : b0 * b2 ≤ 10 * b2 := Int.mul_le_mul_of_nonneg_right hb0u hb2nn
    omega
  omega

theorem thm08_rejected_upper_bound_and_separation_gap
    (b0 b1 b2 persistOff streak a0 a1 a2 ap as_ : Int)
    (hrej : ¬ isAdmitted b0 b1 b2 persistOff streak)
    (hadm : isAdmitted a0 a1 a2 ap as_) :
    sadwObsBinGateBps a0 a1 a2 ap as_ - sadwObsBinGateBps b0 b1 b2 persistOff streak ≥ 27340 := by
  have ha : 340 ≤ sadwObsBinGateBps a0 a1 a2 ap as_ := thm06_admitted_score_ge_340 a0 a1 a2 ap as_ hadm
  have hr : sadwObsBinGateBps b0 b1 b2 persistOff streak ≤ -27000 := by
    unfold sadwObsBinGateBps
    split
    · omega
    · next hdom =>
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hdom
      split
      · omega
      · next hp =>
        have hp1 : persistOff = 1 := by
          revert hp; cases decEq persistOff 1 <;> simp [bne]
        split
        · omega
        · split
          · omega
          · exfalso
            apply hrej
            unfold isAdmitted
            omega
  omega

theorem thm09_strict_monotone_b0 (b0 b1 b2 streak : Int)
    (hb0l : 0 ≤ b0) (hb0u : b0 ≤ 9) (hb1l : 0 ≤ b1) (hb1u : b1 ≤ 10)
    (hb2l : 2 ≤ b2) (hb2u : b2 ≤ 10) (hsl : 0 ≤ streak) (hsu : streak ≤ 2) :
    sadwObsBinGateBps b0 b1 b2 1 streak + 230 ≤ sadwObsBinGateBps (b0 + 1) b1 b2 1 streak := by
  rw [thm05_admitted_eval_poly b0 b1 b2 1 streak ⟨hb0l, by omega, hb1l, hb1u, hb2l, hb2u, rfl, hsl, hsu⟩]
  rw [thm05_admitted_eval_poly (b0 + 1) b1 b2 1 streak ⟨by omega, by omega, hb1l, hb1u, hb2l, hb2u, rfl, hsl, hsu⟩]
  unfold polyScoreBps
  have h1 : (b0 + 1) * b1 = b0 * b1 + b1 := by rw [Int.add_mul, Int.one_mul]
  have h2 : (b0 + 1) * b2 = b0 * b2 + b2 := by rw [Int.add_mul, Int.one_mul]
  omega

theorem thm10_strict_monotone_b1 (b0 b1 b2 streak : Int)
    (hb0l : 0 ≤ b0) (hb0u : b0 ≤ 10) (hb1l : 0 ≤ b1) (hb1u : b1 ≤ 9)
    (hb2l : 2 ≤ b2) (hb2u : b2 ≤ 10) (hsl : 0 ≤ streak) (hsu : streak ≤ 2) :
    sadwObsBinGateBps b0 b1 b2 1 streak + 240 ≤ sadwObsBinGateBps b0 (b1 + 1) b2 1 streak := by
  rw [thm05_admitted_eval_poly b0 b1 b2 1 streak ⟨hb0l, hb0u, hb1l, by omega, hb2l, hb2u, rfl, hsl, hsu⟩]
  rw [thm05_admitted_eval_poly b0 (b1 + 1) b2 1 streak ⟨hb0l, hb0u, by omega, by omega, hb2l, hb2u, rfl, hsl, hsu⟩]
  unfold polyScoreBps
  have h1 : b0 * (b1 + 1) = b0 * b1 + b0 := by rw [Int.mul_add, Int.mul_one]
  have h2 : (b1 + 1) * b2 = b1 * b2 + b2 := by rw [Int.add_mul, Int.one_mul]
  omega

theorem thm11_strict_monotone_b2 (b0 b1 b2 streak : Int)
    (hb0l : 0 ≤ b0) (hb0u : b0 ≤ 10) (hb1l : 0 ≤ b1) (hb1u : b1 ≤ 10)
    (hb2l : 2 ≤ b2) (hb2u : b2 ≤ 9) (hsl : 0 ≤ streak) (hsu : streak ≤ 2) :
    sadwObsBinGateBps b0 b1 b2 1 streak + 200 ≤ sadwObsBinGateBps b0 b1 (b2 + 1) 1 streak := by
  rw [thm05_admitted_eval_poly b0 b1 b2 1 streak ⟨hb0l, hb0u, hb1l, hb1u, hb2l, by omega, rfl, hsl, hsu⟩]
  rw [thm05_admitted_eval_poly b0 b1 (b2 + 1) 1 streak ⟨hb0l, hb0u, hb1l, hb1u, by omega, by omega, rfl, hsl, hsu⟩]
  unfold polyScoreBps
  have h1 : b1 * (b2 + 1) = b1 * b2 + b1 := by rw [Int.mul_add, Int.mul_one]
  have h2 : b0 * (b2 + 1) = b0 * b2 + b0 := by rw [Int.mul_add, Int.mul_one]
  omega

theorem thm12_strict_antitone_http429_streak (b0 b1 b2 streak : Int)
    (hb0l : 0 ≤ b0) (hb0u : b0 ≤ 10) (hb1l : 0 ≤ b1) (hb1u : b1 ≤ 10)
    (hb2l : 2 ≤ b2) (hb2u : b2 ≤ 10) (hsl : 0 ≤ streak) (hsu : streak ≤ 1) :
    sadwObsBinGateBps b0 b1 b2 1 (streak + 1) = sadwObsBinGateBps b0 b1 b2 1 streak - 280 := by
  rw [thm05_admitted_eval_poly b0 b1 b2 1 (streak + 1) ⟨hb0l, hb0u, hb1l, hb1u, hb2l, hb2u, rfl, by omega, by omega⟩]
  rw [thm05_admitted_eval_poly b0 b1 b2 1 streak ⟨hb0l, hb0u, hb1l, hb1u, hb2l, hb2u, rfl, hsl, by omega⟩]
  unfold polyScoreBps
  omega

theorem thm13_supermodular_b0_b1_exact_12 (b0 b1 b2 streak : Int)
    (hb0l : 0 ≤ b0) (hb0u : b0 ≤ 9) (hb1l : 0 ≤ b1) (hb1u : b1 ≤ 9)
    (hb2l : 2 ≤ b2) (hb2u : b2 ≤ 10) (hsl : 0 ≤ streak) (hsu : streak ≤ 2) :
    sadwObsBinGateBps (b0 + 1) (b1 + 1) b2 1 streak
      - sadwObsBinGateBps (b0 + 1) b1 b2 1 streak
      - sadwObsBinGateBps b0 (b1 + 1) b2 1 streak
      + sadwObsBinGateBps b0 b1 b2 1 streak = 12 := by
  rw [thm05_admitted_eval_poly (b0 + 1) (b1 + 1) b2 1 streak ⟨by omega, by omega, by omega, by omega, hb2l, hb2u, rfl, hsl, hsu⟩]
  rw [thm05_admitted_eval_poly (b0 + 1) b1 b2 1 streak ⟨by omega, by omega, hb1l, by omega, hb2l, hb2u, rfl, hsl, hsu⟩]
  rw [thm05_admitted_eval_poly b0 (b1 + 1) b2 1 streak ⟨hb0l, by omega, by omega, by omega, hb2l, hb2u, rfl, hsl, hsu⟩]
  rw [thm05_admitted_eval_poly b0 b1 b2 1 streak ⟨hb0l, by omega, hb1l, by omega, hb2l, hb2u, rfl, hsl, hsu⟩]
  unfold polyScoreBps
  have h11 : (b0 + 1) * (b1 + 1) = b0 * b1 + b0 + b1 + 1 := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one]; omega
  have h10 : (b0 + 1) * b1 = b0 * b1 + b1 := by rw [Int.add_mul, Int.one_mul]
  have h01 : b0 * (b1 + 1) = b0 * b1 + b0 := by rw [Int.mul_add, Int.mul_one]
  have hb2a : (b1 + 1) * b2 = b1 * b2 + b2 := by rw [Int.add_mul, Int.one_mul]
  have hb2b : (b0 + 1) * b2 = b0 * b2 + b2 := by rw [Int.add_mul, Int.one_mul]
  omega

theorem thm14_supermodular_b1_b2_exact_10 (b0 b1 b2 streak : Int)
    (hb0l : 0 ≤ b0) (hb0u : b0 ≤ 10) (hb1l : 0 ≤ b1) (hb1u : b1 ≤ 9)
    (hb2l : 2 ≤ b2) (hb2u : b2 ≤ 9) (hsl : 0 ≤ streak) (hsu : streak ≤ 2) :
    sadwObsBinGateBps b0 (b1 + 1) (b2 + 1) 1 streak
      - sadwObsBinGateBps b0 (b1 + 1) b2 1 streak
      - sadwObsBinGateBps b0 b1 (b2 + 1) 1 streak
      + sadwObsBinGateBps b0 b1 b2 1 streak = 10 := by
  rw [thm05_admitted_eval_poly b0 (b1 + 1) (b2 + 1) 1 streak ⟨hb0l, hb0u, by omega, by omega, by omega, by omega, rfl, hsl, hsu⟩]
  rw [thm05_admitted_eval_poly b0 (b1 + 1) b2 1 streak ⟨hb0l, hb0u, by omega, by omega, hb2l, by omega, rfl, hsl, hsu⟩]
  rw [thm05_admitted_eval_poly b0 b1 (b2 + 1) 1 streak ⟨hb0l, hb0u, hb1l, by omega, by omega, by omega, rfl, hsl, hsu⟩]
  rw [thm05_admitted_eval_poly b0 b1 b2 1 streak ⟨hb0l, hb0u, hb1l, by omega, hb2l, by omega, rfl, hsl, hsu⟩]
  unfold polyScoreBps
  have h11 : (b1 + 1) * (b2 + 1) = b1 * b2 + b1 + b2 + 1 := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one]; omega
  have h10 : (b1 + 1) * b2 = b1 * b2 + b2 := by rw [Int.add_mul, Int.one_mul]
  have h01 : b1 * (b2 + 1) = b1 * b2 + b1 := by rw [Int.mul_add, Int.mul_one]
  have ha : b0 * (b1 + 1) = b0 * b1 + b0 := by rw [Int.mul_add, Int.mul_one]
  have hb : b0 * (b2 + 1) = b0 * b2 + b0 := by rw [Int.mul_add, Int.mul_one]
  omega

theorem thm15_supermodular_b0_b2_exact_10 (b0 b1 b2 streak : Int)
    (hb0l : 0 ≤ b0) (hb0u : b0 ≤ 9) (hb1l : 0 ≤ b1) (hb1u : b1 ≤ 10)
    (hb2l : 2 ≤ b2) (hb2u : b2 ≤ 9) (hsl : 0 ≤ streak) (hsu : streak ≤ 2) :
    sadwObsBinGateBps (b0 + 1) b1 (b2 + 1) 1 streak
      - sadwObsBinGateBps (b0 + 1) b1 b2 1 streak
      - sadwObsBinGateBps b0 b1 (b2 + 1) 1 streak
      + sadwObsBinGateBps b0 b1 b2 1 streak = 10 := by
  rw [thm05_admitted_eval_poly (b0 + 1) b1 (b2 + 1) 1 streak ⟨by omega, by omega, hb1l, hb1u, by omega, by omega, rfl, hsl, hsu⟩]
  rw [thm05_admitted_eval_poly (b0 + 1) b1 b2 1 streak ⟨by omega, by omega, hb1l, hb1u, hb2l, by omega, rfl, hsl, hsu⟩]
  rw [thm05_admitted_eval_poly b0 b1 (b2 + 1) 1 streak ⟨hb0l, by omega, hb1l, hb1u, by omega, by omega, rfl, hsl, hsu⟩]
  rw [thm05_admitted_eval_poly b0 b1 b2 1 streak ⟨hb0l, by omega, hb1l, hb1u, hb2l, by omega, rfl, hsl, hsu⟩]
  unfold polyScoreBps
  have h11 : (b0 + 1) * (b2 + 1) = b0 * b2 + b0 + b2 + 1 := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one]; omega
  have h10 : (b0 + 1) * b2 = b0 * b2 + b2 := by rw [Int.add_mul, Int.one_mul]
  have h01 : b0 * (b2 + 1) = b0 * b2 + b0 := by rw [Int.mul_add, Int.mul_one]
  have ha : (b0 + 1) * b1 = b0 * b1 + b1 := by rw [Int.add_mul, Int.one_mul]
  have hb : b1 * (b2 + 1) = b1 * b2 + b1 := by rw [Int.mul_add, Int.mul_one]
  omega

theorem thm16_zombie_reclamation_strict_and_bounded (cap active reaped : Int)
    (_hcap : 1 ≤ cap) (_hact : 0 ≤ active) (_hle : active ≤ cap)
    (hreap_pos : 1 ≤ reaped) (hreap_le : reaped ≤ active) :
    cap - active < cap - (active - reaped) ∧ cap - (active - reaped) ≤ cap := by
  omega

theorem thm17_epoch_fenced_cas_prevents_double_release (cap avail curEpoch tokenEpoch : Int)
    (hbound : avail ≤ cap) (hmismatch : curEpoch ≠ tokenEpoch) :
    (if curEpoch == tokenEpoch then avail + 1 else avail) ≤ cap := by
  have hfalse : (curEpoch == tokenEpoch) = false := beq_false_of_ne hmismatch
  rw [hfalse]
  exact hbound

theorem thm18_cf_sampling_monotone_antitone_in_usage (u1 u2 persistOff : Int)
    (hu : u1 ≤ u2) :
    cfRecommendedSamplingBps u2 persistOff ≤ cfRecommendedSamplingBps u1 persistOff := by
  unfold cfRecommendedSamplingBps cfHardStopMib cfLock80BudgetMib cfHalfBudgetMib
  repeat (first | omega | split)

theorem thm19_cf_sampling_fail_closed_zero (usedMib persistOff : Int)
    (h : persistOff ≠ 1 ∨ usedMib ≥ cfHardStopMib) :
    cfRecommendedSamplingBps usedMib persistOff = 0 := by
  unfold cfRecommendedSamplingBps cfHardStopMib at *
  rcases h with hp | _hu
  · split
    · rfl
    · next hnot =>
      exfalso
      apply hp
      revert hnot; cases decEq persistOff 1 <;> simp [bne]
  · split
    · rfl
    · rfl

theorem thm20_cf_persist_false_zero_bill_and_32gib_below_storage_cliff
    (persistedGb rateMicroUsdPerGb : Int) :
    cfPersistedStorageCostMicroUsd persistedGb rateMicroUsdPerGb 1 = 0 ∧
    7 * 32 < 300 := by
  unfold cfPersistedStorageCostMicroUsd
  constructor
  · rfl
  · omega

end DriftWatch.SadwObsQuota
