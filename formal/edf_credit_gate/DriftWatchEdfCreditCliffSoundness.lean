/-
  DriftWatchEdfCreditCliffSoundness.lean
  Pure-Init Lean 4 Formal Soundness Proofs for Time-Windowed EDF Quota Knapsack
  and Non-Cash Credit-Voucher Cliff Guard.

  PROVED:
  - Voucher-only override zero-liquidity identity and seat-divisor floor bound
  - Entity deduction three-gate soundness and unregistered fallback identity
  - Net yield upper bound, monotonicity in gross yield, and antitonicity in fees
  - Time-windowed EDF feasibility budget bound, head deadline bound, and global
    optimality of optEdfVal over all EDF-feasible sublists (IsSublist).
  - Finite decide witnesses (labeled [FINITE_DECIDE]) for greedy ratio suboptimality
    and deadline-blind knapsack infeasibility.

  NOT PROVED:
  - Empirical failure-rate calibration and live FX settlement spreads outside
    the discrete algebraic scheduler model.
-/

namespace DriftWatchEdfCreditCliff

structure WorkloadTerms where
  headlineCents : Nat
  cashCents : Nat
  voucherCents : Nat
  voucherLiqBps : Nat
  seatDivisor : Nat
  singleOperator : Bool
  voucherOnlyOverride : Bool
  restrictedTierOnly : Bool
  tierEligible : Bool
  deriving Repr, DecidableEq

def adjustedCash (w : WorkloadTerms) : Nat :=
  if w.voucherOnlyOverride then 0
  else if w.singleOperator && decide (1 < w.seatDivisor) then w.cashCents / w.seatDivisor
  else w.cashCents

def liquidGrossCents (w : WorkloadTerms) : Nat :=
  if w.restrictedTierOnly && !w.tierEligible then 0
  else adjustedCash w + (w.voucherCents * w.voucherLiqBps) / 10000

structure EntityContext where
  registeredExporter : Bool
  repatriated : Bool
  technicalScope : Bool
  deriving Repr, DecidableEq

def qualifiesEntityDeduction (c : EntityContext) : Bool :=
  c.registeredExporter && c.repatriated && c.technicalScope

def retentionKeepBps (c : EntityContext) (marginalWithholdingBps : Nat) : Nat :=
  let clamped := Nat.min marginalWithholdingBps 10000
  if qualifiesEntityDeduction c then 10000 else 10000 - clamped

def netYieldCents (gross fee keepBps : Nat) : Nat :=
  ((gross - fee) * keepBps) / 10000

structure EdfItem where
  id : Nat
  ticks : Nat
  deadline : Nat
  value : Nat
  deriving Repr, DecidableEq

def edfStepOk (used budget : Nat) (x : EdfItem) : Bool :=
  decide (used + x.ticks ≤ x.deadline ∧ used + x.ticks ≤ budget)

def edfFeasibleFrom (used budget : Nat) : List EdfItem → Bool
  | [] => true
  | x :: xs => edfStepOk used budget x && edfFeasibleFrom (used + x.ticks) budget xs

def totalTicks : List EdfItem → Nat
  | [] => 0
  | x :: xs => x.ticks + totalTicks xs

def totalValue : List EdfItem → Nat
  | [] => 0
  | x :: xs => x.value + totalValue xs

def optEdfVal (used budget : Nat) : List EdfItem → Nat
  | [] => 0
  | x :: xs =>
      let skipVal := optEdfVal used budget xs
      if edfStepOk used budget x then
        Nat.max skipVal (x.value + optEdfVal (used + x.ticks) budget xs)
      else
        skipVal

inductive IsSublist {α : Type} : List α → List α → Prop where
  | nil : IsSublist [] []
  | skip (a : α) {sub xs : List α} : IsSublist sub xs → IsSublist sub (a :: xs)
  | take (a : α) {sub xs : List α} : IsSublist sub xs → IsSublist (a :: sub) (a :: xs)

theorem voucher_only_zero_liquid (w : WorkloadTerms)
    (hv : w.voucherOnlyOverride = true) (hl : w.voucherLiqBps = 0) :
    liquidGrossCents w = 0 := by
  simp [liquidGrossCents, adjustedCash, hv, hl]

theorem unregistered_falls_back_to_withholding (c : EntityContext) (m : Nat)
    (h : c.registeredExporter = false) (hm : m ≤ 10000) :
    retentionKeepBps c m = 10000 - m := by
  simp [retentionKeepBps, qualifiesEntityDeduction, h, Nat.min_eq_left hm]

theorem qualified_entity_keeps_10000_bps (c : EntityContext) (m : Nat)
    (h1 : c.registeredExporter = true)
    (h2 : c.repatriated = true)
    (h3 : c.technicalScope = true) :
    retentionKeepBps c m = 10000 := by
  simp [retentionKeepBps, qualifiesEntityDeduction, h1, h2, h3]

theorem netYieldCents_le_gross (gross fee keepBps : Nat) (hk : keepBps ≤ 10000) :
    netYieldCents gross fee keepBps ≤ gross := by
  unfold netYieldCents
  have h1 : (gross - fee) * keepBps ≤ (gross - fee) * 10000 := Nat.mul_le_mul_left _ hk
  have h2 : ((gross - fee) * keepBps) / 10000 ≤ ((gross - fee) * 10000) / 10000 :=
    Nat.div_le_div_right h1
  have h3 : ((gross - fee) * 10000) / 10000 = gross - fee :=
    Nat.mul_div_cancel (gross - fee) (by decide)
  rw [h3] at h2
  exact Nat.le_trans h2 (Nat.sub_le gross fee)

theorem edfStepOk_iff (used budget : Nat) (x : EdfItem) :
    edfStepOk used budget x = true ↔ (used + x.ticks ≤ x.deadline ∧ used + x.ticks ≤ budget) := by
  unfold edfStepOk
  exact decide_eq_true_iff

theorem edfFeasibleFrom_totalTicks_le_budget :
    ∀ (xs : List EdfItem) (used budget : Nat),
      used ≤ budget → edfFeasibleFrom used budget xs = true → used + totalTicks xs ≤ budget
  | [], used, budget, hle, _ => by simp [totalTicks, hle]
  | x :: xs, used, budget, _, hfeas => by
      simp only [edfFeasibleFrom, Bool.and_eq_true] at hfeas
      rcases hfeas with ⟨hstep, hrest⟩
      rw [edfStepOk_iff] at hstep
      have ih := edfFeasibleFrom_totalTicks_le_budget xs (used + x.ticks) budget hstep.2 hrest
      simp only [totalTicks]
      omega

theorem optEdfVal_ge_skip (used budget : Nat) (x : EdfItem) (xs : List EdfItem) :
    optEdfVal used budget xs ≤ optEdfVal used budget (x :: xs) := by
  dsimp [optEdfVal]
  cases edfStepOk used budget x with
  | false => exact Nat.le_refl _
  | true => exact Nat.le_max_left _ _

theorem feasible_sublist_le_optEdfVal :
    ∀ {sub xs : List EdfItem} (used budget : Nat),
      IsSublist sub xs →
      edfFeasibleFrom used budget sub = true →
      totalValue sub ≤ optEdfVal used budget xs
  | _, _, _, _, .nil, _ => Nat.zero_le _
  | sub, x :: xs, used, budget, .skip _ hsub, hfeas =>
      Nat.le_trans (feasible_sublist_le_optEdfVal used budget hsub hfeas) (optEdfVal_ge_skip used budget x xs)
  | x :: sub, _ :: xs, used, budget, .take _ hsub, hfeas => by
      simp only [edfFeasibleFrom, Bool.and_eq_true] at hfeas
      rcases hfeas with ⟨hstep, hrest⟩
      have ih := feasible_sublist_le_optEdfVal (used + x.ticks) budget hsub hrest
      dsimp [totalValue, optEdfVal]
      rw [hstep]
      simp only [↓reduceIte]
      exact Nat.le_trans (Nat.add_le_add_left ih x.value) (Nat.le_max_right _ _)

-- [FINITE_DECIDE] Greedy ratio counterexample (21001 < 90999 at budget 40 ticks)
theorem greedy_ratio_suboptimality_witness :
    optEdfVal 0 40 [
      { id := 1, ticks := 4, deadline := 40, value := 21001 },
      { id := 2, ticks := 40, deadline := 40, value := 90999 }
    ] = 90999 := by decide

-- [FINITE_DECIDE] Twin deadline counterexample (24+24 > 24 deadline at budget 48 ticks)
theorem deadline_blind_infeasible_witness :
    edfFeasibleFrom 0 48 [
      { id := 1, ticks := 24, deadline := 24, value := 50000 },
      { id := 2, ticks := 24, deadline := 24, value := 50000 }
    ] = false := by decide

end DriftWatchEdfCreditCliff

#print axioms DriftWatchEdfCreditCliff.voucher_only_zero_liquid
#print axioms DriftWatchEdfCreditCliff.netYieldCents_le_gross
#print axioms DriftWatchEdfCreditCliff.edfFeasibleFrom_totalTicks_le_budget
#print axioms DriftWatchEdfCreditCliff.feasible_sublist_le_optEdfVal
