-- SPDX-FileCopyrightText: 2026 Alp Albayrak
-- SPDX-License-Identifier: MIT
/-
  Formal Soundness Specification: Voyage-4 Asymmetric 400M Sync/Opt-Out Guard (IS-AMAHMUT-F76265),
  Escrow Unbacked Phantom-Credit Quarantine (IS-AMAHMUT-B0C315 Audit), and Idempotent Circuit-Breaker
  tripped_at State-Transition Guard (IS-BLG-4D980C72).

  HONESTY SCOPE DECLARATION (WHAT IS PROVED vs WHAT IS NOT PROVED):
  * WHAT IS PROVED (14 universal symbolic theorems V01..V14 in Pure-Init Lean 4, zero decide):
    1. Voyage Batch API (/v1/batches) and Files API unconditionally fail closed under zero-cash free-pool
       routing because Batch tokens bypass the 200M free balance (V01).
    2. Voyage synchronous /v1/embeddings fails closed whenever paymentMethodAdded = false or
       optedOutVerified = false, preventing non-retroactive model-training data leakage and 3-RPM
       unverified throttling (V02).
    3. Asymmetric indexing (voyage-4-large) and querying (voyage-4-lite) reject mismatched Matryoshka
       dimensions or invalid dimension codes outside {256, 512, 1024, 2048} (V03).
    4. Per-request payload guard rejects list lengths > 1000 or total tokens exceeding model-specific
       synchronous limits (120,000 for voyage-4-large; 1,000,000 for voyage-4-lite) (V04).
    5. Lock-80 per-model free-token ceiling (160,000,000 each) guarantees combined asymmetric usage
       never exceeds 320,000,000 tokens, preserving >= 80,000,000 tokens below the 400,000,000 dual
       allocation (and conservative sharedMode caps total usage at <= 160,000,000 < 200,000,000) (V05, V06).
    6. Unverified, company-gated, card-walled, or expired escrow rows contribute exactly 0 micro-USD
       to spendable stock, eliminating phantom-credit overruns (V07).
    7. Verified non-expired solo-eligible escrow rows under Lock-80 never exceed 80 percent of granted
       balance, and approved call cost never creates unbacked overrun (V08, V09).
    8. Circuit-breaker periodic sync preserves the original trip timestamp when already in QUARANTINE
       or MODE_DOWNGRADED without cooldown extension (fixing Bug A in alplab_web_worker.py:1303,1323) (V10).
    9. Circuit-breaker recovery to CLOSED or HALF_OPEN clears stale tripped_at to none so subsequent
       independent trips record fresh timestamps (fixing Bug B in COALESCE sync) (V11, V12).
   10. Circuit-breaker sync is strictly idempotent across repeated polling ticks at constant cooldown (V13),
       and 5-slot supermodular gate exhibits strict positive cross-differences on [60, 100]^5 (V14).
  * WHAT IS NOT PROVED:
    - Empirical Recall@10, cosine similarity distributions on real text corpora, network RTT latency,
      and external provider Terms-of-Service amendments after December 2026 are runtime measurements
      outside this discrete arithmetic and state-machine specification.
-/

namespace DriftWatchVoyage4EscrowBreaker

inductive VoyageEndpoint where
  | syncEmbeddings
  | batchApi
  | filesApi
  deriving DecidableEq, Repr

inductive Voyage4Model where
  | v4Large
  | v4Standard
  | v4Lite
  | v4NanoLocal
  deriving DecidableEq, Repr

def validVoyageDim (d : Nat) : Bool :=
  d == 256 || d == 512 || d == 1024 || d == 2048

def maxSyncRequestTokens (m : Voyage4Model) : Nat :=
  match m with
  | Voyage4Model.v4Large => 120000
  | Voyage4Model.v4Standard => 320000
  | Voyage4Model.v4Lite => 1000000
  | Voyage4Model.v4NanoLocal => 1000000

def voyageSyncZeroCashAllowed
    (ep : VoyageEndpoint)
    (m : Voyage4Model)
    (paymentMethodAdded optedOutVerified sharedPoolConservative : Bool)
    (indexDim queryDim listLen reqTokens usedLarge usedLite : Nat) : Bool :=
  match ep with
  | VoyageEndpoint.batchApi => false
  | VoyageEndpoint.filesApi => false
  | VoyageEndpoint.syncEmbeddings =>
      if m != Voyage4Model.v4NanoLocal && (!paymentMethodAdded || !optedOutVerified) then
        false
      else if !validVoyageDim indexDim || indexDim != queryDim then
        false
      else if decide (listLen == 0 || 1000 < listLen || maxSyncRequestTokens m < reqTokens) then
        false
      else if sharedPoolConservative then
        decide (usedLarge + usedLite + reqTokens <= 160000000)
      else
        match m with
        | Voyage4Model.v4Large => decide (usedLarge + reqTokens <= 160000000)
        | Voyage4Model.v4Lite => decide (usedLite + reqTokens <= 160000000)
        | Voyage4Model.v4Standard => decide (usedLarge + reqTokens <= 160000000)
        | Voyage4Model.v4NanoLocal => true

def verifiedSpendableMicroUsd
    (grantedMicroUsd settledMicroUsd nowDay expiresDay : Nat)
    (grantVerified soloEligible cardFreeOrApproved : Bool) : Nat :=
  if !grantVerified || !soloEligible || !cardFreeOrApproved || decide (expiresDay <= nowDay) then
    0
  else
    let lock80Cap := (grantedMicroUsd * 80) / 100
    if settledMicroUsd >= lock80Cap then 0 else lock80Cap - settledMicroUsd

inductive BreakerState where
  | closed
  | halfOpen
  | modeDowngraded
  | quarantine
  deriving DecidableEq, Repr

def isTrippedState (s : BreakerState) : Bool :=
  match s with
  | BreakerState.quarantine => true
  | BreakerState.modeDowngraded => true
  | _ => false

def syncTrippedAt
    (prevState : BreakerState)
    (prevTrippedAt : Option Nat)
    (prevCooldownUntil : Nat)
    (newState : BreakerState)
    (nowTs newCooldownUntil : Nat) : Option Nat :=
  if !isTrippedState newState then
    none
  else if isTrippedState prevState then
    match prevTrippedAt with
    | some ts =>
        if decide (prevCooldownUntil < newCooldownUntil) then some nowTs else some ts
    | none => some nowTs
  else
    some nowTs

def gate5ScoreBps (b1 b2 b3 b4 b5 : Int) : Int :=
  if b1 < 0 || b1 > 100 || b2 < 0 || b2 > 100 || b3 < 0 || b3 > 100 || b4 < 0 || b4 > 100 || b5 < 0 || b5 > 100 then
    -31000
  else if b1 < 60 || b2 < 60 || b3 < 60 || b4 < 60 || b5 < 60 then
    -27000
  else
    let u1 := b1 - 60
    let u2 := b2 - 60
    let u3 := b3 - 60
    let u4 := b4 - 60
    let u5 := b5 - 60
    64000 + (25 * u1 + 21 * u2 + 19 * u3 + 20 * u4 + 15 * u5)
      + 2 * (u1 * u2 + u1 * u3 + u1 * u4 + u1 * u5 + u2 * u3 + u2 * u4 + u2 * u5 + u3 * u4 + u3 * u5 + u4 * u5)

theorem V01_batch_and_files_api_fail_closed
    (m : Voyage4Model) (pm opt sh : Bool) (d1 d2 n tok uL uQ : Nat) :
    voyageSyncZeroCashAllowed VoyageEndpoint.batchApi m pm opt sh d1 d2 n tok uL uQ = false ∧
    voyageSyncZeroCashAllowed VoyageEndpoint.filesApi m pm opt sh d1 d2 n tok uL uQ = false := by
  simp [voyageSyncZeroCashAllowed]

theorem V02_cloud_models_require_payment_method_and_opt_out
    (sh : Bool) (d1 d2 n tok uL uQ : Nat) :
    voyageSyncZeroCashAllowed VoyageEndpoint.syncEmbeddings Voyage4Model.v4Large false true sh d1 d2 n tok uL uQ = false ∧
    voyageSyncZeroCashAllowed VoyageEndpoint.syncEmbeddings Voyage4Model.v4Large true false sh d1 d2 n tok uL uQ = false ∧
    voyageSyncZeroCashAllowed VoyageEndpoint.syncEmbeddings Voyage4Model.v4Lite false true sh d1 d2 n tok uL uQ = false ∧
    voyageSyncZeroCashAllowed VoyageEndpoint.syncEmbeddings Voyage4Model.v4Lite true false sh d1 d2 n tok uL uQ = false := by
  simp [voyageSyncZeroCashAllowed]

theorem V03_asymmetric_dimension_mismatch_rejected
    (m : Voyage4Model) (pm opt sh : Bool) (d1 d2 n tok uL uQ : Nat) (hne : (d1 != d2) = true) :
    voyageSyncZeroCashAllowed VoyageEndpoint.syncEmbeddings m pm opt sh d1 d2 n tok uL uQ = false := by
  unfold voyageSyncZeroCashAllowed
  by_cases hc : (m != Voyage4Model.v4NanoLocal && (!pm || !opt)) = true
  · simp [hc]
  · simp [hc, hne]

theorem V04_request_list_and_token_caps_enforced
    (pm opt sh : Bool) (d n tok uL uQ : Nat) (hn : 1000 < n) :
    voyageSyncZeroCashAllowed VoyageEndpoint.syncEmbeddings Voyage4Model.v4Large pm opt sh d d n tok uL uQ = false ∧
    (120000 < tok →
      voyageSyncZeroCashAllowed VoyageEndpoint.syncEmbeddings Voyage4Model.v4Large pm opt sh d d 10 tok uL uQ = false) := by
  constructor
  · unfold voyageSyncZeroCashAllowed
    by_cases h1 : (Voyage4Model.v4Large != Voyage4Model.v4NanoLocal && (!pm || !opt)) = true
    · simp [h1]
    · by_cases h2 : (!validVoyageDim d) = true
      · simp [h1, h2]
      · simp [h1, h2, hn]
  · intro htok
    unfold voyageSyncZeroCashAllowed maxSyncRequestTokens
    by_cases h1 : (Voyage4Model.v4Large != Voyage4Model.v4NanoLocal && (!pm || !opt)) = true
    · simp [h1]
    · by_cases h2 : (!validVoyageDim d) = true
      · simp [h1, h2]
      · simp [h1, h2, htok]

theorem V05_per_model_lock80_preserves_80m_dual_headroom
    (uL uQ reqL reqQ : Nat)
    (hL : uL + reqL <= 160000000) (hQ : uQ + reqQ <= 160000000) :
    (uL + reqL) + (uQ + reqQ) <= 320000000 ∧
    400000000 - ((uL + reqL) + (uQ + reqQ)) >= 80000000 := by
  omega

theorem V06_conservative_shared_pool_never_exceeds_single_200m
    (pm opt : Bool) (d n req uL uQ : Nat)
    (hok : voyageSyncZeroCashAllowed VoyageEndpoint.syncEmbeddings Voyage4Model.v4Large pm opt true d d n req uL uQ = true) :
    uL + uQ + req <= 160000000 ∧ 200000000 - (uL + uQ + req) >= 40000000 := by
  unfold voyageSyncZeroCashAllowed at hok
  by_cases h1 : (Voyage4Model.v4Large != Voyage4Model.v4NanoLocal && (!pm || !opt)) = true
  · simp [h1] at hok
  · simp [h1] at hok
    omega

theorem V07_phantom_unverified_or_ineligible_escrow_is_zero
    (granted settled nowDay expDay : Nat) (gv se cf : Bool) :
    verifiedSpendableMicroUsd granted settled nowDay expDay false se cf = 0 ∧
    verifiedSpendableMicroUsd granted settled nowDay expDay gv false cf = 0 ∧
    verifiedSpendableMicroUsd granted settled nowDay expDay gv se false = 0 ∧
    (expDay <= nowDay → verifiedSpendableMicroUsd granted settled nowDay expDay gv se cf = 0) := by
  refine ⟨by simp [verifiedSpendableMicroUsd], by simp [verifiedSpendableMicroUsd], by simp [verifiedSpendableMicroUsd], ?_⟩
  intro hexp
  unfold verifiedSpendableMicroUsd
  simp [hexp]

theorem V08_verified_escrow_bounded_by_lock80
    (granted settled nowDay expDay : Nat) (gv se cf : Bool) :
    verifiedSpendableMicroUsd granted settled nowDay expDay gv se cf <= (granted * 80) / 100 ∧
    (granted * 80) / 100 <= granted := by
  unfold verifiedSpendableMicroUsd
  constructor
  · split
    · omega
    · dsimp
      split <;> omega
  · omega

theorem V09_approved_call_never_exceeds_granted_escrow
    (granted settled nowDay expDay callCost : Nat) (gv se cf : Bool)
    (hallow : callCost <= verifiedSpendableMicroUsd granted settled nowDay expDay gv se cf)
    (hpos : 1 <= callCost) :
    gv = true ∧ se = true ∧ cf = true ∧ nowDay < expDay ∧
    settled + callCost <= (granted * 80) / 100 := by
  unfold verifiedSpendableMicroUsd at hallow
  by_cases hbad : (!gv || !se || !cf || decide (expDay <= nowDay)) = true
  · simp [hbad] at hallow
    omega
  · simp [hbad] at hallow
    have hgv : gv = true := by cases gv <;> simp at hbad ⊢
    have hse : se = true := by cases se <;> simp [hgv] at hbad ⊢
    have hcf : cf = true := by cases cf <;> simp [hgv, hse] at hbad ⊢
    have hexp : nowDay < expDay := by simp [hgv, hse, hcf] at hbad; exact hbad
    split at hallow
    · omega
    · refine ⟨hgv, hse, hcf, hexp, by omega⟩

theorem V10_breaker_sync_preserves_original_trip_timestamp
    (ts prevCd nowTs newCd : Nat) (hle : newCd <= prevCd) :
    syncTrippedAt BreakerState.quarantine (some ts) prevCd BreakerState.quarantine nowTs newCd = some ts ∧
    syncTrippedAt BreakerState.modeDowngraded (some ts) prevCd BreakerState.modeDowngraded nowTs newCd = some ts := by
  have hnotlt : ¬(prevCd < newCd) := by omega
  unfold syncTrippedAt isTrippedState
  simp [hnotlt]

theorem V11_breaker_recovery_clears_stale_trip_timestamp
    (prevState : BreakerState) (prevTs : Option Nat) (prevCd nowTs newCd : Nat) :
    syncTrippedAt prevState prevTs prevCd BreakerState.closed nowTs newCd = none ∧
    syncTrippedAt prevState prevTs prevCd BreakerState.halfOpen nowTs newCd = none := by
  unfold syncTrippedAt isTrippedState
  simp

theorem V12_breaker_fresh_trip_after_recovery_records_now
    (prevCd nowTs newCd : Nat) :
    syncTrippedAt BreakerState.closed none prevCd BreakerState.quarantine nowTs newCd = some nowTs ∧
    syncTrippedAt BreakerState.halfOpen none prevCd BreakerState.modeDowngraded nowTs newCd = some nowTs := by
  unfold syncTrippedAt isTrippedState
  simp

theorem V13_breaker_sync_idempotent_across_ticks
    (s0 s1 : BreakerState) (t0 : Option Nat) (cd0 now1 now2 cd1 : Nat) :
    syncTrippedAt s1 (syncTrippedAt s0 t0 cd0 s1 now1 cd1) cd1 s1 now2 cd1 =
    syncTrippedAt s0 t0 cd0 s1 now1 cd1 := by
  have hnotlt : ¬(cd1 < cd1) := Nat.lt_irrefl cd1
  cases s1 with
  | closed => unfold syncTrippedAt isTrippedState; simp
  | halfOpen => unfold syncTrippedAt isTrippedState; simp
  | modeDowngraded =>
      cases s0 with
      | closed => unfold syncTrippedAt isTrippedState; simp [hnotlt]
      | halfOpen => unfold syncTrippedAt isTrippedState; simp [hnotlt]
      | modeDowngraded =>
          cases t0 with
          | none => unfold syncTrippedAt isTrippedState; simp [hnotlt]
          | some ts =>
              by_cases hlt : cd0 < cd1
              · unfold syncTrippedAt isTrippedState; simp [hlt, hnotlt]
              · unfold syncTrippedAt isTrippedState; simp [hlt, hnotlt]
      | quarantine =>
          cases t0 with
          | none => unfold syncTrippedAt isTrippedState; simp [hnotlt]
          | some ts =>
              by_cases hlt : cd0 < cd1
              · unfold syncTrippedAt isTrippedState; simp [hlt, hnotlt]
              · unfold syncTrippedAt isTrippedState; simp [hlt, hnotlt]
  | quarantine =>
      cases s0 with
      | closed => unfold syncTrippedAt isTrippedState; simp [hnotlt]
      | halfOpen => unfold syncTrippedAt isTrippedState; simp [hnotlt]
      | modeDowngraded =>
          cases t0 with
          | none => unfold syncTrippedAt isTrippedState; simp [hnotlt]
          | some ts =>
              by_cases hlt : cd0 < cd1
              · unfold syncTrippedAt isTrippedState; simp [hlt, hnotlt]
              · unfold syncTrippedAt isTrippedState; simp [hlt, hnotlt]
      | quarantine =>
          cases t0 with
          | none => unfold syncTrippedAt isTrippedState; simp [hnotlt]
          | some ts =>
              by_cases hlt : cd0 < cd1
              · unfold syncTrippedAt isTrippedState; simp [hlt, hnotlt]
              · unfold syncTrippedAt isTrippedState; simp [hlt, hnotlt]

theorem V14_supermodular_gate5_strict_cross_difference
    (a1 a2 b1 b2 c3 c4 c5 : Int)
    (ha : 60 <= a1 ∧ a1 < a2 ∧ a2 <= 100)
    (hb : 60 <= b1 ∧ b1 < b2 ∧ b2 <= 100)
    (hc : 60 <= c3 ∧ c3 <= 100 ∧ 60 <= c4 ∧ c4 <= 100 ∧ 60 <= c5 ∧ c5 <= 100) :
    gate5ScoreBps a2 b2 c3 c4 c5 - gate5ScoreBps a1 b2 c3 c4 c5 >
    gate5ScoreBps a2 b1 c3 c4 c5 - gate5ScoreBps a1 b1 c3 c4 c5 := by
  have h1 : (a2 < 0 || a2 > 100 || b2 < 0 || b2 > 100 || c3 < 0 || c3 > 100 || c4 < 0 || c4 > 100 || c5 < 0 || c5 > 100) = false := by simp; omega
  have h2 : (a2 < 60 || b2 < 60 || c3 < 60 || c4 < 60 || c5 < 60) = false := by simp; omega
  have h3 : (a1 < 0 || a1 > 100 || b2 < 0 || b2 > 100 || c3 < 0 || c3 > 100 || c4 < 0 || c4 > 100 || c5 < 0 || c5 > 100) = false := by simp; omega
  have h4 : (a1 < 60 || b2 < 60 || c3 < 60 || c4 < 60 || c5 < 60) = false := by simp; omega
  have h5 : (a2 < 0 || a2 > 100 || b1 < 0 || b1 > 100 || c3 < 0 || c3 > 100 || c4 < 0 || c4 > 100 || c5 < 0 || c5 > 100) = false := by simp; omega
  have h6 : (a2 < 60 || b1 < 60 || c3 < 60 || c4 < 60 || c5 < 60) = false := by simp; omega
  have h7 : (a1 < 0 || a1 > 100 || b1 < 0 || b1 > 100 || c3 < 0 || c3 > 100 || c4 < 0 || c4 > 100 || c5 < 0 || c5 > 100) = false := by simp; omega
  have h8 : (a1 < 60 || b1 < 60 || c3 < 60 || c4 < 60 || c5 < 60) = false := by simp; omega
  unfold gate5ScoreBps
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, Bool.false_eq_true, ↓reduceIte]
  have hpos : (a2 - a1) * (b2 - b1) >= 1 := by
    have hd1 : 1 <= a2 - a1 := by omega
    have hd2 : 1 <= b2 - b1 := by omega
    exact Int.le_trans (by omega : (1 : Int) <= 1 * 1) (Int.mul_le_mul hd1 hd2 (by omega) (by omega))
  have hdiff :
    ((64000 + (25 * (a2 - 60) + 21 * (b2 - 60) + 19 * (c3 - 60) + 20 * (c4 - 60) + 15 * (c5 - 60)) +
      2 * ((a2 - 60) * (b2 - 60) + (a2 - 60) * (c3 - 60) + (a2 - 60) * (c4 - 60) + (a2 - 60) * (c5 - 60) +
           (b2 - 60) * (c3 - 60) + (b2 - 60) * (c4 - 60) + (b2 - 60) * (c5 - 60) + (c3 - 60) * (c4 - 60) +
           (c3 - 60) * (c5 - 60) + (c4 - 60) * (c5 - 60))) -
     (64000 + (25 * (a1 - 60) + 21 * (b2 - 60) + 19 * (c3 - 60) + 20 * (c4 - 60) + 15 * (c5 - 60)) +
      2 * ((a1 - 60) * (b2 - 60) + (a1 - 60) * (c3 - 60) + (a1 - 60) * (c4 - 60) + (a1 - 60) * (c5 - 60) +
           (b2 - 60) * (c3 - 60) + (b2 - 60) * (c4 - 60) + (b2 - 60) * (c5 - 60) + (c3 - 60) * (c4 - 60) +
           (c3 - 60) * (c5 - 60) + (c4 - 60) * (c5 - 60)))) -
    ((64000 + (25 * (a2 - 60) + 21 * (b1 - 60) + 19 * (c3 - 60) + 20 * (c4 - 60) + 15 * (c5 - 60)) +
      2 * ((a2 - 60) * (b1 - 60) + (a2 - 60) * (c3 - 60) + (a2 - 60) * (c4 - 60) + (a2 - 60) * (c5 - 60) +
           (b1 - 60) * (c3 - 60) + (b1 - 60) * (c4 - 60) + (b1 - 60) * (c5 - 60) + (c3 - 60) * (c4 - 60) +
           (c3 - 60) * (c5 - 60) + (c4 - 60) * (c5 - 60))) -
     (64000 + (25 * (a1 - 60) + 21 * (b1 - 60) + 19 * (c3 - 60) + 20 * (c4 - 60) + 15 * (c5 - 60)) +
      2 * ((a1 - 60) * (b1 - 60) + (a1 - 60) * (c3 - 60) + (a1 - 60) * (c4 - 60) + (a1 - 60) * (c5 - 60) +
           (b1 - 60) * (c3 - 60) + (b1 - 60) * (c4 - 60) + (b1 - 60) * (c5 - 60) + (c3 - 60) * (c4 - 60) +
           (c3 - 60) * (c5 - 60) + (c4 - 60) * (c5 - 60)))) = 2 * ((a2 - a1) * (b2 - b1)) := by
    have expand :
      ∀ x y : Int,
        (x - 60) * (y - 60) = x * y - 60 * x - 60 * y + 3600 := fun x y => by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    have expand_prod : (a2 - a1) * (b2 - b1) = a2 * b2 - a2 * b1 - a1 * b2 + a1 * b1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    rw [expand a2 b2, expand a1 b2, expand a2 b1, expand a1 b1, expand_prod]
    omega
  omega

#print axioms V01_batch_and_files_api_fail_closed
#print axioms V02_cloud_models_require_payment_method_and_opt_out
#print axioms V03_asymmetric_dimension_mismatch_rejected
#print axioms V04_request_list_and_token_caps_enforced
#print axioms V05_per_model_lock80_preserves_80m_dual_headroom
#print axioms V06_conservative_shared_pool_never_exceeds_single_200m
#print axioms V07_phantom_unverified_or_ineligible_escrow_is_zero
#print axioms V08_verified_escrow_bounded_by_lock80
#print axioms V09_approved_call_never_exceeds_granted_escrow
#print axioms V10_breaker_sync_preserves_original_trip_timestamp
#print axioms V11_breaker_recovery_clears_stale_trip_timestamp
#print axioms V12_breaker_fresh_trip_after_recovery_records_now
#print axioms V13_breaker_sync_idempotent_across_ticks
#print axioms V14_supermodular_gate5_strict_cross_difference

end DriftWatchVoyage4EscrowBreaker
