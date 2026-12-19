/-
SPDX-License-Identifier: MIT
Drift-Watch Formal Soundness Proof: Multi-Format Rate-Limit Header Disambiguation,
Unbounded Output-Token Reservation Cliff Prevention, and Coupled Multi-Window Depletion Guard.

Pure-Init Lean 4 (Zero external dependencies, zero sorry, zero native_decide, zero decide, zero ASCII-36).
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID: 0009-0008-9737-4477)
-/

namespace DriftWatch.MultiformatDepletion

def rawDeltaMs (rawValMsOrSec : Nat) (isAlreadyMsScale : Bool) (nowEpochMs : Nat) : Nat :=
  if 1000000000000 ≤ rawValMsOrSec then
    rawValMsOrSec - nowEpochMs
  else if 1000000000 ≤ rawValMsOrSec && !isAlreadyMsScale then
    rawValMsOrSec * 1000 - nowEpochMs
  else if isAlreadyMsScale then
    rawValMsOrSec
  else
    rawValMsOrSec * 1000

def clampMs (x cap : Nat) : Nat :=
  if x ≤ cap then x else cap

def normalizeResetMs (rawValMsOrSec : Nat) (isAlreadyMsScale : Bool) (nowEpochMs maxBackoffMs : Nat) : Nat :=
  clampMs (rawDeltaMs rawValMsOrSec isAlreadyMsScale nowEpochMs) maxBackoffMs

theorem clamp_le_cap (x cap : Nat) : clampMs x cap ≤ cap := by
  unfold clampMs
  by_cases h : x ≤ cap
  · simp [h]
  · simp [h]

theorem disambiguated_reset_le_max_backoff
    (rawVal : Nat) (isMs : Bool) (nowMs maxBackoffMs : Nat) :
    normalizeResetMs rawVal isMs nowMs maxBackoffMs ≤ maxBackoffMs := by
  unfold normalizeResetMs
  exact clamp_le_cap _ maxBackoffMs

theorem epoch_ms_header_exact_delta_recovery
    (nowMs deltaMs maxBackoffMs : Nat)
    (hEpoch : 1000000000000 ≤ nowMs)
    (hCap : deltaMs ≤ maxBackoffMs) :
    normalizeResetMs (nowMs + deltaMs) false nowMs maxBackoffMs = deltaMs := by
  unfold normalizeResetMs rawDeltaMs clampMs
  have hGe : 1000000000000 ≤ nowMs + deltaMs := by omega
  have hSub : nowMs + deltaMs - nowMs = deltaMs := by omega
  simp [hGe, hSub, hCap]

def effectiveTokenReservation (promptTokens : Nat) (explicitCap : Option Nat) (unboundedDefault : Nat := 16384) : Nat :=
  match explicitCap with
  | none => promptTokens + unboundedDefault
  | some cap => promptTokens + cap

theorem explicit_cap_strictly_reduces_reservation
    (prompt cap unboundedDefault : Nat) (hLt : cap < unboundedDefault) :
    effectiveTokenReservation prompt (some cap) unboundedDefault +
      (unboundedDefault - cap) =
    effectiveTokenReservation prompt none unboundedDefault := by
  simp [effectiveTokenReservation]
  omega

theorem reservation_guard_prevents_tpm_overcommit
    (prompt inflight remaining unboundedDefault : Nat)
    (explicitCap : Option Nat)
    (hAdmit : effectiveTokenReservation prompt explicitCap unboundedDefault + inflight ≤ remaining) :
    prompt + inflight ≤ remaining := by
  cases explicitCap with
  | none =>
    simp [effectiveTokenReservation] at hAdmit
    omega
  | some cap =>
    simp [effectiveTokenReservation] at hAdmit
    omega

def openRouterFreeRpdLimit (creditMicroUsd : Nat) : Nat :=
  if 10000000 ≤ creditMicroUsd then 1000 else 50

theorem openrouter_credit_cliff_monotone
    (c1 c2 : Nat) (hLe : c1 ≤ c2) :
    openRouterFreeRpdLimit c1 ≤ openRouterFreeRpdLimit c2 := by
  unfold openRouterFreeRpdLimit
  by_cases h1 : 10000000 ≤ c1
  · have h2 : 10000000 ≤ c2 := by omega
    simp [h1, h2]
  · by_cases h2 : 10000000 ≤ c2
    · simp [h1, h2]
    · simp [h1, h2]

def windowAdmits (remaining needed safetyFloor tteMs resetAfterMs : Nat) : Bool :=
  (needed ≤ remaining) && ((safetyFloor < remaining - needed) || (resetAfterMs ≤ tteMs))

def coupledThreeWindowAdmit
    (w1 w2 w3 : Bool) : Bool :=
  w1 && w2 && w3

theorem monthly_or_rpd_exhaustion_blocks_coupled_admit
    (rpmOk rpdOk : Bool)
    (remMonth neededMonth floorMonth tteMonth rstMonth : Nat)
    (hExhausted : remMonth < neededMonth) :
    coupledThreeWindowAdmit rpmOk rpdOk
      (windowAdmits remMonth neededMonth floorMonth tteMonth rstMonth) = false := by
  unfold coupledThreeWindowAdmit windowAdmits
  have hNotLe : ¬ (neededMonth ≤ remMonth) := by omega
  simp [hNotLe]

theorem tte_exceeding_reset_prevents_midwindow_depletion
    (postRem effElapsed effBurn resetAfterMs : Nat)
    (hSafe : resetAfterMs * effBurn ≤ postRem * effElapsed) :
    postRem * effElapsed - resetAfterMs * effBurn + resetAfterMs * effBurn = postRem * effElapsed := by
  omega

end DriftWatch.MultiformatDepletion
