-- SPDX-FileCopyrightText: 2026 Alp Albayrak
-- SPDX-License-Identifier: MIT
set_option autoImplicit false

/-
  DriftWatchTobitEbLitellmDec05Soundness.lean
  22 Pure-Init Lean 4 theorems (20 universal + 2 concrete rfl: teg12, teg18; 0 sorry, 0 decide).
  Includes EYLEM-95146 (STRAT-0A93C6FB38) teg19..teg22 closures with parametric ceilDivNat_pos
  eliminating C++ kernel unary whnf OOM on denominator 1000000000.
-/


namespace DriftWatchTobitEbLitellmDec05Soundness

theorem bleFalseOfGt {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hble : Nat.ble a b
  · rfl
  · have hle : a ≤ b := Nat.ble_eq.mp hble
    omega

def ceilDivNat (num den : Nat) : Nat :=
  if den = 0 then 0 else (num + den - 1) / den

def resolveGeminiCacheTtlSec
    (explicitTtlSec : Nat)
    (explicitInvalid hasTimestamps : Bool)
    (createSec expireSec defaultTtlSec : Nat) : Nat :=
  if explicitInvalid then
    0
  else if explicitTtlSec > 0 then
    explicitTtlSec
  else if hasTimestamps then
    if expireSec > createSec then expireSec - createSec else 0
  else
    defaultTtlSec

def geminiCachedWorkflowMicroUsd
    (createMicro storageMicro readMicro : Nat) : Nat :=
  createMicro + storageMicro + readMicro

theorem teg01_rfc3339_expire_delta_recovers_positive_ttl
    (createSec expireSec defaultTtlSec : Nat)
    (hExp : expireSec > createSec) :
    resolveGeminiCacheTtlSec 0 false true createSec expireSec defaultTtlSec =
      expireSec - createSec ∧
    resolveGeminiCacheTtlSec 0 false true createSec expireSec defaultTtlSec > 0 := by
  unfold resolveGeminiCacheTtlSec
  simp [hExp]
  omega

theorem teg02_missing_ttl_and_timestamps_uses_default_3600
    (createSec expireSec : Nat) :
    resolveGeminiCacheTtlSec 0 false false createSec expireSec 3600 = 3600 := by
  unfold resolveGeminiCacheTtlSec
  simp

theorem teg03_gemini_cached_spend_strictly_exceeds_censored
    (createMicro storageMicro readMicro : Nat)
    (hPos : createMicro + storageMicro ≥ 1) :
    geminiCachedWorkflowMicroUsd createMicro storageMicro readMicro > readMicro ∧
    geminiCachedWorkflowMicroUsd createMicro storageMicro readMicro - readMicro =
      createMicro + storageMicro := by
  unfold geminiCachedWorkflowMicroUsd
  omega

def inUtcWindowSecPure (startSec endSec curSec : Nat) : Bool :=
  if curSec ≥ 86400 ∨ endSec > 86400 ∨ startSec ≥ 86400 ∨ startSec = endSec then
    false
  else if startSec < endSec then
    Nat.ble startSec curSec && Nat.ble (curSec + 1) endSec
  else
    Nat.ble startSec curSec || Nat.ble (curSec + 1) endSec

theorem teg04_equal_endpoints_fail_closed
    (s curSec : Nat) :
    inUtcWindowSecPure s s curSec = false := by
  unfold inUtcWindowSecPure
  simp

theorem teg05_iso_2400_window_admits_evening_seconds
    (curSec : Nat)
    (hLo : 59400 ≤ curSec)
    (hHi : curSec < 86400) :
    inUtcWindowSecPure 59400 86400 curSec = true := by
  unfold inUtcWindowSecPure
  have hOrd : (59400 : Nat) < 86400 := by omega
  have h1 : Nat.ble 59400 curSec = true := Nat.ble_eq.mpr hLo
  have h2 : Nat.ble (curSec + 1) 86400 = true := Nat.ble_eq.mpr (by omega)
  simp [hOrd, h1, h2]
  omega

theorem teg06_subminute_pre_start_rejected
    (startSec endSec curSec : Nat)
    (hOrder : startSec < endSec)
    (hBefore : curSec < startSec) :
    inUtcWindowSecPure startSec endSec curSec = false := by
  unfold inUtcWindowSecPure
  by_cases hBad : curSec ≥ 86400 ∨ endSec > 86400 ∨ startSec ≥ 86400 ∨ startSec = endSec
  · simp [hBad]
  · have hNotLo : Nat.ble startSec curSec = false := bleFalseOfGt hBefore
    simp [hBad, hOrder, hNotLo]

def resolveEffectiveProvider (explicitProv prefixProv : Nat) : Option Nat :=
  if prefixProv = 0 then
    if explicitProv = 0 then none else some explicitProv
  else if explicitProv = 0 ∨ prefixProv = explicitProv then
    some prefixProv
  else
    none

def lookupScopedCatalogRate
    (explicitProv prefixProv modelId entryProv entryModel : Nat)
    (entryRate : Int) : Option Nat :=
  if entryRate < 0 then
    none
  else
    match resolveEffectiveProvider explicitProv prefixProv with
    | none => none
    | some effProv =>
      if effProv = entryProv ∧ modelId = entryModel then
        some entryRate.toNat
      else
        none

theorem teg07_cross_provider_rate_leak_blocked
    (explicitProv modelId entryProv : Nat)
    (entryRate : Int)
    (hPos : explicitProv > 0)
    (hDiff : explicitProv ≠ entryProv) :
    lookupScopedCatalogRate explicitProv 0 modelId entryProv modelId entryRate = none := by
  unfold lookupScopedCatalogRate resolveEffectiveProvider
  have hExpNe : explicitProv ≠ 0 := by omega
  by_cases hNeg : entryRate < 0 <;> simp [hNeg, hExpNe, hDiff]

theorem teg08_prefix_inference_and_conflict_guard
    (prefixProv conflictProv : Nat)
    (hPre : prefixProv > 0)
    (hConfPos : conflictProv > 0)
    (hNe : prefixProv ≠ conflictProv) :
    resolveEffectiveProvider 0 prefixProv = some prefixProv ∧
    resolveEffectiveProvider conflictProv prefixProv = none := by
  unfold resolveEffectiveProvider
  have hPreNe : prefixProv ≠ 0 := by omega
  have hConfNe : conflictProv ≠ 0 := by omega
  simp [hPreNe, hConfNe, hNe]

theorem teg09_negative_catalog_rate_rejected
    (explicitProv prefixProv modelId entryProv entryModel : Nat)
    (entryRate : Int)
    (hNeg : entryRate < 0) :
    lookupScopedCatalogRate explicitProv prefixProv modelId entryProv entryModel entryRate = none := by
  unfold lookupScopedCatalogRate
  simp [hNeg]

def clampRouterChars (rawChars maxChars : Nat) : Nat :=
  if rawChars ≤ maxChars then rawChars else maxChars

theorem teg10_router_clamp_bounded_and_exact
    (rawChars maxChars : Nat) :
    clampRouterChars rawChars maxChars ≤ maxChars ∧
    (rawChars ≤ maxChars → clampRouterChars rawChars maxChars = rawChars) := by
  unfold clampRouterChars
  by_cases hLe : rawChars ≤ maxChars <;> simp [hLe] <;> omega

theorem teg11_router_clamped_tokens_within_ubatch
    (rawChars maxChars ubatchTokens : Nat)
    (hFit : (maxChars + 2) / 3 ≤ ubatchTokens) :
    ceilDivNat (clampRouterChars rawChars maxChars) 3 ≤ ubatchTokens := by
  have hLe : clampRouterChars rawChars maxChars ≤ maxChars := (teg10_router_clamp_bounded_and_exact rawChars maxChars).1
  unfold ceilDivNat
  simp
  omega

def admitVertexSessionId (nonEmpty isString hasEphemeralPrefix collidesWithTrace : Bool) : Bool :=
  nonEmpty && isString && (!hasEphemeralPrefix) && (!collidesWithTrace)

theorem teg12_caller_conversation_uuid_admitted :
    admitVertexSessionId true true false false = true := by
  rfl

theorem teg13_ephemeral_prefix_or_trace_collision_blocked
    (nonEmpty isString hasPre colTrace : Bool)
    (hBad : hasPre = true ∨ colTrace = true) :
    admitVertexSessionId nonEmpty isString hasPre colTrace = false := by
  unfold admitVertexSessionId
  rcases hBad with rfl | rfl <;> simp

theorem teg14_non_string_session_payload_blocked
    (nonEmpty hasPre colTrace : Bool) :
    admitVertexSessionId nonEmpty false hasPre colTrace = false := by
  unfold admitVertexSessionId
  simp

def openAlexSubquantumRoute (remainingMicroUsd : Nat) (isSingleton : Bool) : Bool :=
  if isSingleton then true else Nat.ble 1000 remainingMicroUsd

theorem teg15_openalex_subquantum_deadzone_dichotomy
    (rem : Nat)
    (hDead : rem < 1000) :
    openAlexSubquantumRoute rem false = false ∧
    openAlexSubquantumRoute rem true = true := by
  unfold openAlexSubquantumRoute
  have hBle : Nat.ble 1000 rem = false := bleFalseOfGt hDead
  simp [hBle]

def verifyAnchorSubfieldAndDoi (hasExpectedSubfield doiMatches : Bool) : Bool :=
  hasExpectedSubfield && doiMatches

theorem teg16_anchor_subfield_and_doi_iff
    (hasSub doiOk : Bool) :
    verifyAnchorSubfieldAndDoi hasSub doiOk = true ↔ (hasSub = true ∧ doiOk = true) := by
  unfold verifyAnchorSubfieldAndDoi
  cases hasSub <;> cases doiOk <;> simp

def b2n (b : Bool) : Nat := if b then 1 else 0

theorem b2n_le_one (b : Bool) : b2n b ≤ 1 := by
  cases b <;> simp [b2n]

theorem b2n_eq_one_iff (b : Bool) : b2n b = 1 ↔ b = true := by
  cases b <;> simp [b2n]

def tobitEbGate6ValidBps (g1 g2 g3 g4 g5 g6 : Bool) : Int :=
  let s : Nat := b2n g1 + b2n g2 + b2n g3 + b2n g4 + b2n g5 + b2n g6
  if s = 6 then 10000 else Int.ofNat ((9200 * s) / 6)

def tobitEbGate6CheckedBps (validTypes : Bool) (g1 g2 g3 g4 g5 g6 : Bool) : Int :=
  if validTypes then tobitEbGate6ValidBps g1 g2 g3 g4 g5 g6 else -35000

theorem teg17_gate6_bounds_all_true_iff_and_fail_closed
    (g1 g2 g3 g4 g5 g6 : Bool) :
    0 ≤ tobitEbGate6CheckedBps true g1 g2 g3 g4 g5 g6 ∧
    tobitEbGate6CheckedBps true g1 g2 g3 g4 g5 g6 ≤ 10000 ∧
    (tobitEbGate6CheckedBps true g1 g2 g3 g4 g5 g6 = 10000 ↔
      (g1 = true ∧ g2 = true ∧ g3 = true ∧ g4 = true ∧ g5 = true ∧ g6 = true)) ∧
    tobitEbGate6CheckedBps false g1 g2 g3 g4 g5 g6 = -35000 := by
  have h1 : b2n g1 ≤ 1 := b2n_le_one g1
  have h2 : b2n g2 ≤ 1 := b2n_le_one g2
  have h3 : b2n g3 ≤ 1 := b2n_le_one g3
  have h4 : b2n g4 ≤ 1 := b2n_le_one g4
  have h5 : b2n g5 ≤ 1 := b2n_le_one g5
  have h6 : b2n g6 ≤ 1 := b2n_le_one g6
  refine ⟨?_, ?_, ?_, rfl⟩
  · unfold tobitEbGate6CheckedBps tobitEbGate6ValidBps
    by_cases hAll : b2n g1 + b2n g2 + b2n g3 + b2n g4 + b2n g5 + b2n g6 = 6
    · simp [hAll]
    · simp [hAll]; omega
  · unfold tobitEbGate6CheckedBps tobitEbGate6ValidBps
    by_cases hAll : b2n g1 + b2n g2 + b2n g3 + b2n g4 + b2n g5 + b2n g6 = 6
    · simp [hAll]
    · simp [hAll]; omega
  · unfold tobitEbGate6CheckedBps tobitEbGate6ValidBps
    simp only [← b2n_eq_one_iff]
    by_cases hAll : b2n g1 + b2n g2 + b2n g3 + b2n g4 + b2n g5 + b2n g6 = 6
    · simp [hAll]; omega
    · simp [hAll]; omega

theorem teg18_gate6_strict_supermodular_synergy :
    tobitEbGate6ValidBps true true true true true true +
    tobitEbGate6ValidBps true true true true false false -
    (tobitEbGate6ValidBps true true true true true false +
     tobitEbGate6ValidBps true true true true false true) = 801 := by
  rfl

theorem teg19_midnight_wrap_window_soundness
    (startSec endSec curSec : Nat)
    (hWrap : endSec < startSec)
    (hStart : startSec < 86400)
    (hCur : curSec < 86400) :
    inUtcWindowSecPure startSec endSec curSec = true ↔
      (startSec ≤ curSec ∨ curSec < endSec) := by
  unfold inUtcWindowSecPure
  have hNotBad : ¬ (curSec ≥ 86400 ∨ endSec > 86400 ∨ startSec ≥ 86400 ∨ startSec = endSec) := by
    omega
  have hNotLt : ¬ (startSec < endSec) := by omega
  simp [hNotBad, hNotLt, Nat.ble_eq]
  omega

theorem ceilDivNat_pos {num den : Nat} (hNum : 1 ≤ num) (hDen : 1 ≤ den) :
    ceilDivNat num den ≥ 1 := by
  unfold ceilDivNat
  split
  · omega
  · exact Nat.div_pos (by omega) (by omega)

theorem teg20_rfc3339_nanosecond_delta_no_collision
    (createNs expireNs : Nat)
    (hPos : createNs < expireNs) :
    ceilDivNat (expireNs - createNs) 1000000000 ≥ 1 :=
  ceilDivNat_pos (by omega) (by omega)

def openAlexSingletonSafeQueryRoute (remainingMicroUsd : Nat) (isSingletonPath hasListParam : Bool) : Bool :=
  if isSingletonPath && (!hasListParam) then true else Nat.ble 1000 remainingMicroUsd

theorem teg21_openalex_singleton_safe_query_preserves_zero_cost
    (rem : Nat)
    (hDead : rem < 1000) :
    openAlexSingletonSafeQueryRoute rem true false = true ∧
    openAlexSingletonSafeQueryRoute rem true true = false := by
  unfold openAlexSingletonSafeQueryRoute
  have hBle : Nat.ble 1000 rem = false := bleFalseOfGt hDead
  simp [hBle]

def promoteTwoHeaderSession (h1Ok h2Ok : Bool) : Bool × Bool :=
  if h1Ok then (true, false)
  else if h2Ok then (true, true)
  else (false, true)

theorem teg22_header_precedence_fallback_recovers_valid_caller
    (h1Ok h2Ok : Bool) :
    (h1Ok = false → h2Ok = true → promoteTwoHeaderSession h1Ok h2Ok = (true, true)) ∧
    (h1Ok = false → h2Ok = false → (promoteTwoHeaderSession h1Ok h2Ok).1 = false) := by
  unfold promoteTwoHeaderSession
  cases h1Ok <;> cases h2Ok <;> simp

#print axioms teg19_midnight_wrap_window_soundness
#print axioms teg20_rfc3339_nanosecond_delta_no_collision
#print axioms teg21_openalex_singleton_safe_query_preserves_zero_cost
#print axioms teg22_header_precedence_fallback_recovers_valid_caller

end DriftWatchTobitEbLitellmDec05Soundness
