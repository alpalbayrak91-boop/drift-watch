-- SPDX-FileCopyrightText: 2026 Alp Albayrak
-- SPDX-License-Identifier: MIT
/-
  DriftWatchTobitEbLitellmDec05Soundness.lean
  Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477

  SCOPE & HONESTY DECLARATION:
  - What this file proves (Pure-Init Lean 4.36.0, `--trust=0 -DwarningAsError=true`):
    18 universal discrete soundness theorems (`teg01`..`teg18`) over `Nat`, `Int`, and `Bool`
    for `src/drift_watch/tobit_eb_litellm_guard.py`:
      * `teg01`..`teg03`: Gemini `cachedContents.create` Tobit spend guard (`BerriAI/litellm#56327`),
        covering RFC-3339 `expireSec - createSec` TTL recovery, `3600s` default TTL fallback when
        explicit TTL and timestamps are omitted, and strict positivity vs zero-censored passthrough.
      * `teg04`..`teg06`: Exact second-resolution `[0, 86400)` ISO-8601 `24:00:00` (`86400s`) and
        midnight-wrap UTC window guard (`BerriAI/litellm#56214`), proving empty-window rejection
        (`startSec = endSec`), `[59400, 86400)` evening admission, and sub-minute non-smearing.
      * `teg07`..`teg09`: Provider-scoped non-negative model rate lookup (`BerriAI/litellm#56210`),
        proving cross-provider isolation, explicit `<provider>/<model>` prefix inference when
        `custom_llm_provider` is empty (`0`), and non-negative rate preservation.
      * `teg10`..`teg11`: `ComplexityRouter` pre-encoder character clamp (`BerriAI/litellm#55736`),
        bounding clamped length by `maxChars` and worst-case token count by `ubatchTokens`.
      * `teg12`..`teg14`: Vertex AI Gemini session affinity guard (`BerriAI/litellm#55208`),
        admitting bare caller conversation UUIDs while blocking ephemeral prefixes (`req_`, `trace_`,
        `litellm-`, `call_`) and per-request trace-header collisions.
      * `teg15`..`teg16`: OpenAlex sub-quantum `400` micro-USD dead-zone singleton fallback and
        strict subfield/DOI anchor membership predicate.
      * `teg17`..`teg18`: 6-slot pure-AST gate bounds `[0, 10000]` on valid booleans, exact
        `10000 <-> all 6 true`, supermodular synergy bonus `801` bps, and `-35000` fail-closed separation.
  - What this file does NOT prove:
    Live network I/O, OpenAlex empirical citation ratios, IEEE-754 floating-point `log`/`expm1`
    rounding in `compute_kelly_effective_bandwidth_tokens`, or upstream Rust/Python LiteLLM internals.
  - Tactic & hygiene audit:
    Zero sorryAx, zero boolean-reflection tactic or term, zero ASCII-36 characters.
-/

set_option autoImplicit false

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

/-- TEG01: When `explicitTtlSec = 0`, `explicitInvalid = false`, `hasTimestamps = true`, and
    `expireSec > createSec`, `resolveGeminiCacheTtlSec` recovers the exact `expireSec - createSec` delta. -/
theorem teg01_rfc3339_expire_delta_recovers_positive_ttl
    (createSec expireSec defaultTtlSec : Nat)
    (hExp : expireSec > createSec) :
    resolveGeminiCacheTtlSec 0 false true createSec expireSec defaultTtlSec =
      expireSec - createSec ∧
    resolveGeminiCacheTtlSec 0 false true createSec expireSec defaultTtlSec > 0 := by
  unfold resolveGeminiCacheTtlSec
  simp [hExp]
  omega

/-- TEG02: When neither explicit TTL nor timestamps are present (`explicitInvalid = false`,
    `hasTimestamps = false`), `resolveGeminiCacheTtlSec` falls back to `defaultTtlSec` (`3600s` > 0)
    instead of silently censoring storage spend to `0`. -/
theorem teg02_missing_ttl_and_timestamps_uses_default_3600
    (createSec expireSec : Nat) :
    resolveGeminiCacheTtlSec 0 false false createSec expireSec 3600 = 3600 := by
  unfold resolveGeminiCacheTtlSec
  simp

/-- TEG03: Whenever `createMicro >= 1` or `storageMicro >= 1`, uncensored cached-context billing
    strictly exceeds zero-censored passthrough (`readMicro` only) by `createMicro + storageMicro >= 1`. -/
theorem teg03_gemini_cached_spend_strictly_exceeds_censored
    (createMicro storageMicro readMicro : Nat)
    (hPos : createMicro + storageMicro ≥ 1) :
    geminiCachedWorkflowMicroUsd createMicro storageMicro readMicro > readMicro ∧
    geminiCachedWorkflowMicroUsd createMicro storageMicro readMicro - readMicro =
      createMicro + storageMicro := by
  unfold geminiCachedWorkflowMicroUsd
  omega

/-- Exact second-level UTC schedule membership on `[0, 86400)`. Empty `startSec = endSec` returns `false`. -/
def inUtcWindowSecPure (startSec endSec curSec : Nat) : Bool :=
  if curSec ≥ 86400 ∨ endSec > 86400 ∨ startSec ≥ 86400 ∨ startSec = endSec then
    false
  else if startSec < endSec then
    Nat.ble startSec curSec && Nat.ble (curSec + 1) endSec
  else
    Nat.ble startSec curSec || Nat.ble (curSec + 1) endSec

/-- TEG04: Degenerate equal-endpoint schedules (`startSec = endSec`, such as `00:00-00:00`)
    always fail closed (`false`) for every UTC second `curSec`. -/
theorem teg04_equal_endpoints_fail_closed
    (s curSec : Nat) :
    inUtcWindowSecPure s s curSec = false := by
  unfold inUtcWindowSecPure
  simp

/-- TEG05: Normalized ISO-8601 `16:30:00-24:00:00` (`startSec = 59400`, `endSec = 86400`)
    admits every evening second `curSec` in `[59400, 86400)`. -/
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

/-- TEG06: Sub-minute exactness: `curSec < startSec` in a non-wrapping window `[startSec, endSec)`
    never leaks in early (closing minute-truncation smearing on `16:30:30-16:30:45`). -/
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

/-- TEG07: Cross-provider isolation: if `explicitProv > 0`, `prefixProv = 0`, and `explicitProv != entryProv`,
    `lookupScopedCatalogRate` returns `none` even when `modelId = entryModel`. -/
theorem teg07_cross_provider_rate_leak_blocked
    (explicitProv modelId entryProv : Nat)
    (entryRate : Int)
    (hPos : explicitProv > 0)
    (hDiff : explicitProv ≠ entryProv) :
    lookupScopedCatalogRate explicitProv 0 modelId entryProv modelId entryRate = none := by
  unfold lookupScopedCatalogRate resolveEffectiveProvider
  have hExpNe : explicitProv ≠ 0 := by omega
  by_cases hNeg : entryRate < 0 <;> simp [hNeg, hExpNe, hDiff]

/-- TEG08: Explicit `<provider>/<model>` (`prefixProv > 0`) with empty `custom_llm_provider` (`0`)
    resolves cleanly to `some prefixProv`, whereas conflicting `explicitProv != prefixProv` returns `none`. -/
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

/-- TEG09: Negative catalog rates (`entryRate < 0`) always fail closed (`none`). -/
theorem teg09_negative_catalog_rate_rejected
    (explicitProv prefixProv modelId entryProv entryModel : Nat)
    (entryRate : Int)
    (hNeg : entryRate < 0) :
    lookupScopedCatalogRate explicitProv prefixProv modelId entryProv entryModel entryRate = none := by
  unfold lookupScopedCatalogRate
  simp [hNeg]

def clampRouterChars (rawChars maxChars : Nat) : Nat :=
  if rawChars ≤ maxChars then rawChars else maxChars

/-- TEG10: Clamped router input never exceeds `maxChars` and preserves short inputs verbatim. -/
theorem teg10_router_clamp_bounded_and_exact
    (rawChars maxChars : Nat) :
    clampRouterChars rawChars maxChars ≤ maxChars ∧
    (rawChars ≤ maxChars → clampRouterChars rawChars maxChars = rawChars) := by
  unfold clampRouterChars
  by_cases hLe : rawChars ≤ maxChars <;> simp [hLe] <;> omega

/-- TEG11: When `(maxChars + 2) / 3 ≤ ubatchTokens`, the 3-char-floor token upper bound
    `ceilDivNat (clampRouterChars rawChars maxChars) 3` never exceeds `ubatchTokens`. -/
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

/-- TEG12: Bare caller conversation UUIDs (`nonEmpty = true`, `isString = true`,
    `hasEphemeralPrefix = false`, `collidesWithTrace = false`) are admitted (`true`). -/
theorem teg12_caller_conversation_uuid_admitted :
    admitVertexSessionId true true false false = true := by
  rfl

/-- TEG13: Any ephemeral prefix (`req_`, `trace_`, `litellm-`, `call_`) or trace-header collision
    forces `admitVertexSessionId = false`. -/
theorem teg13_ephemeral_prefix_or_trace_collision_blocked
    (nonEmpty isString hasPre colTrace : Bool)
    (hBad : hasPre = true ∨ colTrace = true) :
    admitVertexSessionId nonEmpty isString hasPre colTrace = false := by
  unfold admitVertexSessionId
  rcases hBad with rfl | rfl <;> simp

/-- TEG14: Non-string `body.session_id` payloads (such as boolean `True` or integers)
    always fail closed (`false`). -/
theorem teg14_non_string_session_payload_blocked
    (nonEmpty hasPre colTrace : Bool) :
    admitVertexSessionId nonEmpty false hasPre colTrace = false := by
  unfold admitVertexSessionId
  simp

def openAlexSubquantumRoute (remainingMicroUsd : Nat) (isSingleton : Bool) : Bool :=
  if isSingleton then true else Nat.ble 1000 remainingMicroUsd

/-- TEG15: In the `[1, 999]` micro-USD sub-quantum dead-zone (e.g. `400` micro-USD remaining),
    filtered `1000`-micro-USD calls fail closed (`false`) while `0`-micro-USD singleton lookups pass (`true`). -/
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

/-- TEG16: Anchor verification succeeds iff BOTH live OpenAlex subfield membership and DOI match hold. -/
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

/-- TEG17: On valid boolean inputs, `tobitEbGate6CheckedBps true` lies in `[0, 10000]` and
    equals `10000` iff all 6 guards hold; on invalid types (`validTypes = false`), it returns `-35000 < 0`. -/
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

/-- TEG18: Strict supermodularity synergy bonus (`801` bps): `f(1,1,1,1,1,1) + f(1,1,1,1,0,0) - (f(1,1,1,1,1,0) + f(1,1,1,1,0,1)) = 801`. -/
theorem teg18_gate6_strict_supermodular_synergy :
    tobitEbGate6ValidBps true true true true true true +
    tobitEbGate6ValidBps true true true true false false -
    (tobitEbGate6ValidBps true true true true true false +
     tobitEbGate6ValidBps true true true true false true) = 801 := by
  rfl

end DriftWatchTobitEbLitellmDec05Soundness
