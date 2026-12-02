-- SPDX-FileCopyrightText: 2026 Alp Albayrak
-- SPDX-License-Identifier: MIT
-- Drift-Watch v4.1.0 — Pure-Init Lean 4 Formal Soundness Kernel (Part 8: Dec 2026 / Jan 2027 Sunset, Credit Multiplier & Cliff-Aware Whittle Reserve Guard)
--
-- 1. WHAT THIS FILE FORMALLY PROVES:
--   * D01 / D09: Universal integer credit conservation, 5x Markdown scrape capacity dominance
--     (`pages <= 5 * pages`, `5 * (budget / 5) <= budget`), and 360-credit Whittle reserve preservation
--     (`spent <= 140 -> 500 - spent >= 360`), plus structural induction over arbitrary batch lists (`List Nat`).
--   * D02 / D10: Universal 1000-character ceiling chunk inflation (`chars > 1000 -> (chars + 999) / 1000 >= 2`),
--     monotonicity (`c1 <= c2`), concatenation subadditivity, and structural induction over document batches (`List Nat`).
--   * D03 / D11: Universal epoch-fenced HTTP 410 sunset partition (`now >= sunsetEpoch -> legacyEndpointCalls = 0`)
--     and zero-legacy-call trace induction over arbitrary timestamp streams (`List Int`).
--   * D04: Universal dual-pool SERP conservation (`q <= 6000 -> min q 1000 + min (q - min q 1000) 5000 = q`),
--     zero paid overage, and Vertex Search cost avoidance.
--   * D05 / D12: Universal monotonicity of discrete cliff-aware Whittle reservation thresholds and zero-spoilage
--     boundary consistency at sunset (`remainingSlots = 0 -> cliffAwareReserve = 0`, preventing static-reserve spoilage).
--   * D06 / D07 / D08: Universal out-of-domain (`-31000`) and below-floor (`-27000`) fail-closed rejection,
--     strict monotonicity across all 5 slots on `[60..100]^5`, and exact discrete supermodularity (`+2 > 0`).
--
-- 2. WHAT THIS FILE DOES NOT MODEL OR PROVE:
--   * Does not model physical WAN/TLS/DNS latency, transient upstream HTTP 5xx faults, or NTP clock skew.
--   * Does not model continuous-time stochastic arrival processes (Poisson/Hawkes) or closed-source SaaS billing code.
--   * All proofs are universal (`forall`) over `Nat`/`Int`/`List` via Presburger arithmetic (`omega`) and structural induction
--     against Lean 4 `Init` only (`--trust=0 -DwarningAsError=true`, zero `sorryAx`, zero ASCII-36 bytes).

set_option autoImplicit false
set_option warningAsError true

namespace DriftWatch.Dec2026SunsetGuardSoundness

def firecrawlExtractSunsetEpoch : Int := 1796914800
def perspectiveSunsetEpoch : Int := 1798761599
def googleCseSunsetEpoch : Int := 1798761600
def nagerV3EolEpoch : Int := 1801439999

def firecrawlPoolTotal : Nat := 500
def firecrawlWhittleReserve : Nat := 360
def firecrawlMarkdownCost (pages : Nat) : Nat := pages
def firecrawlJsonCost (pages : Nat) : Nat := 5 * pages

def firecrawlMarkdownBatchCost : List Nat -> Nat
  | [] => 0
  | pages :: rest => firecrawlMarkdownCost pages + firecrawlMarkdownBatchCost rest

def firecrawlJsonBatchCost : List Nat -> Nat
  | [] => 0
  | pages :: rest => firecrawlJsonCost pages + firecrawlJsonBatchCost rest

def azureCeilingChunks (chars : Nat) : Nat :=
  (chars + 999) / 1000

def azureBatchChunks : List Nat -> Nat
  | [] => 0
  | chars :: rest => azureCeilingChunks chars + azureBatchChunks rest

def AllDocsOver1000 : List Nat -> Prop
  | [] => True
  | chars :: rest => chars > 1000 ∧ AllDocsOver1000 rest

def modernEndpointIndicator (now sunsetEpoch : Int) : Nat :=
  if now >= sunsetEpoch then 1 else 0

def legacyEndpointCalls (now sunsetEpoch : Int) : Nat :=
  if now >= sunsetEpoch then 0 else 1

def traceLegacyCalls (sunsetEpoch : Int) : List Int -> Nat
  | [] => 0
  | ts :: rest => legacyEndpointCalls ts sunsetEpoch + traceLegacyCalls sunsetEpoch rest

def AllTimestampsPostSunset (sunsetEpoch : Int) : List Int -> Prop
  | [] => True
  | ts :: rest => ts >= sunsetEpoch ∧ AllTimestampsPostSunset sunsetEpoch rest

def serpKiteServed (q : Nat) : Nat := Nat.min q 1000
def brightDataServed (q : Nat) : Nat := Nat.min (q - Nat.min q 1000) 5000
def serpPaidOverage (q : Nat) : Nat := q - (serpKiteServed q + brightDataServed q)
def vertexEnterpriseSavedMillidollars (q : Nat) : Nat := 4 * (serpKiteServed q + brightDataServed q)

def whittleCliffThresholdBps (reserveFloor mult remainingSlack : Nat) : Nat :=
  1000 + reserveFloor * mult + 10 * reserveFloor + 200 * mult +
    4 * (500 - Nat.min remainingSlack 500)

def cliffAwareReserve (staticCap remainingSlots : Nat) : Nat :=
  Nat.min staticCap (12 * remainingSlots)

def sunsetActiveScore (u1 u2 u3 u4 u5 : Int) : Int :=
  62000 + 25 * u1 + 25 * u2 + 20 * u3 + 15 * u4 + 15 * u5 +
    2 * (u1 * u2 + u1 * u3 + u1 * u4 + u1 * u5 +
         u2 * u3 + u2 * u4 + u2 * u5 +
         u3 * u4 + u3 * u5 +
         u4 * u5)

def sunsetGateBps (b1 b2 b3 b4 b5 : Int) : Int :=
  if b1 < 0 ∨ b1 > 100 ∨ b2 < 0 ∨ b2 > 100 ∨ b3 < 0 ∨ b3 > 100 ∨ b4 < 0 ∨ b4 > 100 ∨ b5 < 0 ∨ b5 > 100 then
    -31000
  else if b1 < 60 ∨ b2 < 60 ∨ b3 < 60 ∨ b4 < 60 ∨ b5 < 60 then
    -27000
  else
    sunsetActiveScore (b1 - 60) (b2 - 60) (b3 - 60) (b4 - 60) (b5 - 60)

def sunsetGateDelta12 (u1 u2 u3 u4 u5 : Int) : Int :=
  sunsetGateBps (60 + u1 + 1) (60 + u2 + 1) (60 + u3) (60 + u4) (60 + u5) -
  sunsetGateBps (60 + u1 + 1) (60 + u2) (60 + u3) (60 + u4) (60 + u5) -
  sunsetGateBps (60 + u1) (60 + u2 + 1) (60 + u3) (60 + u4) (60 + u5) +
  sunsetGateBps (60 + u1) (60 + u2) (60 + u3) (60 + u4) (60 + u5)

def sunsetGateDelta23 (u1 u2 u3 u4 u5 : Int) : Int :=
  sunsetGateBps (60 + u1) (60 + u2 + 1) (60 + u3 + 1) (60 + u4) (60 + u5) -
  sunsetGateBps (60 + u1) (60 + u2 + 1) (60 + u3) (60 + u4) (60 + u5) -
  sunsetGateBps (60 + u1) (60 + u2) (60 + u3 + 1) (60 + u4) (60 + u5) +
  sunsetGateBps (60 + u1) (60 + u2) (60 + u3) (60 + u4) (60 + u5)

def sunsetGateDelta45 (u1 u2 u3 u4 u5 : Int) : Int :=
  sunsetGateBps (60 + u1) (60 + u2) (60 + u3) (60 + u4 + 1) (60 + u5 + 1) -
  sunsetGateBps (60 + u1) (60 + u2) (60 + u3) (60 + u4 + 1) (60 + u5) -
  sunsetGateBps (60 + u1) (60 + u2) (60 + u3) (60 + u4) (60 + u5 + 1) +
  sunsetGateBps (60 + u1) (60 + u2) (60 + u3) (60 + u4) (60 + u5)

private theorem int_unit_step_bilinear (x y : Int) :
    (x + 1) * y = x * y + y ∧
    x * (y + 1) = x * y + x ∧
    (x + 1) * (y + 1) = x * y + x + y + 1 := by
  have h1 : (x + 1) * y = x * y + y := by rw [Int.add_mul, Int.one_mul]
  have h2 : x * (y + 1) = x * y + x := by rw [Int.mul_add, Int.mul_one]
  have h3 : (x + 1) * (y + 1) = x * y + x + y + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    omega
  exact ⟨h1, ⟨h2, h3⟩⟩

theorem D01_firecrawl_markdown_5x_capacity_and_whittle_reserve :
    (∀ (spent pages : Nat),
      spent <= 140 ->
      500 - spent >= 360 ∧
      pages <= 5 * pages ∧
      firecrawlMarkdownCost pages <= firecrawlJsonCost pages ∧
      firecrawlPoolTotal - spent >= firecrawlWhittleReserve) ∧
    (∀ (budget : Nat), 5 * (budget / 5) <= budget) := by
  refine ⟨?_, ?_⟩
  · intro spent pages _hspent
    unfold firecrawlMarkdownCost firecrawlJsonCost firecrawlPoolTotal firecrawlWhittleReserve
    omega
  · intro budget
    omega

theorem D02_azure_1000char_ceiling_chunk_inflation :
    (∀ (chars : Nat), chars > 1000 -> (chars + 999) / 1000 >= 2 ∧ azureCeilingChunks chars >= 2) ∧
    (∀ (c1 c2 : Nat), c1 <= c2 -> azureCeilingChunks c1 <= azureCeilingChunks c2) ∧
    (∀ (c1 c2 : Nat), azureCeilingChunks (c1 + c2) <= azureCeilingChunks c1 + azureCeilingChunks c2) := by
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · intro chars _hchars
    unfold azureCeilingChunks
    omega
  · intro c1 c2 _hle
    unfold azureCeilingChunks
    omega
  · intro c1 c2
    unfold azureCeilingChunks
    omega

theorem D03_sunset_failover_zero_410_partition :
    ∀ (now sunsetEpoch : Int),
      ((if now >= sunsetEpoch then 1 else 0) = 1 ↔ now >= sunsetEpoch) ∧
      modernEndpointIndicator now sunsetEpoch + legacyEndpointCalls now sunsetEpoch = 1 ∧
      (now >= sunsetEpoch -> legacyEndpointCalls now sunsetEpoch = 0) := by
  intro now sunsetEpoch
  unfold modernEndpointIndicator legacyEndpointCalls
  refine ⟨Iff.intro ?_ ?_, ⟨?_, ?_⟩⟩
  · intro hind
    split at hind <;> omega
  · intro _hge
    split <;> omega
  · split <;> omega
  · intro _hge
    split <;> omega

theorem D04_serp_dual_pool_conservation_and_vertex_savings :
    ∀ (q : Nat),
      q <= 6000 ->
      Nat.min q 1000 + Nat.min (q - Nat.min q 1000) 5000 = q ∧
      serpPaidOverage q = 0 ∧
      vertexEnterpriseSavedMillidollars q = 4 * q ∧
      vertexEnterpriseSavedMillidollars q <= 24000 := by
  intro q _hq
  unfold serpPaidOverage vertexEnterpriseSavedMillidollars serpKiteServed brightDataServed
  simp only [Nat.min_def]
  split
  · split <;> omega
  · split <;> omega

theorem D05_whittle_cliff_threshold_monotone :
    (∀ (r1 r2 mult slack : Nat), r1 <= r2 ->
      whittleCliffThresholdBps r1 mult slack <= whittleCliffThresholdBps r2 mult slack) ∧
    (∀ (reserve m1 m2 slack : Nat), m1 <= m2 ->
      whittleCliffThresholdBps reserve m1 slack <= whittleCliffThresholdBps reserve m2 slack) ∧
    (∀ (reserve mult s1 s2 : Nat), s1 <= s2 ->
      whittleCliffThresholdBps reserve mult s2 <= whittleCliffThresholdBps reserve mult s1) := by
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · intro r1 r2 mult slack hr
    unfold whittleCliffThresholdBps
    have _hmul : r1 * mult <= r2 * mult := Nat.mul_le_mul_right mult hr
    omega
  · intro reserve m1 m2 slack hm
    unfold whittleCliffThresholdBps
    have _hmul : reserve * m1 <= reserve * m2 := Nat.mul_le_mul_left reserve hm
    omega
  · intro reserve mult s1 s2 _hs
    unfold whittleCliffThresholdBps
    simp only [Nat.min_def]
    split
    · split <;> omega
    · split <;> omega

theorem D06_sunset_gate_fail_closed_bounds :
    (∀ (b1 b2 b3 b4 b5 : Int),
      (b1 < 0 ∨ b1 > 100 ∨ b2 < 0 ∨ b2 > 100 ∨ b3 < 0 ∨ b3 > 100 ∨ b4 < 0 ∨ b4 > 100 ∨ b5 < 0 ∨ b5 > 100) ->
      sunsetGateBps b1 b2 b3 b4 b5 = -31000) ∧
    (∀ (b1 b2 b3 b4 b5 : Int),
      0 <= b1 -> b1 <= 100 ->
      0 <= b2 -> b2 <= 100 ->
      0 <= b3 -> b3 <= 100 ->
      0 <= b4 -> b4 <= 100 ->
      0 <= b5 -> b5 <= 100 ->
      (b1 < 60 ∨ b2 < 60 ∨ b3 < 60 ∨ b4 < 60 ∨ b5 < 60) ->
      sunsetGateBps b1 b2 b3 b4 b5 = -27000) := by
  refine ⟨?_, ?_⟩
  · intro b1 b2 b3 b4 b5 _hout
    unfold sunsetGateBps
    omega
  · intro b1 b2 b3 b4 b5 _ _ _ _ _ _ _ _ _ _ _hlow
    unfold sunsetGateBps
    omega

theorem D07_sunset_gate_strictly_monotone_all_slots :
    ∀ (b1 b2 b3 b4 b5 : Int),
      60 <= b1 -> b1 < 100 ->
      60 <= b2 -> b2 < 100 ->
      60 <= b3 -> b3 < 100 ->
      60 <= b4 -> b4 < 100 ->
      60 <= b5 -> b5 < 100 ->
      sunsetGateBps b1 b2 b3 b4 b5 < sunsetGateBps (b1 + 1) b2 b3 b4 b5 ∧
      sunsetGateBps b1 b2 b3 b4 b5 < sunsetGateBps b1 (b2 + 1) b3 b4 b5 ∧
      sunsetGateBps b1 b2 b3 b4 b5 < sunsetGateBps b1 b2 (b3 + 1) b4 b5 ∧
      sunsetGateBps b1 b2 b3 b4 b5 < sunsetGateBps b1 b2 b3 (b4 + 1) b5 ∧
      sunsetGateBps b1 b2 b3 b4 b5 < sunsetGateBps b1 b2 b3 b4 (b5 + 1) := by
  intro b1 b2 b3 b4 b5 _ _ _ _ _ _ _ _ _ _
  have h0 : sunsetGateBps b1 b2 b3 b4 b5 =
      sunsetActiveScore (b1 - 60) (b2 - 60) (b3 - 60) (b4 - 60) (b5 - 60) := by
    unfold sunsetGateBps; omega
  have hs1 : sunsetGateBps (b1 + 1) b2 b3 b4 b5 =
      sunsetActiveScore ((b1 - 60) + 1) (b2 - 60) (b3 - 60) (b4 - 60) (b5 - 60) := by
    have heq : b1 + 1 - 60 = (b1 - 60) + 1 := by omega
    unfold sunsetGateBps; rw [heq]; omega
  have hs2 : sunsetGateBps b1 (b2 + 1) b3 b4 b5 =
      sunsetActiveScore (b1 - 60) ((b2 - 60) + 1) (b3 - 60) (b4 - 60) (b5 - 60) := by
    have heq : b2 + 1 - 60 = (b2 - 60) + 1 := by omega
    unfold sunsetGateBps; rw [heq]; omega
  have hs3 : sunsetGateBps b1 b2 (b3 + 1) b4 b5 =
      sunsetActiveScore (b1 - 60) (b2 - 60) ((b3 - 60) + 1) (b4 - 60) (b5 - 60) := by
    have heq : b3 + 1 - 60 = (b3 - 60) + 1 := by omega
    unfold sunsetGateBps; rw [heq]; omega
  have hs4 : sunsetGateBps b1 b2 b3 (b4 + 1) b5 =
      sunsetActiveScore (b1 - 60) (b2 - 60) (b3 - 60) ((b4 - 60) + 1) (b5 - 60) := by
    have heq : b4 + 1 - 60 = (b4 - 60) + 1 := by omega
    unfold sunsetGateBps; rw [heq]; omega
  have hs5 : sunsetGateBps b1 b2 b3 b4 (b5 + 1) =
      sunsetActiveScore (b1 - 60) (b2 - 60) (b3 - 60) (b4 - 60) ((b5 - 60) + 1) := by
    have heq : b5 + 1 - 60 = (b5 - 60) + 1 := by omega
    unfold sunsetGateBps; rw [heq]; omega
  refine ⟨?_, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩
  · rw [h0, hs1]; unfold sunsetActiveScore
    rw [(int_unit_step_bilinear (b1 - 60) (b2 - 60)).1,
        (int_unit_step_bilinear (b1 - 60) (b3 - 60)).1,
        (int_unit_step_bilinear (b1 - 60) (b4 - 60)).1,
        (int_unit_step_bilinear (b1 - 60) (b5 - 60)).1]
    omega
  · rw [h0, hs2]; unfold sunsetActiveScore
    rw [(int_unit_step_bilinear (b1 - 60) (b2 - 60)).2.1,
        (int_unit_step_bilinear (b2 - 60) (b3 - 60)).1,
        (int_unit_step_bilinear (b2 - 60) (b4 - 60)).1,
        (int_unit_step_bilinear (b2 - 60) (b5 - 60)).1]
    omega
  · rw [h0, hs3]; unfold sunsetActiveScore
    rw [(int_unit_step_bilinear (b1 - 60) (b3 - 60)).2.1,
        (int_unit_step_bilinear (b2 - 60) (b3 - 60)).2.1,
        (int_unit_step_bilinear (b3 - 60) (b4 - 60)).1,
        (int_unit_step_bilinear (b3 - 60) (b5 - 60)).1]
    omega
  · rw [h0, hs4]; unfold sunsetActiveScore
    rw [(int_unit_step_bilinear (b1 - 60) (b4 - 60)).2.1,
        (int_unit_step_bilinear (b2 - 60) (b4 - 60)).2.1,
        (int_unit_step_bilinear (b3 - 60) (b4 - 60)).2.1,
        (int_unit_step_bilinear (b4 - 60) (b5 - 60)).1]
    omega
  · rw [h0, hs5]; unfold sunsetActiveScore
    rw [(int_unit_step_bilinear (b1 - 60) (b5 - 60)).2.1,
        (int_unit_step_bilinear (b2 - 60) (b5 - 60)).2.1,
        (int_unit_step_bilinear (b3 - 60) (b5 - 60)).2.1,
        (int_unit_step_bilinear (b4 - 60) (b5 - 60)).2.1]
    omega

theorem D08_sunset_gate_discrete_supermodularity :
    ∀ (u1 u2 u3 u4 u5 : Int),
      0 <= u1 -> u1 <= 39 ->
      0 <= u2 -> u2 <= 39 ->
      0 <= u3 -> u3 <= 39 ->
      0 <= u4 -> u4 <= 39 ->
      0 <= u5 -> u5 <= 39 ->
      sunsetGateDelta12 u1 u2 u3 u4 u5 = 2 ∧
      sunsetGateDelta23 u1 u2 u3 u4 u5 = 2 ∧
      sunsetGateDelta45 u1 u2 u3 u4 u5 = 2 := by
  intro u1 u2 u3 u4 u5 _ _ _ _ _ _ _ _ _ _
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · unfold sunsetGateDelta12
    have h11 : sunsetGateBps (60 + u1 + 1) (60 + u2 + 1) (60 + u3) (60 + u4) (60 + u5) =
        sunsetActiveScore (u1 + 1) (u2 + 1) u3 u4 u5 := by
      have e1 : 60 + u1 + 1 - 60 = u1 + 1 := by omega
      have e2 : 60 + u2 + 1 - 60 = u2 + 1 := by omega
      have e3 : 60 + u3 - 60 = u3 := by omega
      have e4 : 60 + u4 - 60 = u4 := by omega
      have e5 : 60 + u5 - 60 = u5 := by omega
      unfold sunsetGateBps; rw [e1, e2, e3, e4, e5]; omega
    have h10 : sunsetGateBps (60 + u1 + 1) (60 + u2) (60 + u3) (60 + u4) (60 + u5) =
        sunsetActiveScore (u1 + 1) u2 u3 u4 u5 := by
      have e1 : 60 + u1 + 1 - 60 = u1 + 1 := by omega
      have e2 : 60 + u2 - 60 = u2 := by omega
      have e3 : 60 + u3 - 60 = u3 := by omega
      have e4 : 60 + u4 - 60 = u4 := by omega
      have e5 : 60 + u5 - 60 = u5 := by omega
      unfold sunsetGateBps; rw [e1, e2, e3, e4, e5]; omega
    have h01 : sunsetGateBps (60 + u1) (60 + u2 + 1) (60 + u3) (60 + u4) (60 + u5) =
        sunsetActiveScore u1 (u2 + 1) u3 u4 u5 := by
      have e1 : 60 + u1 - 60 = u1 := by omega
      have e2 : 60 + u2 + 1 - 60 = u2 + 1 := by omega
      have e3 : 60 + u3 - 60 = u3 := by omega
      have e4 : 60 + u4 - 60 = u4 := by omega
      have e5 : 60 + u5 - 60 = u5 := by omega
      unfold sunsetGateBps; rw [e1, e2, e3, e4, e5]; omega
    have h00 : sunsetGateBps (60 + u1) (60 + u2) (60 + u3) (60 + u4) (60 + u5) =
        sunsetActiveScore u1 u2 u3 u4 u5 := by
      have e1 : 60 + u1 - 60 = u1 := by omega
      have e2 : 60 + u2 - 60 = u2 := by omega
      have e3 : 60 + u3 - 60 = u3 := by omega
      have e4 : 60 + u4 - 60 = u4 := by omega
      have e5 : 60 + u5 - 60 = u5 := by omega
      unfold sunsetGateBps; rw [e1, e2, e3, e4, e5]; omega
    rw [h11, h10, h01, h00]; unfold sunsetActiveScore
    rw [(int_unit_step_bilinear u1 u2).2.2,
        (int_unit_step_bilinear u1 u2).1,
        (int_unit_step_bilinear u1 u2).2.1,
        (int_unit_step_bilinear u1 u3).1,
        (int_unit_step_bilinear u1 u4).1,
        (int_unit_step_bilinear u1 u5).1,
        (int_unit_step_bilinear u2 u3).1,
        (int_unit_step_bilinear u2 u4).1,
        (int_unit_step_bilinear u2 u5).1]
    omega
  · unfold sunsetGateDelta23
    have h11 : sunsetGateBps (60 + u1) (60 + u2 + 1) (60 + u3 + 1) (60 + u4) (60 + u5) =
        sunsetActiveScore u1 (u2 + 1) (u3 + 1) u4 u5 := by
      have e1 : 60 + u1 - 60 = u1 := by omega
      have e2 : 60 + u2 + 1 - 60 = u2 + 1 := by omega
      have e3 : 60 + u3 + 1 - 60 = u3 + 1 := by omega
      have e4 : 60 + u4 - 60 = u4 := by omega
      have e5 : 60 + u5 - 60 = u5 := by omega
      unfold sunsetGateBps; rw [e1, e2, e3, e4, e5]; omega
    have h10 : sunsetGateBps (60 + u1) (60 + u2 + 1) (60 + u3) (60 + u4) (60 + u5) =
        sunsetActiveScore u1 (u2 + 1) u3 u4 u5 := by
      have e1 : 60 + u1 - 60 = u1 := by omega
      have e2 : 60 + u2 + 1 - 60 = u2 + 1 := by omega
      have e3 : 60 + u3 - 60 = u3 := by omega
      have e4 : 60 + u4 - 60 = u4 := by omega
      have e5 : 60 + u5 - 60 = u5 := by omega
      unfold sunsetGateBps; rw [e1, e2, e3, e4, e5]; omega
    have h01 : sunsetGateBps (60 + u1) (60 + u2) (60 + u3 + 1) (60 + u4) (60 + u5) =
        sunsetActiveScore u1 u2 (u3 + 1) u4 u5 := by
      have e1 : 60 + u1 - 60 = u1 := by omega
      have e2 : 60 + u2 - 60 = u2 := by omega
      have e3 : 60 + u3 + 1 - 60 = u3 + 1 := by omega
      have e4 : 60 + u4 - 60 = u4 := by omega
      have e5 : 60 + u5 - 60 = u5 := by omega
      unfold sunsetGateBps; rw [e1, e2, e3, e4, e5]; omega
    have h00 : sunsetGateBps (60 + u1) (60 + u2) (60 + u3) (60 + u4) (60 + u5) =
        sunsetActiveScore u1 u2 u3 u4 u5 := by
      have e1 : 60 + u1 - 60 = u1 := by omega
      have e2 : 60 + u2 - 60 = u2 := by omega
      have e3 : 60 + u3 - 60 = u3 := by omega
      have e4 : 60 + u4 - 60 = u4 := by omega
      have e5 : 60 + u5 - 60 = u5 := by omega
      unfold sunsetGateBps; rw [e1, e2, e3, e4, e5]; omega
    rw [h11, h10, h01, h00]; unfold sunsetActiveScore
    rw [(int_unit_step_bilinear u2 u3).2.2,
        (int_unit_step_bilinear u2 u3).1,
        (int_unit_step_bilinear u2 u3).2.1,
        (int_unit_step_bilinear u1 u2).2.1,
        (int_unit_step_bilinear u1 u3).2.1,
        (int_unit_step_bilinear u2 u4).1,
        (int_unit_step_bilinear u2 u5).1,
        (int_unit_step_bilinear u3 u4).1,
        (int_unit_step_bilinear u3 u5).1]
    omega
  · unfold sunsetGateDelta45
    have h11 : sunsetGateBps (60 + u1) (60 + u2) (60 + u3) (60 + u4 + 1) (60 + u5 + 1) =
        sunsetActiveScore u1 u2 u3 (u4 + 1) (u5 + 1) := by
      have e1 : 60 + u1 - 60 = u1 := by omega
      have e2 : 60 + u2 - 60 = u2 := by omega
      have e3 : 60 + u3 - 60 = u3 := by omega
      have e4 : 60 + u4 + 1 - 60 = u4 + 1 := by omega
      have e5 : 60 + u5 + 1 - 60 = u5 + 1 := by omega
      unfold sunsetGateBps; rw [e1, e2, e3, e4, e5]; omega
    have h10 : sunsetGateBps (60 + u1) (60 + u2) (60 + u3) (60 + u4 + 1) (60 + u5) =
        sunsetActiveScore u1 u2 u3 (u4 + 1) u5 := by
      have e1 : 60 + u1 - 60 = u1 := by omega
      have e2 : 60 + u2 - 60 = u2 := by omega
      have e3 : 60 + u3 - 60 = u3 := by omega
      have e4 : 60 + u4 + 1 - 60 = u4 + 1 := by omega
      have e5 : 60 + u5 - 60 = u5 := by omega
      unfold sunsetGateBps; rw [e1, e2, e3, e4, e5]; omega
    have h01 : sunsetGateBps (60 + u1) (60 + u2) (60 + u3) (60 + u4) (60 + u5 + 1) =
        sunsetActiveScore u1 u2 u3 u4 (u5 + 1) := by
      have e1 : 60 + u1 - 60 = u1 := by omega
      have e2 : 60 + u2 - 60 = u2 := by omega
      have e3 : 60 + u3 - 60 = u3 := by omega
      have e4 : 60 + u4 - 60 = u4 := by omega
      have e5 : 60 + u5 + 1 - 60 = u5 + 1 := by omega
      unfold sunsetGateBps; rw [e1, e2, e3, e4, e5]; omega
    have h00 : sunsetGateBps (60 + u1) (60 + u2) (60 + u3) (60 + u4) (60 + u5) =
        sunsetActiveScore u1 u2 u3 u4 u5 := by
      have e1 : 60 + u1 - 60 = u1 := by omega
      have e2 : 60 + u2 - 60 = u2 := by omega
      have e3 : 60 + u3 - 60 = u3 := by omega
      have e4 : 60 + u4 - 60 = u4 := by omega
      have e5 : 60 + u5 - 60 = u5 := by omega
      unfold sunsetGateBps; rw [e1, e2, e3, e4, e5]; omega
    rw [h11, h10, h01, h00]; unfold sunsetActiveScore
    rw [(int_unit_step_bilinear u4 u5).2.2,
        (int_unit_step_bilinear u4 u5).1,
        (int_unit_step_bilinear u4 u5).2.1,
        (int_unit_step_bilinear u1 u4).2.1,
        (int_unit_step_bilinear u2 u4).2.1,
        (int_unit_step_bilinear u3 u4).2.1,
        (int_unit_step_bilinear u1 u5).2.1,
        (int_unit_step_bilinear u2 u5).2.1,
        (int_unit_step_bilinear u3 u5).2.1]
    omega

theorem D09_firecrawl_batch_cost_exact_5x_induction (jobs : List Nat) :
    firecrawlJsonBatchCost jobs = 5 * firecrawlMarkdownBatchCost jobs := by
  induction jobs with
  | nil => rfl
  | cons pages rest ih =>
    unfold firecrawlJsonBatchCost firecrawlMarkdownBatchCost firecrawlJsonCost firecrawlMarkdownCost
    rw [ih]
    omega

theorem D10_azure_batch_undercount_induction (docs : List Nat)
    (hgt : AllDocsOver1000 docs) :
    azureBatchChunks docs >= 2 * docs.length := by
  induction docs with
  | nil => simp [azureBatchChunks]
  | cons chars rest ih =>
    unfold AllDocsOver1000 at hgt
    rcases hgt with ⟨hc, hrest⟩
    have hstep := ih hrest
    have hhead : azureCeilingChunks chars >= 2 := by unfold azureCeilingChunks; omega
    unfold azureBatchChunks
    simp only [List.length_cons]
    omega

theorem D11_post_sunset_trace_zero_legacy_calls_induction (sunsetEpoch : Int) (trace : List Int)
    (hpost : AllTimestampsPostSunset sunsetEpoch trace) :
    traceLegacyCalls sunsetEpoch trace = 0 := by
  induction trace with
  | nil => rfl
  | cons ts rest ih =>
    unfold AllTimestampsPostSunset at hpost
    rcases hpost with ⟨hts, hrest⟩
    have hstep := ih hrest
    unfold traceLegacyCalls legacyEndpointCalls
    rw [hstep]
    split <;> omega

theorem D12_cliff_aware_reserve_zero_spoilage_and_monotone :
    (∀ (staticCap : Nat), cliffAwareReserve staticCap 0 = 0) ∧
    (∀ (staticCap t1 t2 : Nat), t1 <= t2 ->
      cliffAwareReserve staticCap t1 <= cliffAwareReserve staticCap t2) := by
  refine ⟨?_, ?_⟩
  · intro staticCap
    unfold cliffAwareReserve
    simp only [Nat.min_def]
    split <;> omega
  · intro staticCap t1 t2 _ht
    unfold cliffAwareReserve
    simp only [Nat.min_def]
    split
    · split <;> omega
    · split <;> omega

#print axioms D01_firecrawl_markdown_5x_capacity_and_whittle_reserve
#print axioms D02_azure_1000char_ceiling_chunk_inflation
#print axioms D03_sunset_failover_zero_410_partition
#print axioms D04_serp_dual_pool_conservation_and_vertex_savings
#print axioms D05_whittle_cliff_threshold_monotone
#print axioms D06_sunset_gate_fail_closed_bounds
#print axioms D07_sunset_gate_strictly_monotone_all_slots
#print axioms D08_sunset_gate_discrete_supermodularity
#print axioms D09_firecrawl_batch_cost_exact_5x_induction
#print axioms D10_azure_batch_undercount_induction
#print axioms D11_post_sunset_trace_zero_legacy_calls_induction
#print axioms D12_cliff_aware_reserve_zero_spoilage_and_monotone

end DriftWatch.Dec2026SunsetGuardSoundness
