-- SPDX-FileCopyrightText: 2026 Alp Albayrak
-- SPDX-License-Identifier: MIT
/-!
# DriftWatchGemini4ArgonDec15Soundness

## NEYI KANITLAR (What This File Proves — Pure `Init` Lean 4, `--trust=0`, Zero `sorry`, Zero `decide`)
Bu dosya yalniz standart `Init` aritmetigi kullanarak (sifir `sorry`, sifir nokta-bazli `decide`
sisirimi, tum teoremlerde evrensel niceleyiciler ile) su 12 teoremi kanitlar:
1. `t1_dec01_gemini25_silent_flash_blocked`: `nowEp >= 1796083200` (1 Aralik 2026) ve
   `strictNonFlash = true` iken `gemini-2.5-pro` / `gemini-2.5-flash` cagrilarinin `0` maliyetle
   fail-closed engellendigini.
2. `t2_dec15_argon_contributor_non_transfer_blocked`: `nowEp >= 1797292800` (15 Aralik 2026)
   sonrasi `gemini-4-argon` Contributor Tier cagrilarinin `gemini-4-carbon` yonlendirmesinde
   ucretli faturaya sizmadan fail-closed engellendigini.
3. `t3_zero_cash_strict_never_bills`: `zeroCashStrict = true` iken her zaman `billedMicroUsd = 0`.
4. `t4_dec15_carbon_unbounded_thinking_blocked`: `maxOut = 0`, `maxOut > budgetOut` veya
   `timeoutMs < 30000` olan `gemini-4-carbon` cagrilarinin fail-closed engellendigini.
5. `t5_neon_exact_three_quarters_of_carbon_numerator`: Tum `(uIn, cIn, outTok : Nat)` icin
   `gemini-4-neon` (3.00 / 0.15 / 15.00 USD / 1M) mikro-USD payinin `gemini-4-carbon`
   (4.00 / 0.20 / 20.00 USD / 1M) payinin tam `3 / 4`'u oldugunu (`4 * neonNum = 3 * carbonNum`).
6. `t6_neon_cost_le_carbon_cost`: Yukari yuvarlanmis mikro-USD maliyetinde de tum girdiler icin
   `neonMicroUsd <= carbonMicroUsd` esitsizliginin korundugunu.
7. `t7_dec03_system_input_preserves_cache_20x`: `turns >= 2` ve `pref >= 1` icin 3 Aralik 2026
   Interactions API `system_input` adiminin onbellek-bozan tam yeniden gonderime gore kesin
   tasarruf urettigini (`cachedNum < resendNum` ve fark `(turns - 1) * pref * 3800000`).
8. `t8_firecrawl_agent_2500_cap_and_lock80_sound`: Onaylanan her `/v2/agent` cagrisinda
   `cap <= 2500` ve `used + dynRes + cap <= 800` degismezlerinin saglandigini.
9. `t9_gate_below_floor_rejected`, `t10_gate_active_box_lower_bound`,
   `t11_gate_strict_monotone_slot1`, `t12_gate_supermodular_second_diff`: 5-yuvali kapi
   modelinin `< 60` taban reddi (`-27000`), `[60..100]^5` uzerinde `>= 63000` alt siniri,
   kesin monotonlugu ve tam `2 * ((a2 - a1) * (b2 - b1))` supermoduler ikinci fark ozdesligi.

## NEYI KANITLAMAZ (What This File Does NOT Prove — Honest Scope Boundary)
1. Bu dosya Lean icindeki **spesifikasyon modelini** dogrular; CPython calisma zamaninin AST/bellek
   anlambilimi ile Lean modeli arasindaki denklik bicimsel derleyici kanitiyla degil,
   `tests/test_gemini4_argon_dec15_redirect_guard.py` icindeki 2.000 ornekli ozellik testleriyle
   sinanir.
2. Saglayici fiyatlari ve kapanis tarihleri (1 Ara, 3 Ara, 10 Ara, 15 Ara 2026) dissal ampirik
   sabitlerdir; 2026-12-04 tarihli resmi belgelerden alinmistir.
-/

namespace DriftWatchGemini4ArgonDec15Soundness

def nov30IntroEndEpoch : Nat := 1796083200
def dec15ArgonRedirectEpoch : Nat := 1797292800
def carbonMinTimeoutMs : Nat := 30000
def firecrawlLock80Credits : Nat := 800
def firecrawlAgentMaxCredits : Nat := 2500

inductive ModelReq where
  | gemini25Pro
  | gemini25Flash
  | gemma3Free
  | gemini4Argon
  | gemini4Carbon
  | gemini4Neon
  deriving Repr, DecidableEq

def carbonCostNumerator (uIn cIn outTok : Nat) : Nat :=
  4000000 * uIn + 200000 * cIn + 20000000 * outTok

def neonCostNumerator (uIn cIn outTok : Nat) : Nat :=
  3000000 * uIn + 150000 * cIn + 15000000 * outTok

def ceilDiv1M (num : Nat) : Nat :=
  if num == 0 then 0 else (num + 999999) / 1000000

def carbonMicroUsd (uIn cIn outTok : Nat) : Nat :=
  ceilDiv1M (carbonCostNumerator uIn cIn outTok)

def neonMicroUsd (uIn cIn outTok : Nat) : Nat :=
  ceilDiv1M (neonCostNumerator uIn cIn outTok)

structure RouteEval where
  allowed : Bool
  billedMicroUsd : Nat
  deriving Repr, DecidableEq

def evalGeminiDec2026
    (req : ModelReq)
    (nowEp uIn cIn maxOut budgetOut timeoutMs : Nat)
    (hasThinkingLevel isContributor hasPaidBilling zeroCashStrict strictNonFlash : Bool) : RouteEval :=
  match req with
  | .gemini25Pro =>
      if decide (nov30IntroEndEpoch <= nowEp) && strictNonFlash then
        { allowed := false, billedMicroUsd := 0 }
      else
        { allowed := true, billedMicroUsd := 0 }
  | .gemini25Flash =>
      if decide (nov30IntroEndEpoch <= nowEp) && strictNonFlash then
        { allowed := false, billedMicroUsd := 0 }
      else
        { allowed := true, billedMicroUsd := 0 }
  | .gemma3Free =>
      { allowed := true, billedMicroUsd := 0 }
  | .gemini4Argon =>
      let redirected := decide (dec15ArgonRedirectEpoch <= nowEp)
      if isContributor then
        if !redirected then
          { allowed := true, billedMicroUsd := 0 }
        else
          { allowed := false, billedMicroUsd := 0 }
      else if zeroCashStrict || !hasPaidBilling then
        { allowed := false, billedMicroUsd := 0 }
      else if !hasThinkingLevel || maxOut == 0 || decide (budgetOut < maxOut) || decide (timeoutMs < carbonMinTimeoutMs) then
        { allowed := false, billedMicroUsd := 0 }
      else
        { allowed := true, billedMicroUsd := carbonMicroUsd uIn cIn maxOut }
  | .gemini4Carbon =>
      if zeroCashStrict || !hasPaidBilling then
        { allowed := false, billedMicroUsd := 0 }
      else if !hasThinkingLevel || maxOut == 0 || decide (budgetOut < maxOut) || decide (timeoutMs < carbonMinTimeoutMs) then
        { allowed := false, billedMicroUsd := 0 }
      else
        { allowed := true, billedMicroUsd := carbonMicroUsd uIn cIn maxOut }
  | .gemini4Neon =>
      if zeroCashStrict || !hasPaidBilling then
        { allowed := false, billedMicroUsd := 0 }
      else if maxOut == 0 || decide (budgetOut < maxOut) then
        { allowed := false, billedMicroUsd := 0 }
      else
        { allowed := true, billedMicroUsd := neonMicroUsd uIn cIn maxOut }

theorem t1_dec01_gemini25_silent_flash_blocked
    (nowEp uIn cIn maxOut budgetOut timeoutMs : Nat)
    (hThink isContrib hasPaid zeroCash : Bool)
    (hEp : nov30IntroEndEpoch <= nowEp) :
    (evalGeminiDec2026 .gemini25Pro nowEp uIn cIn maxOut budgetOut timeoutMs
      hThink isContrib hasPaid zeroCash true).allowed = false ∧
    (evalGeminiDec2026 .gemini25Flash nowEp uIn cIn maxOut budgetOut timeoutMs
      hThink isContrib hasPaid zeroCash true).allowed = false := by
  simp [evalGeminiDec2026, hEp]

theorem t2_dec15_argon_contributor_non_transfer_blocked
    (nowEp uIn cIn maxOut budgetOut timeoutMs : Nat)
    (hThink hasPaid zeroCash strictNF : Bool)
    (hEp : dec15ArgonRedirectEpoch <= nowEp) :
    evalGeminiDec2026 .gemini4Argon nowEp uIn cIn maxOut budgetOut timeoutMs
      hThink true hasPaid zeroCash strictNF =
    { allowed := false, billedMicroUsd := 0 } := by
  simp [evalGeminiDec2026, hEp]

theorem t3_zero_cash_strict_never_bills
    (req : ModelReq)
    (nowEp uIn cIn maxOut budgetOut timeoutMs : Nat)
    (hThink isContrib hasPaid strictNF : Bool) :
    (evalGeminiDec2026 req nowEp uIn cIn maxOut budgetOut timeoutMs
      hThink isContrib hasPaid true strictNF).billedMicroUsd = 0 := by
  cases req <;> simp [evalGeminiDec2026]
  · split <;> simp
  · split <;> simp
  · cases isContrib <;> simp
    split <;> simp

theorem t4_dec15_carbon_unbounded_thinking_blocked
    (nowEp uIn cIn maxOut budgetOut timeoutMs : Nat)
    (hasPaid zeroCash strictNF : Bool)
    (hUnbounded : maxOut = 0 ∨ budgetOut < maxOut ∨ timeoutMs < carbonMinTimeoutMs) :
    (evalGeminiDec2026 .gemini4Carbon nowEp uIn cIn maxOut budgetOut timeoutMs
      true false hasPaid zeroCash strictNF).allowed = false := by
  unfold evalGeminiDec2026
  by_cases hZ : zeroCash || !hasPaid
  · simp [hZ]
  · simp [hZ]
    rcases hUnbounded with rfl | hGt | hTo
    · simp
    · simp [hGt]
    · simp [hTo]

theorem t5_neon_exact_three_quarters_of_carbon_numerator
    (uIn cIn outTok : Nat) :
    4 * neonCostNumerator uIn cIn outTok = 3 * carbonCostNumerator uIn cIn outTok := by
  unfold neonCostNumerator carbonCostNumerator
  omega

theorem t6_neon_cost_le_carbon_cost
    (uIn cIn outTok : Nat) :
    neonMicroUsd uIn cIn outTok <= carbonMicroUsd uIn cIn outTok := by
  unfold neonMicroUsd carbonMicroUsd ceilDiv1M neonCostNumerator carbonCostNumerator
  by_cases hc : 4000000 * uIn + 200000 * cIn + 20000000 * outTok = 0
  · have hn : 3000000 * uIn + 150000 * cIn + 15000000 * outTok = 0 := by omega
    simp [hc, hn]
  · have hn0 : ¬(3000000 * uIn + 150000 * cIn + 15000000 * outTok == 0) = true := by
      intro h
      have hz : 3000000 * uIn + 150000 * cIn + 15000000 * outTok = 0 := eq_of_beq h
      omega
    have hc0 : (4000000 * uIn + 200000 * cIn + 20000000 * outTok == 0) = false := beq_false_of_ne hc
    have hn0f : (3000000 * uIn + 150000 * cIn + 15000000 * outTok == 0) = false := Bool.eq_false_iff.mpr hn0
    rw [hc0, hn0f]
    simp
    apply Nat.div_le_div_right
    omega

def resendPrefixNumerator (pref turns : Nat) : Nat :=
  turns * pref * 4000000

def systemInputCachedNumerator (pref turns : Nat) : Nat :=
  pref * 4000000 + (turns - 1) * pref * 200000

theorem t7_dec03_system_input_preserves_cache_20x
    (pref turns : Nat)
    (hPref : 1 <= pref)
    (hTurns : 2 <= turns) :
    systemInputCachedNumerator pref turns < resendPrefixNumerator pref turns ∧
    resendPrefixNumerator pref turns - systemInputCachedNumerator pref turns =
      (turns - 1) * pref * 3800000 := by
  unfold systemInputCachedNumerator resendPrefixNumerator
  have hSub : turns = (turns - 1) + 1 := by omega
  have hPos : 1 <= (turns - 1) * pref := by
    have hm := Nat.mul_le_mul (show 1 <= turns - 1 by omega) hPref
    omega
  have hSplit : turns * pref * 4000000 = pref * 4000000 + (turns - 1) * pref * 4000000 := by
    calc
      turns * pref * 4000000 = ((turns - 1) + 1) * pref * 4000000 := by rw [← hSub]
      _ = ((turns - 1) * pref + 1 * pref) * 4000000 := by rw [Nat.add_mul]
      _ = (turns - 1) * pref * 4000000 + pref * 4000000 := by rw [Nat.one_mul, Nat.add_mul]
      _ = pref * 4000000 + (turns - 1) * pref * 4000000 := by rw [Nat.add_comm]
  rw [hSplit]
  omega

def firecrawlAgentApproved (used dynRes cap : Nat) : Bool :=
  decide (1 <= cap) && decide (cap <= firecrawlAgentMaxCredits) && decide (used + dynRes + cap <= firecrawlLock80Credits)

theorem t8_firecrawl_agent_2500_cap_and_lock80_sound
    (used dynRes cap : Nat)
    (hOk : firecrawlAgentApproved used dynRes cap = true) :
    cap <= 2500 ∧ used + dynRes + cap <= 800 := by
  unfold firecrawlAgentApproved firecrawlAgentMaxCredits firecrawlLock80Credits at hOk
  revert hOk
  simp
  omega

def gemini4GateCore (b1 b2 b3 b4 b5 : Int) : Int :=
  let u1 := b1 - 60
  let u2 := b2 - 60
  let u3 := b3 - 60
  let u4 := b4 - 60
  let u5 := b5 - 60
  63000 +
    (25 * u1 + 23 * u2 + 19 * u3 + 18 * u4 + 15 * u5) +
    2 * (u1 * u2 + u1 * u3 + u1 * u4 + u1 * u5 +
         u2 * u3 + u2 * u4 + u2 * u5 +
         u3 * u4 + u3 * u5 + u4 * u5)

def gemini4GateBps (b1 b2 b3 b4 b5 : Int) : Int :=
  if b1 < 0 || b1 > 100 || b2 < 0 || b2 > 100 || b3 < 0 || b3 > 100 || b4 < 0 || b4 > 100 || b5 < 0 || b5 > 100 then
    -31000
  else if b1 < 60 || b2 < 60 || b3 < 60 || b4 < 60 || b5 < 60 then
    -27000
  else
    gemini4GateCore b1 b2 b3 b4 b5

theorem t9_gate_below_floor_rejected
    (b1 b2 b3 b4 b5 : Int)
    (hDom : 0 <= b1 ∧ b1 <= 100 ∧ 0 <= b2 ∧ b2 <= 100 ∧ 0 <= b3 ∧ b3 <= 100 ∧ 0 <= b4 ∧ b4 <= 100 ∧ 0 <= b5 ∧ b5 <= 100)
    (hLow : b1 < 60) :
    gemini4GateBps b1 b2 b3 b4 b5 = -27000 := by
  have hNotOut : ¬(b1 < 0 || b1 > 100 || b2 < 0 || b2 > 100 || b3 < 0 || b3 > 100 || b4 < 0 || b4 > 100 || b5 < 0 || b5 > 100) := by
    simp; omega
  have hIsLow : (b1 < 60 || b2 < 60 || b3 < 60 || b4 < 60 || b5 < 60) = true := by
    simp [hLow]
  unfold gemini4GateBps
  simp [hNotOut, hIsLow]

theorem t10_gate_active_box_lower_bound
    (b1 b2 b3 b4 b5 : Int)
    (hBox : 60 <= b1 ∧ b1 <= 100 ∧ 60 <= b2 ∧ b2 <= 100 ∧ 60 <= b3 ∧ b3 <= 100 ∧ 60 <= b4 ∧ b4 <= 100 ∧ 60 <= b5 ∧ b5 <= 100) :
    gemini4GateBps b1 b2 b3 b4 b5 >= 63000 := by
  have hNotOut : ¬(b1 < 0 || b1 > 100 || b2 < 0 || b2 > 100 || b3 < 0 || b3 > 100 || b4 < 0 || b4 > 100 || b5 < 0 || b5 > 100) := by
    simp; omega
  have hNotLow : ¬(b1 < 60 || b2 < 60 || b3 < 60 || b4 < 60 || b5 < 60) := by
    simp; omega
  unfold gemini4GateBps gemini4GateCore
  simp [hNotOut, hNotLow]
  have hu1 : 0 <= b1 - 60 := by omega
  have hu2 : 0 <= b2 - 60 := by omega
  have hu3 : 0 <= b3 - 60 := by omega
  have hu4 : 0 <= b4 - 60 := by omega
  have hu5 : 0 <= b5 - 60 := by omega
  have hp12 : 0 <= (b1 - 60) * (b2 - 60) := Int.mul_nonneg hu1 hu2
  have hp13 : 0 <= (b1 - 60) * (b3 - 60) := Int.mul_nonneg hu1 hu3
  have hp14 : 0 <= (b1 - 60) * (b4 - 60) := Int.mul_nonneg hu1 hu4
  have hp15 : 0 <= (b1 - 60) * (b5 - 60) := Int.mul_nonneg hu1 hu5
  have hp23 : 0 <= (b2 - 60) * (b3 - 60) := Int.mul_nonneg hu2 hu3
  have hp24 : 0 <= (b2 - 60) * (b4 - 60) := Int.mul_nonneg hu2 hu4
  have hp25 : 0 <= (b2 - 60) * (b5 - 60) := Int.mul_nonneg hu2 hu5
  have hp34 : 0 <= (b3 - 60) * (b4 - 60) := Int.mul_nonneg hu3 hu4
  have hp35 : 0 <= (b3 - 60) * (b5 - 60) := Int.mul_nonneg hu3 hu5
  have hp45 : 0 <= (b4 - 60) * (b5 - 60) := Int.mul_nonneg hu4 hu5
  omega

theorem t11_gate_strict_monotone_slot1
    (a1 a2 b2 b3 b4 b5 : Int)
    (_h1 : 60 <= a1) (h12 : a1 < a2)
    (hb2 : 60 <= b2) (hb3 : 60 <= b3) (hb4 : 60 <= b4) (hb5 : 60 <= b5) :
    gemini4GateCore a2 b2 b3 b4 b5 - gemini4GateCore a1 b2 b3 b4 b5 >=
      25 * (a2 - a1) := by
  unfold gemini4GateCore
  dsimp
  have hsub : (a2 - 60) - (a1 - 60) = a2 - a1 := by omega
  have eq_diff : ∀ y : Int, (a2 - 60) * y - (a1 - 60) * y = (a2 - a1) * y := fun y => by
    rw [← Int.sub_mul, hsub]
  have hd2 : (a2 - a1) * (b2 - 60) >= 0 := Int.mul_nonneg (by omega) (by omega)
  have hd3 : (a2 - a1) * (b3 - 60) >= 0 := Int.mul_nonneg (by omega) (by omega)
  have hd4 : (a2 - a1) * (b4 - 60) >= 0 := Int.mul_nonneg (by omega) (by omega)
  have hd5 : (a2 - a1) * (b5 - 60) >= 0 := Int.mul_nonneg (by omega) (by omega)
  have eq2 := eq_diff (b2 - 60)
  have eq3 := eq_diff (b3 - 60)
  have eq4 := eq_diff (b4 - 60)
  have eq5 := eq_diff (b5 - 60)
  omega

theorem t12_gate_supermodular_second_diff
    (a1 a2 b1 b2 c3 c4 c5 : Int) :
    (gemini4GateCore a2 b2 c3 c4 c5 - gemini4GateCore a1 b2 c3 c4 c5) -
    (gemini4GateCore a2 b1 c3 c4 c5 - gemini4GateCore a1 b1 c3 c4 c5) =
      2 * ((a2 - a1) * (b2 - b1)) := by
  unfold gemini4GateCore
  dsimp
  have expand : ∀ x y : Int, (x - 60) * (y - 60) = x * y - 60 * x - 60 * y + 3600 := fun x y => by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have expand_prod : (a2 - a1) * (b2 - b1) = a2 * b2 - a2 * b1 - a1 * b2 + a1 * b1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  rw [expand a2 b2, expand a1 b2, expand a2 b1, expand a1 b1, expand_prod]
  omega

#print axioms t1_dec01_gemini25_silent_flash_blocked
#print axioms t2_dec15_argon_contributor_non_transfer_blocked
#print axioms t3_zero_cash_strict_never_bills
#print axioms t4_dec15_carbon_unbounded_thinking_blocked
#print axioms t5_neon_exact_three_quarters_of_carbon_numerator
#print axioms t6_neon_cost_le_carbon_cost
#print axioms t7_dec03_system_input_preserves_cache_20x
#print axioms t8_firecrawl_agent_2500_cap_and_lock80_sound
#print axioms t9_gate_below_floor_rejected
#print axioms t10_gate_active_box_lower_bound
#print axioms t11_gate_strict_monotone_slot1
#print axioms t12_gate_supermodular_second_diff

end DriftWatchGemini4ArgonDec15Soundness

-- CI-wired `--trust=0` inclusion of CoupledAgenticSearchJan2027 (CS01..CS14)
namespace DriftWatchCoupledAgenticSearchJan2027

inductive ExaEndpoint where
  | researchRetired
  | contents
  | searchLite
  | agentXHigh
  deriving DecidableEq, Repr

def tavilyProEscrowAdmit (settled escrowed : Nat) : Bool :=
  decide (settled + escrowed + 250 <= 800)

def exaEvaluate (ep : ExaEndpoint) (used pages views : Nat) : Bool × Nat × Nat :=
  match ep with
  | ExaEndpoint.researchRetired => (false, 410, 0)
  | ExaEndpoint.contents =>
      let v := if views == 0 then 1 else views
      let cost := pages * v * 1000
      if decide (used + cost <= 8000000) then (true, 200, cost) else (false, 429, cost)
  | ExaEndpoint.searchLite =>
      let cost := 4000 + pages * views * 1000
      if decide (used + cost <= 8000000) then (true, 200, cost) else (false, 429, cost)
  | ExaEndpoint.agentXHigh =>
      let cost := 1000000
      if decide (used + cost <= 8000000) then (true, 200, cost) else (false, 429, cost)

def fcInteractCredits (mins : Nat) (hasPrompt zdrEnabled : Bool) : Nat :=
  mins * ((if hasPrompt then 7 else 2) + (if zdrEnabled then 2 else 0))

def fcZdrHttpStatus
    (zdrEnabled teamZdrAuth isAgentFetch : Bool)
    (ageHours : Nat)
    (nonZdrSession replayNoUrl badOption : Bool) : Nat :=
  if !zdrEnabled then
    200
  else if !teamZdrAuth then
    403
  else if isAgentFetch && decide (24 < ageHours) then
    410
  else if nonZdrSession || replayNoUrl then
    409
  else if badOption then
    400
  else
    200

def fcAgentUsesFreeDailyRun (maxCredits runsUsed : Nat) (zdrEnabled : Bool) : Bool :=
  decide (maxCredits <= 2500) && decide (runsUsed < 5) && !zdrEnabled

def effectivePoolCapacity
    (recurring requiresCard zeroCardStrict : Bool)
    (lock80Cap lifeUsed curUsed : Nat) : Nat :=
  if zeroCardStrict && requiresCard then
    0
  else if recurring then
    lock80Cap - curUsed
  else
    lock80Cap - lifeUsed

def gemini38FlashNumeratorX2
    (nowEpoch uIn cIn outTok storeHr : Nat)
    (longCtx : Bool) : Nat :=
  let mult := if decide (1798761600 <= nowEpoch) then 2 else 1
  let inRate := (if longCtx then 2700000 else 1500000) * mult
  let outRate := (if longCtx then 13500000 else 7500000) * mult
  let cacheRate := 150000 * mult
  let storeRate := 1000000 * mult
  uIn * inRate + outTok * outRate + cIn * cacheRate + storeHr * storeRate

def gemini25ProAutoRouteNumeratorX2
    (nowEpoch uIn cIn outTok storeHr : Nat)
    (longCtx : Bool) : Option Nat :=
  if decide (1796083200 <= nowEpoch) then
    some (gemini38FlashNumeratorX2 nowEpoch uIn cIn outTok storeHr longCtx)
  else
    none

def gemini31TtsPreviewAllowed (nowEpoch : Nat) : Bool :=
  !decide (1797552000 <= nowEpoch)

def gate6ScoreBps (b1 b2 b3 b4 b5 b6 : Int) : Int :=
  if b1 < 0 || b1 > 100 || b2 < 0 || b2 > 100 || b3 < 0 || b3 > 100 ||
     b4 < 0 || b4 > 100 || b5 < 0 || b5 > 100 || b6 < 0 || b6 > 100 then
    -31000
  else if b1 < 60 || b2 < 60 || b3 < 60 || b4 < 60 || b5 < 60 || b6 < 60 then
    -27000
  else
    let u1 := b1 - 60
    let u2 := b2 - 60
    let u3 := b3 - 60
    let u4 := b4 - 60
    let u5 := b5 - 60
    let u6 := b6 - 60
    64000 + (22 * u1 + 20 * u2 + 18 * u3 + 16 * u4 + 14 * u5 + 20 * u6)
      + 2 * (u1 * u2 + u1 * u3 + u1 * u4 + u1 * u5 + u1 * u6 +
             u2 * u3 + u2 * u4 + u2 * u5 + u2 * u6 +
             u3 * u4 + u3 * u5 + u3 * u6 +
             u4 * u5 + u4 * u6 +
             u5 * u6)

theorem CS01_tavily_pro_escrow_bounds_all_realizations
    (avail esc settled c : Nat)
    (hcons : avail + esc + settled = 1000)
    (hadm : tavilyProEscrowAdmit settled esc = true)
    (hc : 15 <= c ∧ c <= 250) :
    settled + c <= 800 ∧
    (avail - 250 + (250 - c)) + esc + (settled + c) = 1000 :=
by
  unfold tavilyProEscrowAdmit at hadm
  simp at hadm
  omega

theorem CS02_tavily_concurrent_naive_min_breaches_1000
    (settled : Nat) (hs1 : 1 <= settled) (hs2 : settled <= 940) :
    settled + 4 * 15 <= 1000 ∧ settled + 4 * 250 > 1000 :=
by
  omega

theorem CS03_exa_research_retired_fail_closed_410 (used pages views : Nat) :
    exaEvaluate ExaEndpoint.researchRetired used pages views = (false, 410, 0) :=
by
  rfl

theorem CS04_exa_contents_multiview_exact_3x (pages : Nat) (_hp : 1 <= pages) :
    (exaEvaluate ExaEndpoint.contents 0 pages 3).2.2 = 3 * (pages * 1000) ∧
    (exaEvaluate ExaEndpoint.contents 0 pages 3).2.2 - (exaEvaluate ExaEndpoint.contents 0 pages 1).2.2 =
      2 * (pages * 1000) :=
by
  have h3 : (exaEvaluate ExaEndpoint.contents 0 pages 3).2.2 = pages * 3 * 1000 := by
    unfold exaEvaluate
    simp
    split <;> rfl
  have h1 : (exaEvaluate ExaEndpoint.contents 0 pages 1).2.2 = pages * 1 * 1000 := by
    unfold exaEvaluate
    simp
    split <;> rfl
  rw [h3, h1]
  omega

theorem CS05_firecrawl_interact_prompt_strictly_exceeds_code_only
    (mins : Nat) (zdr : Bool) (_hm : 1 <= mins) :
    fcInteractCredits mins true zdr - fcInteractCredits mins false zdr = 5 * mins ∧
    fcInteractCredits mins false zdr < fcInteractCredits mins true zdr :=
by
  cases zdr <;> simp [fcInteractCredits] <;> omega

theorem CS06_firecrawl_zdr_status_precedence_sound
    (age : Nat) (hage : 24 < age) :
    fcZdrHttpStatus true false false 0 false false false = 403 ∧
    fcZdrHttpStatus true true true age false false false = 410 ∧
    fcZdrHttpStatus true true false 0 true false false = 409 ∧
    fcZdrHttpStatus true true false 0 false false true = 400 ∧
    fcZdrHttpStatus true true false 0 false false false = 200 :=
by
  unfold fcZdrHttpStatus
  simp [hage]

theorem CS07_firecrawl_agent_above_2500_never_uses_free_daily_runs
    (maxCr runsUsed : Nat) (zdr : Bool) (hgt : 2500 < maxCr) :
    fcAgentUsesFreeDailyRun maxCr runsUsed zdr = false :=
by
  unfold fcAgentUsesFreeDailyRun
  have hle : ¬(maxCr <= 2500) := by omega
  simp [hle]

theorem CS08_serper_onetime_pool_zero_renewal_month2
    (lifeUsed : Nat) (hlife : 2000 <= lifeUsed) :
    effectivePoolCapacity false false true 2000 lifeUsed 0 = 0 ∧
    effectivePoolCapacity true false true 5332 lifeUsed 0 = 5332 :=
by
  unfold effectivePoolCapacity
  simp
  omega

theorem CS09_card_gated_trials_blocked_under_zero_card_strict
    (recurring : Bool) (cap lifeUsed curUsed : Nat) :
    effectivePoolCapacity recurring true true cap lifeUsed curUsed = 0 :=
by
  unfold effectivePoolCapacity
  simp

theorem CS10_gemini38_flash_jan2027_exact_2x_doubling
    (epPre epPost uIn cIn outTok storeHr : Nat) (longCtx : Bool)
    (hpre : epPre < 1798761600) (hpost : 1798761600 <= epPost) :
    gemini38FlashNumeratorX2 epPost uIn cIn outTok storeHr longCtx =
      2 * gemini38FlashNumeratorX2 epPre uIn cIn outTok storeHr longCtx :=
by
  have hnpre : ¬(1798761600 <= epPre) := by omega
  cases longCtx <;> unfold gemini38FlashNumeratorX2 <;> simp [hnpre, hpost] <;> omega

theorem CS11_gemini25_pro_autoroute_inherits_jan2027_doubling
    (epDec epJan uIn cIn outTok storeHr : Nat) (longCtx : Bool)
    (_hdec1 : 1796083200 <= epDec) (hdec2 : epDec < 1798761600)
    (hjan : 1798761600 <= epJan) :
    gemini25ProAutoRouteNumeratorX2 epJan uIn cIn outTok storeHr longCtx =
      some (2 * gemini38FlashNumeratorX2 epDec uIn cIn outTok storeHr longCtx) :=
by
  have hjanDec : 1796083200 <= epJan := by omega
  unfold gemini25ProAutoRouteNumeratorX2
  simp [hjanDec]
  exact CS10_gemini38_flash_jan2027_exact_2x_doubling epDec epJan uIn cIn outTok storeHr longCtx hdec2 hjan

theorem CS12_gemini31_tts_preview_sunset_dec18 (ep : Nat) (hep : 1797552000 <= ep) :
    gemini31TtsPreviewAllowed ep = false :=
by
  unfold gemini31TtsPreviewAllowed
  simp [hep]

theorem CS13_gate6_strict_supermodular_cross_diff
    (a1 a2 b1 b2 c3 c4 c5 c6 : Int)
    (ha : 60 <= a1 ∧ a1 < a2 ∧ a2 <= 100)
    (hb : 60 <= b1 ∧ b1 < b2 ∧ b2 <= 100)
    (hc : 60 <= c3 ∧ c3 <= 100 ∧ 60 <= c4 ∧ c4 <= 100 ∧
          60 <= c5 ∧ c5 <= 100 ∧ 60 <= c6 ∧ c6 <= 100) :
    gate6ScoreBps a2 b2 c3 c4 c5 c6 - gate6ScoreBps a1 b2 c3 c4 c5 c6 >
    gate6ScoreBps a2 b1 c3 c4 c5 c6 - gate6ScoreBps a1 b1 c3 c4 c5 c6 :=
by
  have h1 : ¬(a2 < 0 || a2 > 100 || b2 < 0 || b2 > 100 || c3 < 0 || c3 > 100 ||
              c4 < 0 || c4 > 100 || c5 < 0 || c5 > 100 || c6 < 0 || c6 > 100) := by simp; omega
  have h2 : ¬(a2 < 60 || b2 < 60 || c3 < 60 || c4 < 60 || c5 < 60 || c6 < 60) := by simp; omega
  have h3 : ¬(a1 < 0 || a1 > 100 || b2 < 0 || b2 > 100 || c3 < 0 || c3 > 100 ||
              c4 < 0 || c4 > 100 || c5 < 0 || c5 > 100 || c6 < 0 || c6 > 100) := by simp; omega
  have h4 : ¬(a1 < 60 || b2 < 60 || c3 < 60 || c4 < 60 || c5 < 60 || c6 < 60) := by simp; omega
  have h5 : ¬(a2 < 0 || a2 > 100 || b1 < 0 || b1 > 100 || c3 < 0 || c3 > 100 ||
              c4 < 0 || c4 > 100 || c5 < 0 || c5 > 100 || c6 < 0 || c6 > 100) := by simp; omega
  have h6 : ¬(a2 < 60 || b1 < 60 || c3 < 60 || c4 < 60 || c5 < 60 || c6 < 60) := by simp; omega
  have h7 : ¬(a1 < 0 || a1 > 100 || b1 < 0 || b1 > 100 || c3 < 0 || c3 > 100 ||
              c4 < 0 || c4 > 100 || c5 < 0 || c5 > 100 || c6 < 0 || c6 > 100) := by simp; omega
  have h8 : ¬(a1 < 60 || b1 < 60 || c3 < 60 || c4 < 60 || c5 < 60 || c6 < 60) := by simp; omega
  unfold gate6ScoreBps
  simp [h1, h2, h3, h4, h5, h6, h7, h8]
  have hpos : 0 < (a2 - a1) * (b2 - b1) := Int.mul_pos (by omega) (by omega)
  have expand : ∀ x y : Int, (x - 60) * (y - 60) = x * y - 60 * x - 60 * y + 3600 := fun x y => by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have expand_prod : (a2 - a1) * (b2 - b1) = a2 * b2 - a2 * b1 - a1 * b2 + a1 * b1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have hid :
    (64000 + (22 * (a2 - 60) + 20 * (b2 - 60) + 18 * (c3 - 60) + 16 * (c4 - 60) + 14 * (c5 - 60) + 20 * (c6 - 60)) +
      2 * ((a2 - 60) * (b2 - 60) + (a2 - 60) * (c3 - 60) + (a2 - 60) * (c4 - 60) + (a2 - 60) * (c5 - 60) + (a2 - 60) * (c6 - 60) +
           (b2 - 60) * (c3 - 60) + (b2 - 60) * (c4 - 60) + (b2 - 60) * (c5 - 60) + (b2 - 60) * (c6 - 60) +
           (c3 - 60) * (c4 - 60) + (c3 - 60) * (c5 - 60) + (c3 - 60) * (c6 - 60) +
           (c4 - 60) * (c5 - 60) + (c4 - 60) * (c6 - 60) + (c5 - 60) * (c6 - 60)) -
     (64000 + (22 * (a1 - 60) + 20 * (b2 - 60) + 18 * (c3 - 60) + 16 * (c4 - 60) + 14 * (c5 - 60) + 20 * (c6 - 60)) +
      2 * ((a1 - 60) * (b2 - 60) + (a1 - 60) * (c3 - 60) + (a1 - 60) * (c4 - 60) + (a1 - 60) * (c5 - 60) + (a1 - 60) * (c6 - 60) +
           (b2 - 60) * (c3 - 60) + (b2 - 60) * (c4 - 60) + (b2 - 60) * (c5 - 60) + (b2 - 60) * (c6 - 60) +
           (c3 - 60) * (c4 - 60) + (c3 - 60) * (c5 - 60) + (c3 - 60) * (c6 - 60) +
           (c4 - 60) * (c5 - 60) + (c4 - 60) * (c6 - 60) + (c5 - 60) * (c6 - 60)))) -
    ((64000 + (22 * (a2 - 60) + 20 * (b1 - 60) + 18 * (c3 - 60) + 16 * (c4 - 60) + 14 * (c5 - 60) + 20 * (c6 - 60)) +
      2 * ((a2 - 60) * (b1 - 60) + (a2 - 60) * (c3 - 60) + (a2 - 60) * (c4 - 60) + (a2 - 60) * (c5 - 60) + (a2 - 60) * (c6 - 60) +
           (b1 - 60) * (c3 - 60) + (b1 - 60) * (c4 - 60) + (b1 - 60) * (c5 - 60) + (b1 - 60) * (c6 - 60) +
           (c3 - 60) * (c4 - 60) + (c3 - 60) * (c5 - 60) + (c3 - 60) * (c6 - 60) +
           (c4 - 60) * (c5 - 60) + (c4 - 60) * (c6 - 60) + (c5 - 60) * (c6 - 60))) -
     (64000 + (22 * (a1 - 60) + 20 * (b1 - 60) + 18 * (c3 - 60) + 16 * (c4 - 60) + 14 * (c5 - 60) + 20 * (c6 - 60)) +
      2 * ((a1 - 60) * (b1 - 60) + (a1 - 60) * (c3 - 60) + (a1 - 60) * (c4 - 60) + (a1 - 60) * (c5 - 60) + (a1 - 60) * (c6 - 60) +
           (b1 - 60) * (c3 - 60) + (b1 - 60) * (c4 - 60) + (b1 - 60) * (c5 - 60) + (b1 - 60) * (c6 - 60) +
           (c3 - 60) * (c4 - 60) + (c3 - 60) * (c5 - 60) + (c3 - 60) * (c6 - 60) +
           (c4 - 60) * (c5 - 60) + (c4 - 60) * (c6 - 60) + (c5 - 60) * (c6 - 60)))) =
      2 * ((a2 - a1) * (b2 - b1)) := by
    rw [expand a2 b2, expand a1 b2, expand a2 b1, expand a1 b1, expand_prod]
    omega
  omega

theorem CS14_gate6_fail_closed_out_of_domain_and_below_floor
    (b1 b2 b3 b4 b5 b6 : Int) (hneg : b3 < 0)
    (f1 f2 f3 f4 f5 f6 : Int)
    (hf : 0 <= f1 ∧ f1 < 60 ∧ 60 <= f2 ∧ f2 <= 100 ∧ 60 <= f3 ∧ f3 <= 100 ∧
          60 <= f4 ∧ f4 <= 100 ∧ 60 <= f5 ∧ f5 <= 100 ∧ 60 <= f6 ∧ f6 <= 100) :
    gate6ScoreBps b1 b2 b3 b4 b5 b6 = -31000 ∧
    gate6ScoreBps f1 f2 f3 f4 f5 f6 = -27000 :=
by
  constructor
  · unfold gate6ScoreBps
    have hc1 : (b1 < 0 || b1 > 100 || b2 < 0 || b2 > 100 || b3 < 0 || b3 > 100 ||
                b4 < 0 || b4 > 100 || b5 < 0 || b5 > 100 || b6 < 0 || b6 > 100) = true := by
      simp [hneg]
    simp [hc1]
  · unfold gate6ScoreBps
    have hc2 : ¬(f1 < 0 || f1 > 100 || f2 < 0 || f2 > 100 || f3 < 0 || f3 > 100 ||
                 f4 < 0 || f4 > 100 || f5 < 0 || f5 > 100 || f6 < 0 || f6 > 100) := by simp; omega
    have hc3 : (f1 < 60 || f2 < 60 || f3 < 60 || f4 < 60 || f5 < 60 || f6 < 60) = true := by
      have hf1 : f1 < 60 := hf.2.1
      simp [hf1]
    simp [hc2, hc3]

#print axioms CS01_tavily_pro_escrow_bounds_all_realizations
#print axioms CS02_tavily_concurrent_naive_min_breaches_1000
#print axioms CS03_exa_research_retired_fail_closed_410
#print axioms CS04_exa_contents_multiview_exact_3x
#print axioms CS05_firecrawl_interact_prompt_strictly_exceeds_code_only
#print axioms CS06_firecrawl_zdr_status_precedence_sound
#print axioms CS07_firecrawl_agent_above_2500_never_uses_free_daily_runs
#print axioms CS08_serper_onetime_pool_zero_renewal_month2
#print axioms CS09_card_gated_trials_blocked_under_zero_card_strict
#print axioms CS10_gemini38_flash_jan2027_exact_2x_doubling
#print axioms CS11_gemini25_pro_autoroute_inherits_jan2027_doubling
#print axioms CS12_gemini31_tts_preview_sunset_dec18
#print axioms CS13_gate6_strict_supermodular_cross_diff
#print axioms CS14_gate6_fail_closed_out_of_domain_and_below_floor

end DriftWatchCoupledAgenticSearchJan2027

-- CI-wired `--trust=0` inclusion of VerifierArenaQuotaSoundness (VA01..VA10)
namespace DriftWatchVerifierArenaQuotaSoundness

def delphiConsumedSlots (explicitKey : Bool) (retries : Nat) : Nat :=
  if explicitKey then 1 else 1 + retries

def delphiEffectiveJudged (forCount againstCount : Nat) (dirLock : Bool) : Nat :=
  if dirLock then
    if againstCount == 0 then forCount else 0
  else
    if decide (0 < forCount) && decide (0 < againstCount) then 0 else forCount + againstCount

def admitBetterCodesBundle
    (files maxFileB totalB concImports : Nat)
    (elabAsyncFalse : Bool) : Bool :=
  decide (1 <= files) &&
  decide (files <= 1000) &&
  decide (maxFileB <= 8388608) &&
  decide (totalB <= 16777216) &&
  decide ((if elabAsyncFalse then 1 else concImports) * 3072 <= 24576)

def orbitPencilCodewordDeg (B u r : Nat) : Nat :=
  (B - 1) + (u - r - 3) * B

def orbitPencilCollisionCard (B u : Nat) : Nat :=
  u * B + (B - 1)

def admitCompetitionInference
    (retainsData transductiveBatch mitLicense : Bool)
    (dailyUsed : Nat) : Bool :=
  (!retainsData) && (!transductiveBatch) && mitLicense && decide (dailyUsed < 3)

def arenaGate6Bps (b1 b2 b3 b4 b5 b6 : Int) : Int :=
  if b1 < 0 || b1 > 100 || b2 < 0 || b2 > 100 || b3 < 0 || b3 > 100 ||
     b4 < 0 || b4 > 100 || b5 < 0 || b5 > 100 || b6 < 0 || b6 > 100 then
    -31000
  else if b1 < 60 || b2 < 60 || b3 < 60 || b4 < 60 || b5 < 60 || b6 < 60 then
    -27000
  else
    let u1 := b1 - 60
    let u2 := b2 - 60
    let u3 := b3 - 60
    let u4 := b4 - 60
    let u5 := b5 - 60
    let u6 := b6 - 60
    64500 + (24 * u1 + 21 * u2 + 19 * u3 + 17 * u4 + 15 * u5 + 19 * u6)
      + 2 * (u1 * u2 + u1 * u3 + u1 * u4 + u1 * u5 + u1 * u6 +
             u2 * u3 + u2 * u4 + u2 * u5 + u2 * u6 +
             u3 * u4 + u3 * u5 + u3 * u6 +
             u4 * u5 + u4 * u6 +
             u5 * u6)

theorem VA01_delphi_three_markets_insufficient_for_ten
    (m1 m2 m3 : Nat) (h1 : m1 <= 3) (h2 : m2 <= 3) (h3 : m3 <= 3) :
    m1 + m2 + m3 < 10 := by
  omega

theorem VA02_delphi_pigeonhole_min_four_markets
    (k total : Nat) (hcap : total <= 3 * k) (hmin : 10 <= total) :
    4 <= k := by
  omega

theorem VA03_delphi_idempotency_key_prevents_retry_slot_burn
    (retries : Nat) (hr : 1 <= retries) :
    delphiConsumedSlots true retries = 1 ∧
    2 <= delphiConsumedSlots false retries ∧
    delphiConsumedSlots false retries - delphiConsumedSlots true retries = retries := by
  unfold delphiConsumedSlots
  simp
  omega

theorem VA04_delphi_directional_lock_prevents_self_cancellation
    (forCount againstCount : Nat) (hf : 1 <= forCount) (ha : 1 <= againstCount) :
    delphiEffectiveJudged forCount againstCount false = 0 ∧
    delphiEffectiveJudged forCount 0 true = forCount := by
  unfold delphiEffectiveJudged
  have hfp : 0 < forCount := by omega
  have hap : 0 < againstCount := by omega
  simp [hfp, hap]

theorem VA05_better_codes_envelope_soundness
    (files maxFileB totalB concImports : Nat) (elabAsyncFalse : Bool)
    (hadm : admitBetterCodesBundle files maxFileB totalB concImports elabAsyncFalse = true) :
    files <= 1000 ∧ maxFileB <= 8388608 ∧ totalB <= 16777216 ∧
    (elabAsyncFalse = false -> concImports <= 8) := by
  unfold admitBetterCodesBundle at hadm
  cases elabAsyncFalse
  · simp at hadm ⊢
    omega
  · simp at hadm ⊢
    omega

theorem VA06_orbit_pencil_codeword_degree_fits_half_domain
    (B M u r : Nat)
    (_hB : 1 <= B) (hM : 2 <= M) (hEven : M % 2 = 0)
    (hGrid : M * B = 262144)
    (hUr : 3 + r <= u ∧ u <= r + (M / 2 + 2)) :
    orbitPencilCodewordDeg B u r <= 131071 := by
  unfold orbitPencilCodewordDeg
  have hq : u - r - 3 <= M / 2 - 1 := by omega
  have hmul : (u - r - 3) * B <= (M / 2 - 1) * B := Nat.mul_le_mul_right B hq
  have hhalf : M / 2 * 2 = M := by omega
  have hprod : (M / 2) * B = 131072 := by
    have h2 : 2 * ((M / 2) * B) = 262144 := by
      calc
        2 * ((M / 2) * B) = ((M / 2) * 2) * B := by
          rw [Nat.mul_comm 2 ((M / 2) * B), Nat.mul_assoc, Nat.mul_comm B 2, ← Nat.mul_assoc]
        _ = M * B := by rw [hhalf]
        _ = 262144 := hGrid
    omega
  have hBle : B <= (M / 2) * B := Nat.le_mul_of_pos_left B (by omega)
  have hexp : (M / 2 - 1) * B = (M / 2) * B - B := by
    rw [Nat.sub_mul, Nat.one_mul]
  rw [hexp, hprod] at hmul
  rw [hprod] at hBle
  omega

theorem VA07_orbit_pencil_strict_monotone_in_fibres
    (B u1 u2 : Nat) (hB : 2 <= B) (hu : u1 < u2)
    (hCap : orbitPencilCollisionCard B u2 <= 262144) :
    orbitPencilCollisionCard B u1 < orbitPencilCollisionCard B u2 ∧
    262144 - orbitPencilCollisionCard B u2 < 262144 - orbitPencilCollisionCard B u1 := by
  unfold orbitPencilCollisionCard at *
  have hdiff : 1 <= u2 - u1 := by omega
  have hmul : B <= (u2 - u1) * B := by
    have hm := Nat.mul_le_mul_right B hdiff
    simpa using hm
  have hsub : (u2 - u1) * B = u2 * B - u1 * B := Nat.sub_mul u2 u1 B
  omega

theorem VA08_competition_inference_firewall_fail_closed
    (transd mit : Bool) (dailyUsed : Nat) :
    admitCompetitionInference true transd mit dailyUsed = false ∧
    admitCompetitionInference false true mit dailyUsed = false ∧
    admitCompetitionInference false false false dailyUsed = false ∧
    admitCompetitionInference false false true 3 = false ∧
    admitCompetitionInference false false true 2 = true := by
  unfold admitCompetitionInference
  simp

theorem VA09_arena_gate6_strict_supermodular_cross_diff
    (a1 a2 b1 b2 c3 c4 c5 c6 : Int)
    (ha : 60 <= a1 ∧ a1 < a2 ∧ a2 <= 100)
    (hb : 60 <= b1 ∧ b1 < b2 ∧ b2 <= 100)
    (hc : 60 <= c3 ∧ c3 <= 100 ∧ 60 <= c4 ∧ c4 <= 100 ∧
          60 <= c5 ∧ c5 <= 100 ∧ 60 <= c6 ∧ c6 <= 100) :
    arenaGate6Bps a2 b2 c3 c4 c5 c6 - arenaGate6Bps a1 b2 c3 c4 c5 c6 >
    arenaGate6Bps a2 b1 c3 c4 c5 c6 - arenaGate6Bps a1 b1 c3 c4 c5 c6 := by
  have h1 : ¬(a2 < 0 || a2 > 100 || b2 < 0 || b2 > 100 || c3 < 0 || c3 > 100 ||
              c4 < 0 || c4 > 100 || c5 < 0 || c5 > 100 || c6 < 0 || c6 > 100) := by simp; omega
  have h2 : ¬(a2 < 60 || b2 < 60 || c3 < 60 || c4 < 60 || c5 < 60 || c6 < 60) := by simp; omega
  have h3 : ¬(a1 < 0 || a1 > 100 || b2 < 0 || b2 > 100 || c3 < 0 || c3 > 100 ||
              c4 < 0 || c4 > 100 || c5 < 0 || c5 > 100 || c6 < 0 || c6 > 100) := by simp; omega
  have h4 : ¬(a1 < 60 || b2 < 60 || c3 < 60 || c4 < 60 || c5 < 60 || c6 < 60) := by simp; omega
  have h5 : ¬(a2 < 0 || a2 > 100 || b1 < 0 || b1 > 100 || c3 < 0 || c3 > 100 ||
              c4 < 0 || c4 > 100 || c5 < 0 || c5 > 100 || c6 < 0 || c6 > 100) := by simp; omega
  have h6 : ¬(a2 < 60 || b1 < 60 || c3 < 60 || c4 < 60 || c5 < 60 || c6 < 60) := by simp; omega
  have h7 : ¬(a1 < 0 || a1 > 100 || b1 < 0 || b1 > 100 || c3 < 0 || c3 > 100 ||
              c4 < 0 || c4 > 100 || c5 < 0 || c5 > 100 || c6 < 0 || c6 > 100) := by simp; omega
  have h8 : ¬(a1 < 60 || b1 < 60 || c3 < 60 || c4 < 60 || c5 < 60 || c6 < 60) := by simp; omega
  unfold arenaGate6Bps
  simp [h1, h2, h3, h4, h5, h6, h7, h8]
  have hpos : 0 < (a2 - a1) * (b2 - b1) := Int.mul_pos (by omega) (by omega)
  have expand : ∀ x y : Int, (x - 60) * (y - 60) = x * y - 60 * x - 60 * y + 3600 := fun x y => by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have expand_prod : (a2 - a1) * (b2 - b1) = a2 * b2 - a2 * b1 - a1 * b2 + a1 * b1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have hid :
    (64500 + (24 * (a2 - 60) + 21 * (b2 - 60) + 19 * (c3 - 60) + 17 * (c4 - 60) + 15 * (c5 - 60) + 19 * (c6 - 60)) +
      2 * ((a2 - 60) * (b2 - 60) + (a2 - 60) * (c3 - 60) + (a2 - 60) * (c4 - 60) + (a2 - 60) * (c5 - 60) + (a2 - 60) * (c6 - 60) +
           (b2 - 60) * (c3 - 60) + (b2 - 60) * (c4 - 60) + (b2 - 60) * (c5 - 60) + (b2 - 60) * (c6 - 60) +
           (c3 - 60) * (c4 - 60) + (c3 - 60) * (c5 - 60) + (c3 - 60) * (c6 - 60) +
           (c4 - 60) * (c5 - 60) + (c4 - 60) * (c6 - 60) + (c5 - 60) * (c6 - 60)) -
     (64500 + (24 * (a1 - 60) + 21 * (b2 - 60) + 19 * (c3 - 60) + 17 * (c4 - 60) + 15 * (c5 - 60) + 19 * (c6 - 60)) +
      2 * ((a1 - 60) * (b2 - 60) + (a1 - 60) * (c3 - 60) + (a1 - 60) * (c4 - 60) + (a1 - 60) * (c5 - 60) + (a1 - 60) * (c6 - 60) +
           (b2 - 60) * (c3 - 60) + (b2 - 60) * (c4 - 60) + (b2 - 60) * (c5 - 60) + (b2 - 60) * (c6 - 60) +
           (c3 - 60) * (c4 - 60) + (c3 - 60) * (c5 - 60) + (c3 - 60) * (c6 - 60) +
           (c4 - 60) * (c5 - 60) + (c4 - 60) * (c6 - 60) + (c5 - 60) * (c6 - 60)))) -
    ((64500 + (24 * (a2 - 60) + 21 * (b1 - 60) + 19 * (c3 - 60) + 17 * (c4 - 60) + 15 * (c5 - 60) + 19 * (c6 - 60)) +
      2 * ((a2 - 60) * (b1 - 60) + (a2 - 60) * (c3 - 60) + (a2 - 60) * (c4 - 60) + (a2 - 60) * (c5 - 60) + (a2 - 60) * (c6 - 60) +
           (b1 - 60) * (c3 - 60) + (b1 - 60) * (c4 - 60) + (b1 - 60) * (c5 - 60) + (b1 - 60) * (c6 - 60) +
           (c3 - 60) * (c4 - 60) + (c3 - 60) * (c5 - 60) + (c3 - 60) * (c6 - 60) +
           (c4 - 60) * (c5 - 60) + (c4 - 60) * (c6 - 60) + (c5 - 60) * (c6 - 60))) -
     (64500 + (24 * (a1 - 60) + 21 * (b1 - 60) + 19 * (c3 - 60) + 17 * (c4 - 60) + 15 * (c5 - 60) + 19 * (c6 - 60)) +
      2 * ((a1 - 60) * (b1 - 60) + (a1 - 60) * (c3 - 60) + (a1 - 60) * (c4 - 60) + (a1 - 60) * (c5 - 60) + (a1 - 60) * (c6 - 60) +
           (b1 - 60) * (c3 - 60) + (b1 - 60) * (c4 - 60) + (b1 - 60) * (c5 - 60) + (b1 - 60) * (c6 - 60) +
           (c3 - 60) * (c4 - 60) + (c3 - 60) * (c5 - 60) + (c3 - 60) * (c6 - 60) +
           (c4 - 60) * (c5 - 60) + (c4 - 60) * (c6 - 60) + (c5 - 60) * (c6 - 60)))) =
      2 * ((a2 - a1) * (b2 - b1)) := by
    rw [expand a2 b2, expand a1 b2, expand a2 b1, expand a1 b1, expand_prod]
    omega
  omega

theorem VA10_arena_gate6_fail_closed_out_of_domain_and_below_floor
    (b1 b2 b3 b4 b5 b6 : Int) (hneg : b2 < 0)
    (f1 f2 f3 f4 f5 f6 : Int)
    (hf : 0 <= f1 ∧ f1 < 60 ∧ 60 <= f2 ∧ f2 <= 100 ∧ 60 <= f3 ∧ f3 <= 100 ∧
          60 <= f4 ∧ f4 <= 100 ∧ 60 <= f5 ∧ f5 <= 100 ∧ 60 <= f6 ∧ f6 <= 100) :
    arenaGate6Bps b1 b2 b3 b4 b5 b6 = -31000 ∧
    arenaGate6Bps f1 f2 f3 f4 f5 f6 = -27000 := by
  constructor
  · unfold arenaGate6Bps
    have hc1 : (b1 < 0 || b1 > 100 || b2 < 0 || b2 > 100 || b3 < 0 || b3 > 100 ||
                b4 < 0 || b4 > 100 || b5 < 0 || b5 > 100 || b6 < 0 || b6 > 100) = true := by
      simp [hneg]
    simp [hc1]
  · unfold arenaGate6Bps
    have hc2 : ¬(f1 < 0 || f1 > 100 || f2 < 0 || f2 > 100 || f3 < 0 || f3 > 100 ||
                 f4 < 0 || f4 > 100 || f5 < 0 || f5 > 100 || f6 < 0 || f6 > 100) := by simp; omega
    have hc3 : (f1 < 60 || f2 < 60 || f3 < 60 || f4 < 60 || f5 < 60 || f6 < 60) = true := by
      have hf1 : f1 < 60 := hf.2.1
      simp [hf1]
    simp [hc2, hc3]

#print axioms VA01_delphi_three_markets_insufficient_for_ten
#print axioms VA02_delphi_pigeonhole_min_four_markets
#print axioms VA03_delphi_idempotency_key_prevents_retry_slot_burn
#print axioms VA04_delphi_directional_lock_prevents_self_cancellation
#print axioms VA05_better_codes_envelope_soundness
#print axioms VA06_orbit_pencil_codeword_degree_fits_half_domain
#print axioms VA07_orbit_pencil_strict_monotone_in_fibres
#print axioms VA08_competition_inference_firewall_fail_closed
#print axioms VA09_arena_gate6_strict_supermodular_cross_diff
#print axioms VA10_arena_gate6_fail_closed_out_of_domain_and_below_floor

end DriftWatchVerifierArenaQuotaSoundness
