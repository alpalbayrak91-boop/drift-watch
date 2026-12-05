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
10. `t13_redirect_target_idempotent`, `t14_jan01_flash_paid_numerator_exact_double`,
    `t15_firecrawl_lockdown_waives_zdr_and_miss_is_unit`, `t16_openrouter_expiration_fail_closed`:
    Genisletilmis model kumesinde kanonik yonlendirme hedefinin tam es-kuvvetliligi (idempotence),
    2027-01-01 sonrasi ucretli Gemini 3.8/3.6 Flash tarife payinin 2 kat ozdesligi,
    Firecrawl `lockdown = true` kipinde `+1` ZDR ek ucretinin muaf tutulmasi ve onbellek
    iskasinda (`cacheHit = false`) sayfa basi `1` kredi kesilmesi, ve OpenRouter `expiration_date`
    kesiminde fail-closed engel.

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

inductive ExtendedModelReq where
  | gemini25Pro
  | gemini25Flash
  | gemini38Flash
  | gemini35FlashLite
  | gemini4Hydrogen
  | gemini4Argon
  | gemini4Carbon
  | gemini4Neon
  deriving Repr, DecidableEq

def canonicalRedirectTarget (m : ExtendedModelReq) (nowEp : Nat) : ExtendedModelReq :=
  match m with
  | .gemini25Pro =>
      if decide (nov30IntroEndEpoch <= nowEp) then .gemini38Flash else .gemini25Pro
  | .gemini25Flash =>
      if decide (nov30IntroEndEpoch <= nowEp) then .gemini35FlashLite else .gemini25Flash
  | .gemini4Argon =>
      if decide (dec15ArgonRedirectEpoch <= nowEp) then .gemini4Carbon else .gemini4Argon
  | other => other

theorem t13_redirect_target_idempotent
    (m : ExtendedModelReq) (nowEp : Nat) :
    canonicalRedirectTarget (canonicalRedirectTarget m nowEp) nowEp =
      canonicalRedirectTarget m nowEp := by
  cases m with
  | gemini25Pro =>
      by_cases h : nov30IntroEndEpoch <= nowEp <;> simp [canonicalRedirectTarget, h]
  | gemini25Flash =>
      by_cases h : nov30IntroEndEpoch <= nowEp <;> simp [canonicalRedirectTarget, h]
  | gemini4Argon =>
      by_cases h : dec15ArgonRedirectEpoch <= nowEp <;> simp [canonicalRedirectTarget, h]
  | gemini38Flash => rfl
  | gemini35FlashLite => rfl
  | gemini4Hydrogen => rfl
  | gemini4Carbon => rfl
  | gemini4Neon => rfl

def flashPreJan01Numerator (uIn cIn outTok : Nat) : Nat :=
  250000 * uIn + 25000 * cIn + 1500000 * outTok

def flashPostJan01Numerator (uIn cIn outTok : Nat) : Nat :=
  500000 * uIn + 50000 * cIn + 3000000 * outTok

theorem t14_jan01_flash_paid_numerator_exact_double
    (uIn cIn outTok : Nat) :
    flashPostJan01Numerator uIn cIn outTok = 2 * flashPreJan01Numerator uIn cIn outTok := by
  unfold flashPostJan01Numerator flashPreJan01Numerator
  omega

def v2ScrapeLockdownCredits
    (pages : Nat) (json lockdown pii inj zdr cacheHit : Bool) : Nat :=
  if lockdown && !cacheHit then
    pages
  else
    let addons :=
      (if json then 1 else 0) +
      (if lockdown then 1 else 0) +
      (if inj then 1 else 0) +
      (if pii then 1 else 0)
    let zdrSurcharge := if zdr && !lockdown then 1 else 0
    pages * (1 + 4 * addons + zdrSurcharge)

theorem t15_firecrawl_lockdown_waives_zdr_and_miss_is_unit
    (pages : Nat) (json pii inj zdr : Bool) :
    v2ScrapeLockdownCredits pages json true pii inj true true =
      v2ScrapeLockdownCredits pages json true pii inj false true ∧
    v2ScrapeLockdownCredits pages json true pii inj zdr false = pages := by
  unfold v2ScrapeLockdownCredits
  simp

def openRouterNotExpired (hasExp : Bool) (expDay nowDay : Nat) : Bool :=
  if hasExp && decide (expDay <= nowDay) then false else true

theorem t16_openrouter_expiration_fail_closed
    (expDay nowDay : Nat) (hExp : expDay <= nowDay) :
    openRouterNotExpired true expDay nowDay = false := by
  unfold openRouterNotExpired
  simp [hExp]

#print axioms t13_redirect_target_idempotent
#print axioms t14_jan01_flash_paid_numerator_exact_double
#print axioms t15_firecrawl_lockdown_waives_zdr_and_miss_is_unit
#print axioms t16_openrouter_expiration_fail_closed

end DriftWatchGemini4ArgonDec15Soundness
