-- SPDX-FileCopyrightText: 2026 Alp Albayrak
-- SPDX-License-Identifier: MIT
/-!
# DriftWatchFrontierContextTokenizerCliffSoundness

## NEYI KANITLAR (What This File Proves — Pure `Init` Lean 4, `--trust=0`, Zero `sorry`)
Bu dosya yalniz standart `Init` aritmetigi kullanarak (sifir `sorry`, sifir nokta-bazli taktik,
tum teoremlerde evrensel niceleyiciler ile) Aralik 2026 Anthropic + OpenAI sinir-model baglam
ucurumu, Claude 4.7+ tokenizer sismesi, 1 Mart 2027 OpenAI Ultrafast 3x->6x sicramasi, Anthropic
harcama tavani uclu ayrimi ve HTTP 200 `iocaine` crawler-tarpit zehirlenme korumasini kapsayan
12 teoremi (`FC01..FC12`) kanitlar:
1. `FC01_haiku55_above_100k_exact_5x_all_buckets`: Toplam istem uzunlugu `100000` jetonu astiginda
   Claude Haiku 5.5 nano-USD maliyetinin 5 kovada birden tam `5x` katlandigini.
2. `FC02_cache_read_decouples_itpm_from_100k_billing_cliff`: `cacheRead` jetonlari `ITPM` hiz
   sinirinda `0` sayilirken fatura esiginde tam sayildigi icin, `ITPM` altinda kalan bir cagrinin
   yine de `> 100000` `5x` Haiku 5.5 ucurumuna dusebildigini.
3. `FC03_claude47_tokenizer_inflation_crosses_100k_cliff`: Claude 4.7+ `1.30x` (`ceil(130*n/100)`)
   tokenizer sismesi altinda `76924 <= legacyTok` olan her eski istemin arac yuku `0` iken bile
   `100000` esigini asip `5x` dilimine girdigini (`browser_toolset` `7016` ile `71527` ustu).
4. `FC04_inference_geo_us_fail_closed_pre46_and_exact_1_1x`: `inference_geo = us` seceneginin
   Claude 4.6 oncesi modellerde `HTTP 400` (`0` fatura) ile reddedildigini, `>= 4.6` modellerde
   ise tam `11 / 10` (`10 * geoCost = 11 * baseCost`) carpani uyguladigini.
5. `FC05_managed_agents_idle_zero_and_batch_rejected`: Claude Managed Agents oturumlarinda
   `idle`/`rescheduling` durumlarinin `0` mikro-USD yazdigini ve `Batch` kipinin reddedildigini.
6. `FC06_anthropic_spend_cap_tristate_quarantine_non_retryable`: `HTTP 429`
   `enforced_spend_limit_reached` (kurumsal aylik tavan) ve `HTTP 400` kullanici harcama limitinin
   gecici hiz sinirindan ayrilarak `retryable = false` karantinaya alindigini.
7. `FC07_openai_above_272k_asymmetric_2x_input_1_5x_output`: OpenAI GPT-6.x modellerinde
   `272000 < totalIn` oldugunda tum istekte girdinin `2x`, ciktinin `1.5x` (`4*in + 3*out` / `2`)
   carpan aldigini.
8. `FC08_openai_gpt62_flex_blocked_and_specialized_gt272k_rejected`: `gpt-6.2-astra` / `gpt-6.2-sol`
   icin `Flex` kipinin ve `> 272000` baglamda uzman modellerin (`gpt-5.6-cyber`,
   `gpt-rosalind-research`) fail-closed reddedildigini.
9. `FC09_openai_ultrafast_march2027_exact_doubling_3x_to_6x`: `1803888000` UTC (`2027-03-01` PST)
   esiginde OpenAI `Ultrafast` maliyetinin `3x` Standard degerinden tam `6x` (`2` kati) degerine
   sicradigini.
10. `FC10_tarpit_http200_html_or_302_rejected_fail_closed`: JSON beklenen yarisma/API uclarinda
    `HTTP 200 text/html`, `iocaine` isaretcisi veya `HTTP 302` yonlendirmesinin zehirli kabul
    edilip fail-closed reddedildigini.
11. `FC11_zero_cash_voucher_preflight_soundness`: `zeroCashStrict = true` iken kupon bakiyesini
    asan hicbir cagrinin onaylanmadigini (`committedMicroUsd = 0`) ve onaylanan her cagrida
    `committedMicroUsd <= voucherMicroUsd` korundugunu.
12. `FC12_frontier_cliff_gate6_sound_monotone_supermodular`: 6-boyutlu hazirlik operatorunun
    tanim disinda `-31000`, `< 60` taban altinda `-27000`, `[60..100]^6` kutusunda `>= 65000`
    verdigini ve tam `2 * ((a2 - a1) * (b2 - b1))` supermoduler ikinci fark ozdesligini.

## NEYI KANITLAMAZ (What This File Does NOT Prove — Honest Scope Boundary)
1. Bu dosya Lean 4 icindeki **aritmetik karar modelini** kanitlar; Python calisma zamani
   (`src/drift_watch/frontier_context_tokenizer_cliff_guard.py`) ile denklik derleyici kanitiyla
   degil, `tests/test_frontier_context_tokenizer_cliff_guard.py` icindeki birim ve ozellik
   testleriyle dogrulanir.
2. Saglayici tarife sabitleri ve tarih esikleri (`100K`, `272K`, `2027-03-01`, `1.30x`) 2026-12-05
   tarihli resmi Anthropic ve OpenAI belgelerinden alinan dissal ampirik girdilerdir.
-/

namespace DriftWatchFrontierContextTokenizerCliffSoundness

def haiku55CliffTokens : Nat := 100000
def openaiLongContextTokens : Nat := 272000
def openaiUltrafast6xEpochUtc : Nat := 1803888000

def haiku55ShortBaseNanoUsd (uIn w5m w1h cRead toolTok outTok : Nat) : Nat :=
  100 * (uIn + toolTok) + 125 * w5m + 200 * w1h + 10 * cRead + 500 * outTok

def haiku55BillableNanoUsd (uIn w5m w1h cRead toolTok outTok : Nat) : Nat :=
  let promptLen := uIn + w5m + w1h + cRead + toolTok
  if haiku55CliffTokens < promptLen then
    500 * (uIn + toolTok) + 625 * w5m + 1000 * w1h + 50 * cRead + 2500 * outTok
  else
    haiku55ShortBaseNanoUsd uIn w5m w1h cRead toolTok outTok

def anthropicItpmCount (uIn w5m w1h _cRead toolTok : Nat) : Nat :=
  uIn + w5m + w1h + toolTok

def claude47InflatedTokens (legacyTok : Nat) : Nat :=
  (legacyTok * 130 + 99) / 100

def evalInferenceGeoUs (supports46 : Bool) (isUsGeo : Bool) (baseNum : Nat) : Bool × Nat × Nat :=
  if !isUsGeo then
    (true, 200, 10 * baseNum)
  else if !supports46 then
    (false, 400, 0)
  else
    (true, 200, 11 * baseNum)

inductive ManagedSessionPhase where
  | running
  | idle
  | rescheduling
  deriving DecidableEq, Repr

def managedAgentPhaseMicroUsd (isBatch : Bool) (phase : ManagedSessionPhase) (hours : Nat) : Option Nat :=
  if isBatch then
    none
  else
    match phase with
    | .running => some (80000 * hours)
    | .idle => some 0
    | .rescheduling => some 0

inductive AnthropicSpendClass where
  | ok
  | orgMonthlySpendCapQuarantine
  | workspaceUserSpendCapQuarantine
  | transientRateLimitBackoff
  | fatalOther
  deriving DecidableEq, Repr

def classifyAnthropicSpendError
    (httpStatus : Nat)
    (hasEnforcedSpendCode hasWorkspaceUsageMsg isRateLimitErr : Bool) : AnthropicSpendClass × Bool :=
  if httpStatus == 200 then
    (.ok, false)
  else if httpStatus == 429 && hasEnforcedSpendCode then
    (.orgMonthlySpendCapQuarantine, false)
  else if httpStatus == 400 && hasWorkspaceUsageMsg then
    (.workspaceUserSpendCapQuarantine, false)
  else if httpStatus == 429 && isRateLimitErr then
    (.transientRateLimitBackoff, true)
  else
    (.fatalOther, false)

def openaiContextScaledTwiceNum (inBase outBase totalIn : Nat) : Nat :=
  if openaiLongContextTokens < totalIn then
    4 * inBase + 3 * outBase
  else
    2 * inBase + 2 * outBase

inductive OpenAiModelFamily where
  | gpt62Frontier
  | gpt61Or60General
  | specialized272kCapped
  deriving DecidableEq, Repr

inductive OpenAiServiceTier where
  | standard
  | flex
  | background2h
  | background8h
  | batch
  | ultrafast
  deriving DecidableEq, Repr

def admitOpenAiModeAndContext
    (fam : OpenAiModelFamily)
    (tier : OpenAiServiceTier)
    (totalIn : Nat) : Bool :=
  match fam with
  | .gpt62Frontier =>
      match tier with
      | .flex => false
      | _ => totalIn <= 1050000
  | .gpt61Or60General =>
      match tier with
      | .ultrafast => false
      | _ => totalIn <= 1050000
  | .specialized272kCapped =>
      match tier with
      | .standard => totalIn <= openaiLongContextTokens
      | _ => false

def openaiUltrafastNum (nowEpoch stdNum : Nat) : Nat :=
  if openaiUltrafast6xEpochUtc <= nowEpoch then
    6 * stdNum
  else
    3 * stdNum

def admitJsonApiPayload
    (httpStatus : Nat)
    (isJsonContentType hasIocaineMarker : Bool) : Bool :=
  (httpStatus == 200) && isJsonContentType && (!hasIocaineMarker)

def preflightVoucherCommit
    (zeroCashStrict : Bool)
    (voucherMicroUsd worstCaseMicroUsd : Nat) : Bool × Nat :=
  if zeroCashStrict then
    if worstCaseMicroUsd <= voucherMicroUsd then
      (true, worstCaseMicroUsd)
    else
      (false, 0)
  else
    (true, worstCaseMicroUsd)

def frontierCliffGate6Core (b1 b2 b3 b4 b5 b6 : Int) : Int :=
  let u1 := b1 - 60
  let u2 := b2 - 60
  let u3 := b3 - 60
  let u4 := b4 - 60
  let u5 := b5 - 60
  let u6 := b6 - 60
  65000 + (24 * u1 + 22 * u2 + 20 * u3 + 18 * u4 + 16 * u5 + 20 * u6)
    + 2 * (u1 * u2 + u1 * u3 + u1 * u4 + u1 * u5 + u1 * u6 +
           u2 * u3 + u2 * u4 + u2 * u5 + u2 * u6 +
           u3 * u4 + u3 * u5 + u3 * u6 +
           u4 * u5 + u4 * u6 +
           u5 * u6)

def frontierCliffGate6Bps (b1 b2 b3 b4 b5 b6 : Int) : Int :=
  if b1 < 0 || b1 > 100 || b2 < 0 || b2 > 100 || b3 < 0 || b3 > 100 ||
     b4 < 0 || b4 > 100 || b5 < 0 || b5 > 100 || b6 < 0 || b6 > 100 then
    -31000
  else if b1 < 60 || b2 < 60 || b3 < 60 || b4 < 60 || b5 < 60 || b6 < 60 then
    -27000
  else
    frontierCliffGate6Core b1 b2 b3 b4 b5 b6

theorem FC01_haiku55_above_100k_exact_5x_all_buckets
    (uIn w5m w1h cRead toolTok outTok : Nat)
    (hCliff : haiku55CliffTokens < uIn + w5m + w1h + cRead + toolTok) :
    haiku55BillableNanoUsd uIn w5m w1h cRead toolTok outTok =
      5 * haiku55ShortBaseNanoUsd uIn w5m w1h cRead toolTok outTok := by
  unfold haiku55BillableNanoUsd haiku55ShortBaseNanoUsd
  simp [hCliff]
  omega

theorem FC02_cache_read_decouples_itpm_from_100k_billing_cliff
    (uIn w5m w1h cRead toolTok outTok itpmCap : Nat)
    (hItpm : uIn + w5m + w1h + toolTok <= itpmCap)
    (hCliff : haiku55CliffTokens < uIn + w5m + w1h + cRead + toolTok)
    (_hOut : 1 <= outTok) :
    anthropicItpmCount uIn w5m w1h cRead toolTok <= itpmCap ∧
    haiku55ShortBaseNanoUsd uIn w5m w1h cRead toolTok outTok <
      haiku55BillableNanoUsd uIn w5m w1h cRead toolTok outTok := by
  constructor
  · unfold anthropicItpmCount
    exact hItpm
  · have h5 := FC01_haiku55_above_100k_exact_5x_all_buckets uIn w5m w1h cRead toolTok outTok hCliff
    rw [h5]
    unfold haiku55ShortBaseNanoUsd
    omega

theorem FC03_claude47_tokenizer_inflation_crosses_100k_cliff
    (legacyTok toolTok legacyWithBrowser : Nat)
    (hLeg : 76924 <= legacyTok)
    (hBr : 71527 <= legacyWithBrowser) :
    haiku55CliffTokens < claude47InflatedTokens legacyTok + toolTok ∧
    haiku55CliffTokens < claude47InflatedTokens legacyWithBrowser + 7016 := by
  unfold haiku55CliffTokens claude47InflatedTokens
  omega

theorem FC04_inference_geo_us_fail_closed_pre46_and_exact_1_1x
    (baseNum : Nat) :
    evalInferenceGeoUs false true baseNum = (false, 400, 0) ∧
    (evalInferenceGeoUs true true baseNum).2.2 = 11 * baseNum ∧
    10 * (evalInferenceGeoUs true true baseNum).2.2 =
      11 * (evalInferenceGeoUs true false baseNum).2.2 := by
  unfold evalInferenceGeoUs
  simp
  omega

theorem FC05_managed_agents_idle_zero_and_batch_rejected
    (phase : ManagedSessionPhase) (hours : Nat) :
    managedAgentPhaseMicroUsd true phase hours = none ∧
    managedAgentPhaseMicroUsd false .idle hours = some 0 ∧
    managedAgentPhaseMicroUsd false .rescheduling hours = some 0 ∧
    managedAgentPhaseMicroUsd false .running hours = some (80000 * hours) := by
  unfold managedAgentPhaseMicroUsd
  simp

theorem FC06_anthropic_spend_cap_tristate_quarantine_non_retryable
    (isRl : Bool) :
    classifyAnthropicSpendError 429 true isRl true = (.orgMonthlySpendCapQuarantine, false) ∧
    classifyAnthropicSpendError 400 false true false = (.workspaceUserSpendCapQuarantine, false) ∧
    classifyAnthropicSpendError 429 false false true = (.transientRateLimitBackoff, true) := by
  unfold classifyAnthropicSpendError
  simp

theorem FC07_openai_above_272k_asymmetric_2x_input_1_5x_output
    (inBase outBase totalIn shortIn : Nat)
    (hLong : openaiLongContextTokens < totalIn)
    (hShort : shortIn <= openaiLongContextTokens) :
    openaiContextScaledTwiceNum inBase outBase totalIn = 4 * inBase + 3 * outBase ∧
    openaiContextScaledTwiceNum inBase outBase shortIn = 2 * inBase + 2 * outBase := by
  have hNotLong : ¬(openaiLongContextTokens < shortIn) := by omega
  unfold openaiContextScaledTwiceNum
  simp [hLong, hNotLong]

theorem FC08_openai_gpt62_flex_blocked_and_specialized_gt272k_rejected
    (totalIn longIn : Nat)
    (hLong : openaiLongContextTokens < longIn) :
    admitOpenAiModeAndContext .gpt62Frontier .flex totalIn = false ∧
    admitOpenAiModeAndContext .specialized272kCapped .standard longIn = false ∧
    admitOpenAiModeAndContext .specialized272kCapped .batch longIn = false := by
  have hNotLe : ¬(longIn <= openaiLongContextTokens) := by omega
  unfold admitOpenAiModeAndContext
  simp [hNotLe]

theorem FC09_openai_ultrafast_march2027_exact_doubling_3x_to_6x
    (epPre epPost stdNum : Nat)
    (hPre : epPre < openaiUltrafast6xEpochUtc)
    (hPost : openaiUltrafast6xEpochUtc <= epPost) :
    openaiUltrafastNum epPre stdNum = 3 * stdNum ∧
    openaiUltrafastNum epPost stdNum = 6 * stdNum ∧
    openaiUltrafastNum epPost stdNum = 2 * openaiUltrafastNum epPre stdNum := by
  have hNotPost : ¬(openaiUltrafast6xEpochUtc <= epPre) := by omega
  unfold openaiUltrafastNum
  simp [hNotPost, hPost]
  omega

theorem FC10_tarpit_http200_html_or_302_rejected_fail_closed
    (isJson hasIoc : Bool) :
    admitJsonApiPayload 200 false hasIoc = false ∧
    admitJsonApiPayload 200 isJson true = false ∧
    admitJsonApiPayload 302 isJson hasIoc = false ∧
    admitJsonApiPayload 200 true false = true := by
  unfold admitJsonApiPayload
  simp

theorem FC11_zero_cash_voucher_preflight_soundness
    (voucher worstCase overWorst : Nat)
    (hFit : worstCase <= voucher)
    (hOver : voucher < overWorst) :
    preflightVoucherCommit true voucher overWorst = (false, 0) ∧
    (preflightVoucherCommit true voucher worstCase).1 = true ∧
    (preflightVoucherCommit true voucher worstCase).2 <= voucher := by
  have hNotLe : ¬(overWorst <= voucher) := by omega
  unfold preflightVoucherCommit
  simp [hNotLe, hFit]

theorem FC12_frontier_cliff_gate6_sound_monotone_supermodular
    (a1 a2 b1 b2 c3 c4 c5 c6 : Int)
    (ha : 60 <= a1 ∧ a1 < a2 ∧ a2 <= 100)
    (hb : 60 <= b1 ∧ b1 < b2 ∧ b2 <= 100)
    (hc : 60 <= c3 ∧ c3 <= 100 ∧ 60 <= c4 ∧ c4 <= 100 ∧
          60 <= c5 ∧ c5 <= 100 ∧ 60 <= c6 ∧ c6 <= 100)
    (low1 : Int) (hLow : 0 <= low1 ∧ low1 < 60)
    (neg1 : Int) (hNeg : neg1 < 0) :
    frontierCliffGate6Bps neg1 b1 c3 c4 c5 c6 = -31000 ∧
    frontierCliffGate6Bps low1 b1 c3 c4 c5 c6 = -27000 ∧
    65000 <= frontierCliffGate6Bps a1 b1 c3 c4 c5 c6 ∧
    (frontierCliffGate6Core a2 b2 c3 c4 c5 c6 - frontierCliffGate6Core a1 b2 c3 c4 c5 c6) -
    (frontierCliffGate6Core a2 b1 c3 c4 c5 c6 - frontierCliffGate6Core a1 b1 c3 c4 c5 c6) =
      2 * ((a2 - a1) * (b2 - b1)) := by
  have hNegCond : (neg1 < 0 || neg1 > 100 || b1 < 0 || b1 > 100 || c3 < 0 || c3 > 100 ||
                   c4 < 0 || c4 > 100 || c5 < 0 || c5 > 100 || c6 < 0 || c6 > 100) = true := by
    simp [hNeg]
  have hLowDom : ¬(low1 < 0 || low1 > 100 || b1 < 0 || b1 > 100 || c3 < 0 || c3 > 100 ||
                   c4 < 0 || c4 > 100 || c5 < 0 || c5 > 100 || c6 < 0 || c6 > 100) := by
    simp; omega
  have hLowFlr : (low1 < 60 || b1 < 60 || c3 < 60 || c4 < 60 || c5 < 60 || c6 < 60) = true := by
    have hl : low1 < 60 := hLow.2
    simp [hl]
  have hBoxDom : ¬(a1 < 0 || a1 > 100 || b1 < 0 || b1 > 100 || c3 < 0 || c3 > 100 ||
                   c4 < 0 || c4 > 100 || c5 < 0 || c5 > 100 || c6 < 0 || c6 > 100) := by
    simp; omega
  have hBoxFlr : ¬(a1 < 60 || b1 < 60 || c3 < 60 || c4 < 60 || c5 < 60 || c6 < 60) := by
    simp; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold frontierCliffGate6Bps
    simp [hNegCond]
  · unfold frontierCliffGate6Bps
    simp [hLowDom, hLowFlr]
  · unfold frontierCliffGate6Bps frontierCliffGate6Core
    simp [hBoxDom, hBoxFlr]
    have hu1 : 0 <= a1 - 60 := by omega
    have hu2 : 0 <= b1 - 60 := by omega
    have hu3 : 0 <= c3 - 60 := by omega
    have hu4 : 0 <= c4 - 60 := by omega
    have hu5 : 0 <= c5 - 60 := by omega
    have hu6 : 0 <= c6 - 60 := by omega
    have p12 : 0 <= (a1 - 60) * (b1 - 60) := Int.mul_nonneg hu1 hu2
    have p13 : 0 <= (a1 - 60) * (c3 - 60) := Int.mul_nonneg hu1 hu3
    have p14 : 0 <= (a1 - 60) * (c4 - 60) := Int.mul_nonneg hu1 hu4
    have p15 : 0 <= (a1 - 60) * (c5 - 60) := Int.mul_nonneg hu1 hu5
    have p16 : 0 <= (a1 - 60) * (c6 - 60) := Int.mul_nonneg hu1 hu6
    have p23 : 0 <= (b1 - 60) * (c3 - 60) := Int.mul_nonneg hu2 hu3
    have p24 : 0 <= (b1 - 60) * (c4 - 60) := Int.mul_nonneg hu2 hu4
    have p25 : 0 <= (b1 - 60) * (c5 - 60) := Int.mul_nonneg hu2 hu5
    have p26 : 0 <= (b1 - 60) * (c6 - 60) := Int.mul_nonneg hu2 hu6
    have p34 : 0 <= (c3 - 60) * (c4 - 60) := Int.mul_nonneg hu3 hu4
    have p35 : 0 <= (c3 - 60) * (c5 - 60) := Int.mul_nonneg hu3 hu5
    have p36 : 0 <= (c3 - 60) * (c6 - 60) := Int.mul_nonneg hu3 hu6
    have p45 : 0 <= (c4 - 60) * (c5 - 60) := Int.mul_nonneg hu4 hu5
    have p46 : 0 <= (c4 - 60) * (c6 - 60) := Int.mul_nonneg hu4 hu6
    have p56 : 0 <= (c5 - 60) * (c6 - 60) := Int.mul_nonneg hu5 hu6
    omega
  · unfold frontierCliffGate6Core
    dsimp
    have expand : ∀ x y : Int, (x - 60) * (y - 60) = x * y - 60 * x - 60 * y + 3600 := fun x y => by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    have expand_prod : (a2 - a1) * (b2 - b1) = a2 * b2 - a2 * b1 - a1 * b2 + a1 * b1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    rw [expand a2 b2, expand a1 b2, expand a2 b1, expand a1 b1, expand_prod]
    omega

#print axioms FC01_haiku55_above_100k_exact_5x_all_buckets
#print axioms FC02_cache_read_decouples_itpm_from_100k_billing_cliff
#print axioms FC03_claude47_tokenizer_inflation_crosses_100k_cliff
#print axioms FC04_inference_geo_us_fail_closed_pre46_and_exact_1_1x
#print axioms FC05_managed_agents_idle_zero_and_batch_rejected
#print axioms FC06_anthropic_spend_cap_tristate_quarantine_non_retryable
#print axioms FC07_openai_above_272k_asymmetric_2x_input_1_5x_output
#print axioms FC08_openai_gpt62_flex_blocked_and_specialized_gt272k_rejected
#print axioms FC09_openai_ultrafast_march2027_exact_doubling_3x_to_6x
#print axioms FC10_tarpit_http200_html_or_302_rejected_fail_closed
#print axioms FC11_zero_cash_voucher_preflight_soundness
#print axioms FC12_frontier_cliff_gate6_sound_monotone_supermodular

end DriftWatchFrontierContextTokenizerCliffSoundness
