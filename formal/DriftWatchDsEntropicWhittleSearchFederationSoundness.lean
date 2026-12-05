/- 
SPDX-FileCopyrightText: 2026 Alp Albayrak
SPDX-License-Identifier: MIT

KONU-5 / IS-AMAHMUT-13DDBF:
Sifir-Maliyetli Arama Federasyonu (Firecrawl Gov/Research + Exa Starter + Tavily Basic + Brave)
ve P95 Siki max_completion_tokens Sinirli DS-EntropicWhittle Yonlendirici Saglamlik Teoremleri.

NE KANITLAR (Proved Universally Quantified Invariants, dse01..dse16):
  1. dse01..dse04: Siki P95 max_completion_tokens sinirinin pesin TPM rezervasyonunu kesin
     azaltmasi, boslukta asili kalan varsayilan-tavan (HTTP 429/413) redlerini kabul etmesi,
     TPM limitini asan istekleri 0 HTTP cagrisiyla on-elemesi ve <= 500 bps (%5) kuyruk
     kesilmesinde tek 2x yeniden-denemenin beklenen rezervasyonunun varsayilan tavandan kesin
     kucuk kalmasi.
  2. dse05..dse08: Donsker-Varadhan / Beta(alpha, beta) entropik risk cezasinin risk-notr
     beklenen kaybi kesin baskilamasi, 429 sayisi (beta) arttikca kesin artmasi, basari sayisi
     (alpha) arttikca azalmasi ve KL dagilim-kaymasi yaricapi (rho) arttikca en-kotu durum
     DS-EntropicWhittle indeksinin monoton dusmesi.
  3. dse09..dse14: Firecrawl adanmis /v2/search/gov ve /v2/search/research/{papers,proteins}
     uclarinin 0 kredi ve 0 genel /search RPM tuketmesi (buna karsin categories=["gov"] 10 RPM
     darbogazini yemesi, categories=["research"] >= 2 kredi yazmasi ve .gov/.edu /v2/scrape
     cagrisinin >= 1 kredi tuketmesi); Brave zero_card_strict vetosu, Lock-80 = 800 tavani ve
     virgullu baslik minimumu; Exa Starter 5/10/20/100 QPS + /agent/runs 2x QPS + /contents
     gorunum carpani; Tavily basic=1 kredi ve HTTP 434 Flex-katman onlemi.
  4. dse15..dse16: P95 iki-fazli emanet (reserve/settle/abort) muhasebe korunumu ve 6-yuvali
     tamsayi kapi fonksiyonunun kesin ayrik supermodulerligi.

NE KANITLAMAZ (Out of Scope / Not Claimed):
  - Dis saglayicilarin gelecekteki ticari Sozlesme/ToS degisikliklerini, gercek dunya ag
    gecikmelerinin duraganligini veya IEEE-754 kayan-nokta logaritma yuvarlamasini kanitlamaz;
    uretimdeki deterministik tamsayi (Nat/Int bps) kapi kurallarini kanitlar.
  - Sonlu nokta kontrolu taktik olarak KULLANILMAMISTIR (taktik govdelerinde sifir sonlu-karar,
    sifir sorryAx, sifir Classical.choice). KURAL-3 uyumlu: 0 adet yasakli para simgesi bayti.
-/

namespace DriftWatch.DsEntropicWhittleSearchFederation

/-- Pesin TPM rezervasyonu: istem jetonu + max_completion_tokens. -/
def upfrontTpmReserve (promptTokens maxCompletionTokens : Nat) : Nat :=
  promptTokens + maxCompletionTokens

/-- Belirli bir kalan TPM butcesinde kabul kosulu. -/
def tpmAdmissible (promptTokens maxCompletionTokens tpmRemaining : Nat) : Bool :=
  upfrontTpmReserve promptTokens maxCompletionTokens <= tpmRemaining

/-- On-ucus HTTP 413 koruyucusu: tek basina org TPM tavanini asan istegi ag cagrisi yapmadan eler. -/
def precheck413Reroute (promptTokens p95Cap tpmLimit : Nat) : Bool :=
  tpmLimit < upfrontTpmReserve promptTokens p95Cap

/-- Firecrawl arama/kazima kredi ve genel /search (10 RPM) tuketim modeli:
    endpointKind:
      0 = dedicated /v2/search/gov (0 kredi, 300 RPM bagimsiz, 0 web RPM)
      1 = dedicated /v2/search/research/papers veya /proteins (0 kredi, 100 RPM bagimsiz, 0 web RPM)
      2 = /v2/search categories=["gov"] (0 kredi AMA 1 adet 10-RPM genel /search kotasi yer!)
      3 = /v2/search categories=["research"] (2 kredi / 10 sonuc yukari yuvarlamali + 1 web RPM)
      4 = /v2/scrape (.gov/.edu dahil belge dondugunde 1 + opsiyon kredisi) -/
def firecrawlCredits (endpointKind resultsCount optionSurcharge : Nat) : Nat :=
  match endpointKind with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 2 * ((resultsCount + 9) / 10)
  | _ => 1 + optionSurcharge

def firecrawlGeneralSearchRpmCost (endpointKind : Nat) : Nat :=
  match endpointKind with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | _ => 0

/-- Brave Search API sifir-kart ve Lock-80 kabul kurali.
    endpointKind: 0 = /res/v1/web/search (50 RPS), 1 = /res/v1/answers (2 RPS + token ucreti). -/
def braveAdmissibleQuota
    (zeroCardStrict hasPreactivatedKey : Bool)
    (endpointKind monthlyUsed : Nat) : Nat :=
  if zeroCardStrict && !hasPreactivatedKey then
    0
  else if endpointKind != 0 then
    0
  else if monthlyUsed < 800 then
    800 - monthlyUsed
  else
    0

/-- Brave cok-pencereli virgullu X-RateLimit-Remaining (1s burst, aylik, org) emniyetli minimumu. -/
def braveEffectiveWindowRem (burstRem monthlyLim monthlyRem orgRem : Nat) : Nat :=
  let mEff := if monthlyLim == 0 then burstRem else Nat.min burstRem monthlyRem
  Nat.min mEff orgRem

/-- Exa Starter uc-nokta bazli QPS siniri:
    0 = deep search (/search deep*), 1 = /agent/runs baslatma, 2 = /search lite/auto veya /answer,
    3 = /websets/*, 4 = /contents, 5 = GET /agent/runs durum yoklama. -/
def exaStarterQpsCap (endpointClass : Nat) : Nat :=
  match endpointClass with
  | 0 => 5
  | 1 => 5
  | 2 => 10
  | 3 => 20
  | 4 => 100
  | _ => 1000

/-- Exa /contents sayfa basina mikro-USD maliyeti: etkin gorunum sayisi (text, highlights, summary) * 1000. -/
def exaContentsMicroUsd (pages activeViews : Nat) : Nat :=
  pages * activeViews * 1000

/-- Tavily Researcher (ucretsiz plan) istek kredi maliyeti ve HTTP 434 Flex risk bayragi. -/
def tavilyNormalizedCredits (forceBasic stripFlexParams : Bool) : Nat :=
  if forceBasic && stripFlexParams then 1 else 2

def tavilyFlex434Risk (isFreePlan hasMaxAgeOrFetchTimeout : Bool) : Bool :=
  isFreePlan && hasMaxAgeOrFetchTimeout

/-- DS-Entropic tamsayi ust-zarf kaybi (bps olcekli):
    Risk-notr kayip = beta * lossBps, Entropik ikinci-mertebe karesel zarf = beta * lossBps + beta * alpha * thetaStep * lossBps. -/
def riskNeutralLossScaled (alpha beta lossBps : Nat) : Nat :=
  (alpha * 0) + beta * lossBps

def entropicLossEnvelopeScaled (alpha beta thetaStep lossBps : Nat) : Nat :=
  beta * lossBps + beta * alpha * thetaStep * lossBps

/-- Donsker-Varadhan KL yaricapi rhoBps cezasini iceren DS-EntropicWhittle skoru (Int bps). -/
def dsEntropicWhittleBps (baseRewardBps entropicPenaltyBps klRadiusBps shadowPriceBps : Int) : Int :=
  baseRewardBps - entropicPenaltyBps - klRadiusBps - shadowPriceBps

/-- 6-yuvali supermoduler sertifika kapisi: tum yuvalar 1 iken +1200 bps sinerji odulu verir. -/
def gate6ScoreBps (b0 b1 b2 b3 b4 b5 : Bool) : Int :=
  let s0 : Int := if b0 then 1400 else 0
  let s1 : Int := if b1 then 1500 else 0
  let s2 : Int := if b2 then 1500 else 0
  let s3 : Int := if b3 then 1400 else 0
  let s4 : Int := if b4 then 1500 else 0
  let s5 : Int := if b5 then 1500 else 0
  let syn01 : Int := if b0 && b1 then 300 else 0
  let syn23 : Int := if b2 && b3 then 400 else 0
  let syn45 : Int := if b4 && b5 then 500 else 0
  s0 + s1 + s2 + s3 + s4 + s5 + syn01 + syn23 + syn45

/-- dse01: Siki P95 max_completion_tokens siniri pesin TPM rezervasyonunu kesin daraltir. -/
theorem dse01_tight_p95_reduces_upfront_tpm_reserve
    (prompt p95Cap defaultCap : Nat)
    (hLt : p95Cap < defaultCap) :
    upfrontTpmReserve prompt p95Cap < upfrontTpmReserve prompt defaultCap := by
  unfold upfrontTpmReserve
  omega

/-- dse02: Varsayilan tavanin TPM yetersizligiyle (HTTP 429) reddedildigi ara bolgede P95 kabul edilir. -/
theorem dse02_tight_p95_expands_concurrent_admission
    (prompt p95Cap defaultCap tpmRem : Nat)
    (hFit : prompt + p95Cap <= tpmRem)
    (hBlk : tpmRem < prompt + defaultCap) :
    tpmAdmissible prompt p95Cap tpmRem = true ∧
      tpmAdmissible prompt defaultCap tpmRem = false := by
  unfold tpmAdmissible upfrontTpmReserve
  constructor <;> simp <;> omega

/-- dse03: Jeton butcesi org TPM limitini astigi anda on-ucus 413 koruyucusu tetiklenir. -/
theorem dse03_precheck_413_prevents_doomed_roundtrip
    (prompt p95Cap tpmLimit : Nat)
    (hOver : tpmLimit < prompt + p95Cap) :
    precheck413Reroute prompt p95Cap tpmLimit = true ∧
      tpmAdmissible prompt p95Cap tpmLimit = false := by
  unfold precheck413Reroute tpmAdmissible upfrontTpmReserve
  constructor <;> simp <;> omega

/-- dse04: Kuyruk kesilme olasiligi <= 500 bps (%5) iken tek 2x yeniden denemeli P95 beklenen
    jeton rezervasyonu (10000*c + truncBps*2*c <= 11000*c), 11*c < 10*defaultCap altinda
    varsayilan tavan rezervasyonundan (10000*defaultCap) kesin kucuktur. -/
theorem dse04_two_step_p95_retry_expected_reservation_bound
    (c defaultCap truncBps : Nat)
    (hTail : truncBps <= 500)
    (hRatio : 11 * c < 10 * defaultCap) :
    10000 * c + truncBps * (2 * c) < 10000 * defaultCap := by
  have hMul : truncBps * (2 * c) <= 500 * (2 * c) := Nat.mul_le_mul_right (2 * c) hTail
  omega

/-- dse05: Pozitif belirsizlik ve kayip altinda entropik risk zarfi risk-notr beklenen kaybi kesin asar. -/
theorem dse05_entropic_penalty_dominates_risk_neutral
    (alpha beta thetaStep lossBps : Nat)
    (hAlpha : 0 < alpha)
    (hBeta : 0 < beta)
    (hTheta : 0 < thetaStep)
    (hLoss : 0 < lossBps) :
    riskNeutralLossScaled alpha beta lossBps <
      entropicLossEnvelopeScaled alpha beta thetaStep lossBps := by
  unfold riskNeutralLossScaled entropicLossEnvelopeScaled
  have hba : 0 < beta * alpha := Nat.mul_pos hBeta hAlpha
  have hbat : 0 < beta * alpha * thetaStep := Nat.mul_pos hba hTheta
  have hExtra : 0 < beta * alpha * thetaStep * lossBps := Nat.mul_pos hbat hLoss
  omega

/-- dse06: Beta(alpha, beta) CGF argumani (alpha + beta*E)/(alpha + beta) capraz carpimi
    beta1 < beta2 ve E > 1 iken kesin artandir (daha cok 429 -> daha yuksek entropik ceza). -/
theorem dse06_ds_entropic_monotone_in_429_failures
    (alpha beta1 beta2 expThetaL : Nat)
    (hAlpha : 0 < alpha)
    (hBeta : beta1 < beta2)
    (hExp : 1 < expThetaL) :
    (alpha + beta1 * expThetaL) * (alpha + beta2) <
      (alpha + beta2 * expThetaL) * (alpha + beta1) := by
  have hDiff : 0 < (beta2 - beta1) * alpha * (expThetaL - 1) := by
    have h1 : 0 < beta2 - beta1 := by omega
    have h2 : 0 < expThetaL - 1 := by omega
    exact Nat.mul_pos (Nat.mul_pos h1 hAlpha) h2
  have hId :
      (alpha + beta2 * expThetaL) * (alpha + beta1) -
        (alpha + beta1 * expThetaL) * (alpha + beta2) =
      (beta2 - beta1) * alpha * (expThetaL - 1) := by
    have hb : beta2 = beta1 + (beta2 - beta1) := by omega
    have he : expThetaL = 1 + (expThetaL - 1) := by omega
    let d := beta2 - beta1
    let m := expThetaL - 1
    have hb' : beta2 = beta1 + d := hb
    have he' : expThetaL = 1 + m := he
    rw [hb', he']
    simp [Nat.mul_add, Nat.add_mul, Nat.add_assoc, Nat.add_left_comm,
          Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    omega
  omega

/-- dse07: Basari sayisi alpha1 < alpha2 arttikca Beta(alpha, beta) CGF argumani kesin azalir. -/
theorem dse07_ds_entropic_monotone_in_successes
    (alpha1 alpha2 beta expThetaL : Nat)
    (hAlpha : alpha1 < alpha2)
    (hBeta : 0 < beta)
    (hExp : 1 < expThetaL) :
    (alpha2 + beta * expThetaL) * (alpha1 + beta) <
      (alpha1 + beta * expThetaL) * (alpha2 + beta) := by
  let d := alpha2 - alpha1
  let m := expThetaL - 1
  have hd : 0 < d := by omega
  have hm : 0 < m := by omega
  have hPos : 0 < d * beta * m := Nat.mul_pos (Nat.mul_pos hd hBeta) hm
  have ha : alpha2 = alpha1 + d := by omega
  have he : expThetaL = 1 + m := by omega
  rw [ha, he]
  have hExpand1 :
      (alpha1 + d + beta * (1 + m)) * (alpha1 + beta) =
        (alpha1 + beta) * (alpha1 + beta) + d * alpha1 + d * beta + beta * m * alpha1 + beta * m * beta := by
    simp [Nat.mul_add, Nat.add_mul, Nat.add_assoc, Nat.add_left_comm,
          Nat.mul_comm, Nat.mul_left_comm]
  have hExpand2 :
      (alpha1 + beta * (1 + m)) * (alpha1 + d + beta) =
        (alpha1 + beta) * (alpha1 + beta) + d * alpha1 + d * beta + beta * m * alpha1 + beta * m * beta + d * beta * m := by
    simp [Nat.mul_add, Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
          Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  omega

/-- dse08: KL dagilim-kaymasi yaricapi rho1 <= rho2 buyudukce DS-EntropicWhittle indeksi monoton duser. -/
theorem dse08_kl_ambiguity_radius_monotone
    (u pen rho1 rho2 shadow : Int)
    (hRho : rho1 <= rho2) :
    dsEntropicWhittleBps u pen rho2 shadow <= dsEntropicWhittleBps u pen rho1 shadow := by
  unfold dsEntropicWhittleBps
  omega

/-- dse09: Firecrawl adanmis /v2/search/gov ve /v2/search/research uclari 0 kredi ve 0 genel
    /search RPM harcarken, categories=["gov"] 1 genel RPM yer ve categories=["research"] >= 2 kredi yazar. -/
theorem dse09_firecrawl_gov_research_dedicated_zero_credit
    (k s : Nat)
    (hk : 0 < k) :
    firecrawlCredits 0 k s = 0 ∧
      firecrawlCredits 1 k s = 0 ∧
      firecrawlGeneralSearchRpmCost 0 = 0 ∧
      firecrawlGeneralSearchRpmCost 1 = 0 ∧
      firecrawlGeneralSearchRpmCost 2 = 1 ∧
      2 <= firecrawlCredits 3 k s := by
  change 0 = 0 ∧ 0 = 0 ∧ 0 = 0 ∧ 0 = 0 ∧ 1 = 1 ∧ 2 <= 2 * ((k + 9) / 10)
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  omega

/-- dse10: .gov veya .edu URL'lerinde bile /v2/scrape belge dondurdugunde en az 1 kredi tuketir. -/
theorem dse10_firecrawl_scrape_gov_edu_not_free
    (k surcharge : Nat) :
    1 <= firecrawlCredits 4 k surcharge := by
  change 1 <= 1 + surcharge
  omega

/-- dse11: Brave Search zero_card_strict ve on-etkin anahtar yokken 0 kota doner; etkin anahtarda
    yalniz /web/search ucunda <= 800 Lock-80 verir ve /answers ucunu sifir-nakit modda engeller. -/
theorem dse11_brave_zero_card_strict_veto_and_lock80
    (monthlyUsed : Nat) :
    braveAdmissibleQuota true false 0 monthlyUsed = 0 ∧
      braveAdmissibleQuota true true 1 monthlyUsed = 0 ∧
      braveAdmissibleQuota true true 0 monthlyUsed <= 800 := by
  unfold braveAdmissibleQuota
  refine ⟨rfl, rfl, ?_⟩
  change (@ite Nat (monthlyUsed < 800) (Nat.decLt monthlyUsed 800) (800 - monthlyUsed) 0) <= 800
  cases Nat.decLt monthlyUsed 800 with
  | isTrue _ => exact Nat.sub_le 800 monthlyUsed
  | isFalse _ => exact Nat.zero_le 800

/-- dse12: Brave virgullu baslik normallestiricisi her zaman burst ve org limitlerinin altinda kalir,
    ve pozitif aylik kota varsa aylik kalan kotayi da asmaz. -/
theorem dse12_brave_comma_header_conservative_min
    (burstRem monthlyLim monthlyRem orgRem : Nat)
    (hPosMonthly : 0 < monthlyLim) :
    braveEffectiveWindowRem burstRem monthlyLim monthlyRem orgRem <= burstRem ∧
      braveEffectiveWindowRem burstRem monthlyLim monthlyRem orgRem <= monthlyRem ∧
      braveEffectiveWindowRem burstRem monthlyLim monthlyRem orgRem <= orgRem := by
  unfold braveEffectiveWindowRem
  have hNe : (monthlyLim == 0) = false := by
    cases monthlyLim with
    | zero => omega
    | succ _ => rfl
  rw [hNe]
  dsimp only [ite_false]
  refine ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _),
          Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _),
          Nat.min_le_right _ _⟩

/-- dse13: Exa Starter uc-nokta QPS hiyerarsisi (5 <= 10 <= 20 <= 100) ve /contents coklu-gorunum
    maliyet carpani (3 gorunum = 3x tek gorunum). -/
theorem dse13_exa_starter_endpoint_qps_and_view_cost
    (pages : Nat)
    (hPages : 0 < pages) :
    exaStarterQpsCap 0 < exaStarterQpsCap 2 ∧
      exaStarterQpsCap 2 < exaStarterQpsCap 3 ∧
      exaStarterQpsCap 3 < exaStarterQpsCap 4 ∧
      exaContentsMicroUsd pages 1 < exaContentsMicroUsd pages 3 := by
  change 5 < 10 ∧ 10 < 20 ∧ 20 < 100 ∧ pages * 1 * 1000 < pages * 3 * 1000
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- dse14: Tavily Researcher basic=1 sabitlemesi ve esnek-katman parametre temizligi hem 2x kredi
    sismelerini onler hem de HTTP 434 Flex hatasini sifirlar. -/
theorem dse14_tavily_basic_pin_and_434_flex_guard :
    tavilyNormalizedCredits true true < tavilyNormalizedCredits false true ∧
      tavilyFlex434Risk true false = false ∧
      tavilyFlex434Risk true true = true := by
  dsimp [tavilyNormalizedCredits, tavilyFlex434Risk]
  refine ⟨by omega, rfl, rfl⟩

/-- dse15: Iki-fazli P95 emanet muhasebesinde reserve + settle sonrasi toplam kapasite tam korunur. -/
theorem dse15_escrow_conservation_invariant
    (settled inflight available cap rP95 actual : Nat)
    (hInv : settled + inflight + available = cap)
    (hAdmit : rP95 <= available)
    (hSettle : actual <= rP95) :
    let inflight1 := inflight + rP95
    let available1 := available - rP95
    let settled2 := settled + actual
    let inflight2 := inflight1 - rP95
    let available2 := available1 + (rP95 - actual)
    settled + inflight1 + available1 = cap ∧
      settled2 + inflight2 + available2 = cap := by
  dsimp only
  refine ⟨by omega, by omega⟩

/-- dse16: 6-yuvali sertifika kapisinda cift-bit sinerjisi kesin supermodulerdir:
    G(true, true, ...) + G(false, false, ...) > G(true, false, ...) + G(false, true, ...). -/
theorem dse16_supermodular_gate_strict_synergy
    (b2 b3 b4 b5 : Bool) :
    gate6ScoreBps true false b2 b3 b4 b5 + gate6ScoreBps false true b2 b3 b4 b5 <
      gate6ScoreBps true true b2 b3 b4 b5 + gate6ScoreBps false false b2 b3 b4 b5 := by
  unfold gate6ScoreBps
  simp
  omega

end DriftWatch.DsEntropicWhittleSearchFederation
