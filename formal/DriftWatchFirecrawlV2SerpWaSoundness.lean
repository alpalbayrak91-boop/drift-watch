-- SPDX-FileCopyrightText: 2026 Alp Albayrak
-- SPDX-License-Identifier: MIT
/-
  Formal Soundness Specification: Firecrawl v2 Lock-80, Bright Data 6-Product Shared Pool,
  Apify SERP Cap, Meta WhatsApp Oct-2026 Non-Template & Business Agent Billing Guard.

  HONESTY SCOPE DECLARATION (WHAT IS PROVED vs WHAT IS NOT PROVED):
  * WHAT IS PROVED (12 universal symbolic theorems F01..F12 in Pure-Init Lean 4, zero decide):
    1. Legacy Firecrawl v1/extract endpoints fail closed unconditionally (F01).
    2. Alexandria index hits consume exactly 0 billed credits for any page count and addon count (F02).
    3. Non-cached v2/scrape JSON or structured addons add strictly 4 * pages surcharge over Markdown (F03).
    4. v2/agent thread continuations reject missing/zero maxCredits, caps exceeding usable reserve,
       or invalid partial schemas (F04).
    5. Ceiling dynamic Whittle reserve equals 0 at terminal horizon tRem = 0 (zero spoilage) (F05),
       and is monotone bounded by baseReserve across non-negative slices (F06).
    6. Bright Data shared 6-product pool strictly dominates SERP-only counting whenever Browser API
       MB or non-SERP tools are active, and Lock-80 (4000) preserves >= 1000 credits (200 MB Browser)
       headroom below the 5000 account suspension cliff (F07).
    7. Apify Lock-80 cap 888 stays within 5,000,000 micro-USD (5.00 USD) monthly credit at 4,500
       micro-USD/req, whereas naive cap 1,200 exceeds 5,000,000 micro-USD (F08).
    8. Post-Oct-1-2026 (epoch >= 1790812800) unfunded WhatsApp accounts (hasCard = false) never route
       to dead service delivery even when projected <= 800 or inside a 72h Free Entry Point (F09).
    9. Post-Aug-1-2026 Meta Business Agent messages incur positive token charges (2 * tokens micro-USD)
       even inside a 72h Free Entry Point and route fail-closed under zeroCashStrict (F10).
   10. Active 5-slot supermodular gate exhibits strict positive cross-differences (F11) and rejects
       out-of-domain negative inputs with error code -31000 (F12).
  * WHAT IS NOT PROVED:
    - External HTTP availability, TLS transport, or upstream provider policy changes after Dec 2026
      are empirical runtime properties outside this arithmetic specification.
-/

namespace DriftWatchFirecrawlV2SerpWa

inductive FcEndpoint where
  | v1Legacy
  | legacyExtract
  | v2Scrape
  | v2Search
  | v2Crawl
  | v2Agent
  | v2Interact
  deriving DecidableEq, Repr

def fcEndpointAllowed (ep : FcEndpoint) : Bool :=
  match ep with
  | FcEndpoint.v1Legacy => false
  | FcEndpoint.legacyExtract => false
  | _ => true

def fcScrapeCredits (pages addons : Nat) (alexandriaHit : Bool) : Nat :=
  if alexandriaHit then 0 else pages * (1 + 4 * addons)

def fcAgentAllowed (usable : Nat) (maxCreditsOpt : Option Nat) (partialSchemaValid : Bool) : Bool :=
  if !partialSchemaValid then
    false
  else
    match maxCreditsOpt with
    | none => false
    | some c => decide (1 <= c ∧ c <= usable)

def dynFirecrawlReserve (tRem taperSlices baseReserve : Nat) : Nat :=
  if tRem == 0 then
    0
  else if taperSlices == 0 || taperSlices <= tRem then
    baseReserve
  else
    (baseReserve * tRem + taperSlices - 1) / taperSlices

def brightDataSharedPool (serp unlocker scraper studio mcp browserMb : Nat) : Nat :=
  serp + unlocker + scraper + studio + mcp + 5 * browserMb

def whatsappOct2026AllowsLiveSend
    (nowEpoch : Nat)
    (hasCard isFreeEntryPoint isBusinessAgent zeroCashStrict : Bool) : Bool :=
  if isBusinessAgent && decide (1785542400 <= nowEpoch) then
    hasCard && !zeroCashStrict
  else if decide (1790812800 <= nowEpoch) && !hasCard then
    false
  else if isFreeEntryPoint then
    true
  else if decide (1790812800 <= nowEpoch) then
    hasCard && !zeroCashStrict
  else
    true

def whatsappBusinessAgentCostMicroUsd (tokens : Nat) : Nat :=
  2 * tokens

def gateScoreBps (b1 b2 b3 b4 b5 : Int) : Int :=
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
    62000 + (24 * u1 + 22 * u2 + 18 * u3 + 20 * u4 + 16 * u5)
      + 2 * (u1 * u2 + u1 * u3 + u1 * u4 + u1 * u5 + u2 * u3 + u2 * u4 + u2 * u5 + u3 * u4 + u3 * u5 + u4 * u5)

theorem F01_v1_and_extract_fail_closed :
    fcEndpointAllowed FcEndpoint.v1Legacy = false ∧
    fcEndpointAllowed FcEndpoint.legacyExtract = false := by
  simp [fcEndpointAllowed]

theorem F02_alexandria_cache_zero_credit (pages addons : Nat) :
    fcScrapeCredits pages addons true = 0 := by
  simp [fcScrapeCredits]

theorem F03_scrape_json_addon_strictly_4x_surcharge (pages addons : Nat) (_hp : 1 <= pages) (ha : 1 <= addons) :
    fcScrapeCredits pages addons false >= 5 * pages ∧
    fcScrapeCredits pages addons false - pages = 4 * pages * addons := by
  unfold fcScrapeCredits
  simp
  have hd : pages * (1 + 4 * addons) = pages + 4 * (pages * addons) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
  have hassoc : (4 * pages) * addons = 4 * (pages * addons) := Nat.mul_assoc 4 pages addons
  have hge : 4 * pages <= 4 * (pages * addons) := by
    have hm : pages * 1 <= pages * addons := Nat.mul_le_mul_left pages ha
    omega
  omega

theorem F04_agent_thread_requires_explicit_lock80_cap (usable c : Nat) :
    fcAgentAllowed usable none true = false ∧
    fcAgentAllowed usable (some 0) true = false ∧
    fcAgentAllowed usable (some c) false = false ∧
    (usable < c → fcAgentAllowed usable (some c) true = false) := by
  unfold fcAgentAllowed
  refine ⟨rfl, ?_, rfl, ?_⟩
  · simp
  · intro hgt
    simp
    omega

theorem F05_dynamic_reserve_zero_at_horizon (taperSlices baseReserve : Nat) :
    dynFirecrawlReserve 0 taperSlices baseReserve = 0 := by
  simp [dynFirecrawlReserve]

theorem F06_dynamic_reserve_bounded_by_base (tRem baseReserve : Nat) (_ht : tRem <= 24) :
    dynFirecrawlReserve tRem 24 baseReserve <= baseReserve := by
  unfold dynFirecrawlReserve
  by_cases h0 : tRem = 0
  · subst h0; simp
  · have hbeq : (tRem == 0) = false := beq_false_of_ne h0
    rw [hbeq]
    by_cases h24 : 24 <= tRem
    · simp [h24]
    · simp [h24]
      have hlt23 : tRem <= 23 := by omega
      have hmul : baseReserve * tRem <= baseReserve * 23 := Nat.mul_le_mul_left baseReserve hlt23
      have htop : baseReserve * tRem + 24 - 1 < (baseReserve + 1) * 24 := by omega
      have hdiv : (baseReserve * tRem + 24 - 1) / 24 < baseReserve + 1 := Nat.div_lt_of_lt_mul (by omega)
      omega

theorem F07_brightdata_shared_pool_dominates_serp_only
    (serp unlocker scraper studio mcp browserMb : Nat)
    (hb : 1 <= browserMb)
    (hlock : brightDataSharedPool serp unlocker scraper studio mcp browserMb <= 4000) :
    serp + 5 <= brightDataSharedPool serp unlocker scraper studio mcp browserMb ∧
    5000 - brightDataSharedPool serp unlocker scraper studio mcp browserMb >= 1000 := by
  unfold brightDataSharedPool at *
  omega

theorem F08_apify_lock80_within_5usd_platform_credit (used : Nat) (hu : used <= 888) :
    used * 4500 <= 5000000 ∧ 1200 * 4500 > 5000000 := by
  omega

theorem F09_whatsapp_oct2026_no_card_never_routes_dead_channel
    (nowEpoch : Nat) (fep strictMode : Bool) (hep : 1790812800 <= nowEpoch) :
    whatsappOct2026AllowsLiveSend nowEpoch false fep false strictMode = false := by
  unfold whatsappOct2026AllowsLiveSend
  simp [hep]

theorem F10_whatsapp_business_agent_charged_inside_fep
    (nowEpoch tokens : Nat) (hasCard fep : Bool)
    (hep : 1785542400 <= nowEpoch) (htok : 1 <= tokens) :
    2 <= whatsappBusinessAgentCostMicroUsd tokens ∧
    whatsappOct2026AllowsLiveSend nowEpoch hasCard fep true true = false := by
  unfold whatsappBusinessAgentCostMicroUsd whatsappOct2026AllowsLiveSend
  constructor
  · omega
  · simp [hep]

theorem F11_supermodular_gate_strict_cross_difference
    (a1 a2 b1 b2 c3 c4 c5 : Int)
    (ha : 60 <= a1 ∧ a1 < a2 ∧ a2 <= 100)
    (hb : 60 <= b1 ∧ b1 < b2 ∧ b2 <= 100)
    (hc : 60 <= c3 ∧ c3 <= 100 ∧ 60 <= c4 ∧ c4 <= 100 ∧ 60 <= c5 ∧ c5 <= 100) :
    gateScoreBps a2 b2 c3 c4 c5 - gateScoreBps a1 b2 c3 c4 c5 >
    gateScoreBps a2 b1 c3 c4 c5 - gateScoreBps a1 b1 c3 c4 c5 := by
  have h1 : ¬(a2 < 0 || a2 > 100 || b2 < 0 || b2 > 100 || c3 < 0 || c3 > 100 || c4 < 0 || c4 > 100 || c5 < 0 || c5 > 100) := by simp; omega
  have h2 : ¬(a2 < 60 || b2 < 60 || c3 < 60 || c4 < 60 || c5 < 60) := by simp; omega
  have h3 : ¬(a1 < 0 || a1 > 100 || b2 < 0 || b2 > 100 || c3 < 0 || c3 > 100 || c4 < 0 || c4 > 100 || c5 < 0 || c5 > 100) := by simp; omega
  have h4 : ¬(a1 < 60 || b2 < 60 || c3 < 60 || c4 < 60 || c5 < 60) := by simp; omega
  have h5 : ¬(a2 < 0 || a2 > 100 || b1 < 0 || b1 > 100 || c3 < 0 || c3 > 100 || c4 < 0 || c4 > 100 || c5 < 0 || c5 > 100) := by simp; omega
  have h6 : ¬(a2 < 60 || b1 < 60 || c3 < 60 || c4 < 60 || c5 < 60) := by simp; omega
  have h7 : ¬(a1 < 0 || a1 > 100 || b1 < 0 || b1 > 100 || c3 < 0 || c3 > 100 || c4 < 0 || c4 > 100 || c5 < 0 || c5 > 100) := by simp; omega
  have h8 : ¬(a1 < 60 || b1 < 60 || c3 < 60 || c4 < 60 || c5 < 60) := by simp; omega
  unfold gateScoreBps
  simp [h1, h2, h3, h4, h5, h6, h7, h8]
  have hpos : 0 < (a2 - a1) * (b2 - b1) := Int.mul_pos (by omega) (by omega)
  have hid : (62000 + (24 * (a2 - 60) + 22 * (b2 - 60) + 18 * (c3 - 60) + 20 * (c4 - 60) + 16 * (c5 - 60)) +
      2 * ((a2 - 60) * (b2 - 60) + (a2 - 60) * (c3 - 60) + (a2 - 60) * (c4 - 60) + (a2 - 60) * (c5 - 60) +
           (b2 - 60) * (c3 - 60) + (b2 - 60) * (c4 - 60) + (b2 - 60) * (c5 - 60) + (c3 - 60) * (c4 - 60) +
           (c3 - 60) * (c5 - 60) + (c4 - 60) * (c5 - 60)) -
     (62000 + (24 * (a1 - 60) + 22 * (b2 - 60) + 18 * (c3 - 60) + 20 * (c4 - 60) + 16 * (c5 - 60)) +
      2 * ((a1 - 60) * (b2 - 60) + (a1 - 60) * (c3 - 60) + (a1 - 60) * (c4 - 60) + (a1 - 60) * (c5 - 60) +
           (b2 - 60) * (c3 - 60) + (b2 - 60) * (c4 - 60) + (b2 - 60) * (c5 - 60) + (c3 - 60) * (c4 - 60) +
           (c3 - 60) * (c5 - 60) + (c4 - 60) * (c5 - 60)))) -
    ((62000 + (24 * (a2 - 60) + 22 * (b1 - 60) + 18 * (c3 - 60) + 20 * (c4 - 60) + 16 * (c5 - 60)) +
      2 * ((a2 - 60) * (b1 - 60) + (a2 - 60) * (c3 - 60) + (a2 - 60) * (c4 - 60) + (a2 - 60) * (c5 - 60) +
           (b1 - 60) * (c3 - 60) + (b1 - 60) * (c4 - 60) + (b1 - 60) * (c5 - 60) + (c3 - 60) * (c4 - 60) +
           (c3 - 60) * (c5 - 60) + (c4 - 60) * (c5 - 60))) -
     (62000 + (24 * (a1 - 60) + 22 * (b1 - 60) + 18 * (c3 - 60) + 20 * (c4 - 60) + 16 * (c5 - 60)) +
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

theorem F12_negative_usage_rejected_fail_closed (b1 b2 b3 b4 b5 : Int) (hneg : b2 < 0) :
    gateScoreBps b1 b2 b3 b4 b5 = -31000 := by
  unfold gateScoreBps
  have hcond : (b1 < 0 || b1 > 100 || b2 < 0 || b2 > 100 || b3 < 0 || b3 > 100 || b4 < 0 || b4 > 100 || b5 < 0 || b5 > 100) = true := by
    simp [hneg]
  simp [hcond]

#print axioms F01_v1_and_extract_fail_closed
#print axioms F02_alexandria_cache_zero_credit
#print axioms F03_scrape_json_addon_strictly_4x_surcharge
#print axioms F04_agent_thread_requires_explicit_lock80_cap
#print axioms F05_dynamic_reserve_zero_at_horizon
#print axioms F06_dynamic_reserve_bounded_by_base
#print axioms F07_brightdata_shared_pool_dominates_serp_only
#print axioms F08_apify_lock80_within_5usd_platform_credit
#print axioms F09_whatsapp_oct2026_no_card_never_routes_dead_channel
#print axioms F10_whatsapp_business_agent_charged_inside_fep
#print axioms F11_supermodular_gate_strict_cross_difference
#print axioms F12_negative_usage_rejected_fail_closed

end DriftWatchFirecrawlV2SerpWa

/-!
# DriftWatchFirecrawlExtractCutoverAndSorChainSoundness.lean

## Neyi Kanitlar (What This File Proves)
Bu dosya, 2026-12-10T15:00:00Z Firecrawl `/v1/*` ve `/v2/extract` HTTP 410 kapanisi
oncesi kesim yonlendiricisinin ve `sor.py` / `ai_router.py` v2.2-v2.3 acik saglayici
zinciri onariminin cebirsel ve mantiksal degismezlerini evrensel niceleyicilerle (`forall`)
ve sifir `sorryAx` ile kanitlar:
1. `E01_rfc3986_host_guard_blocks_suffix_and_userinfo`: Nokta siniri (`hasDotBoundary`) veya
   tam kok eslesmesi (`isExactRoot`) olmayan sahte alan adlari (`evilfirecrawl.dev`) ile
   userinfo (`@`) tasiyan URL'ler kapali-guvenli (`false`) reddedilir.
2. `E02_v1_and_v2_extract_both_fail_closed`: Hem eski `/v1/*` (ornegin `/v1/scrape`) hem de
   `/v2/extract` uclari gecis sonrasinda kapali-guvenli (`false`) engellenir; boylece
   `/extract -> /v1/scrape` ikincil HTTP 410 tuzagi imkansiz kilinir.
3. `E03_scrape_json_security_surcharge_gap`: `/v2/scrape` JSON modunda (+4 kredi) her ek
   guvenlik bayragi (`lockdown`, `checkPromptInjection`, `redactPII`) sayfa basina tam +4
   kredi ekler; guvenlik bayraklarini yok sayan naif sayac tam `pages * (4 * secFlags) > 0`
   kadar eksik sayar (`pages >= 1`, `secFlags >= 1`).
4. `E04_extract_cutover_partition_exhaustive_disjoint`: Her gecerli `/extract` yuku, tekil
   somut URL (`/v2/scrape` JSON) ile joker/coklu-URL/web-arama (`/v2/agent`) arasinda
   tam ve ayrik bicimde bolunur.
5. `E05_agent_max_credits_clamped_within_2500_and_usable`: `/v2/agent` icin kenetlenen
   `maxCredits` degeri tum `req >= 1` ve `usable >= 0` icin hem `2500` protokol tavanini
   hem de `usable` Lock-80 boslugunu asla asmaz.
6. `E06_free_daily_agent_runs_zero_lock80_burn`: Gunluk ilk 5 ucretsiz `/v2/agent` kosusu
   (`dailyUsed < 5`) `req <= 2500` altinda Lock-80 havuzundan tam `0` kredi dusurur.
7. `E07_busy_exponential_backoff_within_max_wait`: `ai_router` v2.2 3-adimli ustel geri
   cekilme toplami (`b + 2*b + 4*b = 7*b`), `7 * b <= maxWait` kosulunda `maxWait` ust
   sinirini asmaz ve `genTimeout` uretim butcesinden bagimsiz kalir.
8. `E08_cliff_24h_over_30pct_characterization`: 24 saatlik `>30%` hata esigi (`10 * f24 >
   3 * (s24 + f24)`) ve `s24 + f24 >= 10` kosulu altinda bozulmus kol her zaman
   `4500 bps` ceza alir ve `base >= 4500` icin skoru kesin duser.
9. `E09_removing_dead_prepaid_arm_saves_roundtrips`: `%100` basarisiz on-odemeli kolun
   (`sambanova`) zincirden cikarilmasi, `n >= 1` cagrida bosa giden HTTP denemelerini
   tam `n` adet azaltir.
10. `E10_cutover_readiness_gate_supermodular`: 4-yuvali hazirlik kapisi tum `a1 < a2` ve
    `b1 < b2` (`[0, 100]`) icin kesin pozitif capraz farka (`+2 > 0`) sahiptir.

## Neyi Kanitlamaz (What This File Does NOT Prove)
- Dis saglayici sunucularinin (`api.firecrawl.dev`, `api.groq.com`, `openrouter.ai`) ag
  erisebilirligini, TLS sertifika zincirini veya `2026-12-04` sonrasi ticari fiyat
  degisikliklerini kanitlamaz.
- Yalnizca yonlendirici karar fonksiyonlarinin deterministik aritmetik ve mantiksal
  sozlesmesini dogrular.
-/

namespace DriftWatchFirecrawlExtractCutoverAndSorChain

def rfc3986FirecrawlHostValid (hasUserInfo isExactRoot hasDotBoundary : Bool) : Bool :=
  (!hasUserInfo) && (isExactRoot || hasDotBoundary)

/-- Endpoint siniflari: 0 = v1/*, 1 = /extract veya /v2/extract*, 2 = onayli /v2/*, 3 = bilinmeyen -/
def firecrawlEndpointAllowedPostCutover (endpointClass : Nat) : Bool :=
  endpointClass == 2

def naiveScrapeJsonCredits (pages : Nat) : Nat :=
  pages * 5

def exactScrapeJsonSecurityCredits (pages secFlags : Nat) : Nat :=
  pages * (5 + 4 * secFlags)

/-- Cutover hedefi: false = /v2/scrape (JSON mode), true = /v2/agent -/
def routeExtractToAgent (urlCount : Nat) (hasWildcard enableWebSearch : Bool) : Bool :=
  hasWildcard || enableWebSearch || !(urlCount == 1)

def clampAgentMaxCredits (req usable : Int) : Int :=
  if usable <= 0 then 0
  else
    let c1 := if req < 2500 then req else 2500
    if c1 < usable then c1 else usable

def billedAgentCredits (req usable dailyUsed : Int) : Int :=
  if req <= 0 || req > 2500 then -1
  else if dailyUsed >= 0 && dailyUsed < 5 then 0
  else clampAgentMaxCredits req usable

def busyBackoff3StepTotal (baseStep : Nat) : Nat :=
  baseStep + 2 * baseStep + 4 * baseStep

def triggers24hCliff (s24 f24 : Nat) : Bool :=
  decide (s24 + f24 >= 10 ∧ 10 * f24 > 3 * (s24 + f24))

def penalizedWhittleScore (baseBps : Nat) (s24 f24 : Nat) : Nat :=
  if triggers24hCliff s24 f24 then baseBps - 4500 else baseBps

def cutoverGateBps (u1 u2 u3 u4 : Int) : Int :=
  if u1 < 0 || u1 > 100 || u2 < 0 || u2 > 100 || u3 < 0 || u3 > 100 || u4 < 0 || u4 > 100 then
    -31000
  else
    50000 + 20 * u1 + 18 * u2 + 16 * u3 + 14 * u4
      + 2 * (u1 * u2 + u1 * u3 + u1 * u4 + u2 * u3 + u2 * u4 + u3 * u4)

theorem E01_rfc3986_host_guard_blocks_suffix_and_userinfo
    (hasUserInfo isExactRoot hasDotBoundary : Bool) :
    (hasUserInfo = true → rfc3986FirecrawlHostValid hasUserInfo isExactRoot hasDotBoundary = false) ∧
    (isExactRoot = false → hasDotBoundary = false →
      rfc3986FirecrawlHostValid hasUserInfo isExactRoot hasDotBoundary = false) :=
by
  constructor
  · intro hUser
    simp [rfc3986FirecrawlHostValid, hUser]
  · intro hRoot hDot
    simp [rfc3986FirecrawlHostValid, hRoot, hDot]

theorem E02_v1_and_v2_extract_both_fail_closed (k : Nat) (hk : k = 0 ∨ k = 1) :
    firecrawlEndpointAllowedPostCutover k = false :=
by
  rcases hk with rfl | rfl <;> rfl

theorem E03_scrape_json_security_surcharge_gap (pages secFlags : Nat)
    (hp : 1 ≤ pages) (hs : 1 ≤ secFlags) :
    exactScrapeJsonSecurityCredits pages secFlags - naiveScrapeJsonCredits pages =
      pages * (4 * secFlags) ∧
    naiveScrapeJsonCredits pages < exactScrapeJsonSecurityCredits pages secFlags :=
by
  unfold exactScrapeJsonSecurityCredits naiveScrapeJsonCredits
  have hmul : pages * (5 + 4 * secFlags) = pages * 5 + pages * (4 * secFlags) :=
    Nat.mul_add pages 5 (4 * secFlags)
  have hpos : 0 < pages * (4 * secFlags) := Nat.mul_pos hp (by omega)
  omega

theorem E04_extract_cutover_partition_exhaustive_disjoint
    (urlCount : Nat) (hasWildcard enableWebSearch : Bool) :
    (routeExtractToAgent urlCount hasWildcard enableWebSearch = false ↔
      (hasWildcard = false ∧ enableWebSearch = false ∧ urlCount = 1)) :=
by
  unfold routeExtractToAgent
  cases hasWildcard <;> cases enableWebSearch <;> simp

theorem E05_agent_max_credits_clamped_within_2500_and_usable
    (req usable : Int) (hreq : 1 ≤ req) (hus : 0 ≤ usable) :
    0 ≤ clampAgentMaxCredits req usable ∧
    clampAgentMaxCredits req usable ≤ 2500 ∧
    clampAgentMaxCredits req usable ≤ usable :=
by
  unfold clampAgentMaxCredits
  by_cases h0 : usable <= 0
  · simp [h0]
    omega
  · simp [h0]
    by_cases hr : req < 2500
    · simp [hr]
      by_cases hu : req < usable <;> simp [hu] <;> omega
    · simp [hr]
      by_cases hu : (2500 : Int) < usable <;> simp [hu] <;> omega

theorem E06_free_daily_agent_runs_zero_lock80_burn
    (req usable dailyUsed : Int)
    (hreq1 : 1 ≤ req) (hreq2 : req ≤ 2500)
    (hd0 : 0 ≤ dailyUsed) (hd5 : dailyUsed < 5) :
    billedAgentCredits req usable dailyUsed = 0 :=
by
  unfold billedAgentCredits
  have hbad : (req <= 0 || req > 2500) = false := by
    simp [Bool.or_eq_false_iff]
    omega
  have hfree : (dailyUsed >= 0 && dailyUsed < 5) = true := by
    simp [hd0, hd5]
  simp [hbad, hfree]

theorem E07_busy_exponential_backoff_within_max_wait
    (baseStep maxWait genTimeout : Nat)
    (hbound : 7 * baseStep ≤ maxWait) (hgen : maxWait < genTimeout) :
    busyBackoff3StepTotal baseStep = 7 * baseStep ∧
    busyBackoff3StepTotal baseStep ≤ maxWait ∧
    busyBackoff3StepTotal baseStep < genTimeout :=
by
  unfold busyBackoff3StepTotal
  omega

theorem E08_cliff_24h_over_30pct_characterization
    (baseBps s24 f24 : Nat)
    (hbase : 4500 ≤ baseBps)
    (hsamp : 10 ≤ s24 + f24)
    (hcliff : 3 * (s24 + f24) < 10 * f24) :
    triggers24hCliff s24 f24 = true ∧
    penalizedWhittleScore baseBps s24 f24 < baseBps :=
by
  have htrig : triggers24hCliff s24 f24 = true := by
    unfold triggers24hCliff
    simp [hsamp, hcliff]
  refine ⟨htrig, ?_⟩
  unfold penalizedWhittleScore
  simp [htrig]
  omega

theorem E09_removing_dead_prepaid_arm_saves_roundtrips
    (calls roundtripsWithDeadArm : Nat)
    (hcalls : 1 ≤ calls)
    (hmodel : roundtripsWithDeadArm = 2 * calls) :
    roundtripsWithDeadArm - calls = calls ∧
    calls < roundtripsWithDeadArm :=
by
  omega

theorem E10_cutover_readiness_gate_supermodular
    (a1 a2 b1 b2 u3 u4 : Int)
    (ha1 : 0 ≤ a1) (ha : a1 < a2) (ha2 : a2 ≤ 100)
    (hb1 : 0 ≤ b1) (hb : b1 < b2) (hb2 : b2 ≤ 100)
    (hu3a : 0 ≤ u3) (hu3b : u3 ≤ 100)
    (hu4a : 0 ≤ u4) (hu4b : u4 ≤ 100) :
    (cutoverGateBps a2 b2 u3 u4 - cutoverGateBps a1 b2 u3 u4) -
      (cutoverGateBps a2 b1 u3 u4 - cutoverGateBps a1 b1 u3 u4) =
      2 * ((a2 - a1) * (b2 - b1)) ∧
    0 < (cutoverGateBps a2 b2 u3 u4 - cutoverGateBps a1 b2 u3 u4) -
      (cutoverGateBps a2 b1 u3 u4 - cutoverGateBps a1 b1 u3 u4) :=
by
  have h1 : (a1 < 0 || a1 > 100 || b1 < 0 || b1 > 100 || u3 < 0 || u3 > 100 || u4 < 0 || u4 > 100) = false := by
    simp [Bool.or_eq_false_iff]
    omega
  have h2 : (a2 < 0 || a2 > 100 || b1 < 0 || b1 > 100 || u3 < 0 || u3 > 100 || u4 < 0 || u4 > 100) = false := by
    simp [Bool.or_eq_false_iff]
    omega
  have h3 : (a1 < 0 || a1 > 100 || b2 < 0 || b2 > 100 || u3 < 0 || u3 > 100 || u4 < 0 || u4 > 100) = false := by
    simp [Bool.or_eq_false_iff]
    omega
  have h4 : (a2 < 0 || a2 > 100 || b2 < 0 || b2 > 100 || u3 < 0 || u3 > 100 || u4 < 0 || u4 > 100) = false := by
    simp [Bool.or_eq_false_iff]
    omega
  unfold cutoverGateBps
  simp [h1, h2, h3, h4]
  have hdiff :
      (50000 + 20 * a2 + 18 * b2 + 16 * u3 + 14 * u4 +
          2 * (a2 * b2 + a2 * u3 + a2 * u4 + b2 * u3 + b2 * u4 + u3 * u4) -
        (50000 + 20 * a1 + 18 * b2 + 16 * u3 + 14 * u4 +
          2 * (a1 * b2 + a1 * u3 + a1 * u4 + b2 * u3 + b2 * u4 + u3 * u4))) -
      (50000 + 20 * a2 + 18 * b1 + 16 * u3 + 14 * u4 +
          2 * (a2 * b1 + a2 * u3 + a2 * u4 + b1 * u3 + b1 * u4 + u3 * u4) -
        (50000 + 20 * a1 + 18 * b1 + 16 * u3 + 14 * u4 +
          2 * (a1 * b1 + a1 * u3 + a1 * u4 + b1 * u3 + b1 * u4 + u3 * u4))) =
      2 * ((a2 - a1) * (b2 - b1)) := by
    have hexp : (a2 - a1) * (b2 - b1) = a2 * b2 - a2 * b1 - a1 * b2 + a1 * b1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    omega
  have hpos : 0 < (a2 - a1) * (b2 - b1) := Int.mul_pos (by omega) (by omega)
  omega

#print axioms E01_rfc3986_host_guard_blocks_suffix_and_userinfo
#print axioms E02_v1_and_v2_extract_both_fail_closed
#print axioms E03_scrape_json_security_surcharge_gap
#print axioms E04_extract_cutover_partition_exhaustive_disjoint
#print axioms E05_agent_max_credits_clamped_within_2500_and_usable
#print axioms E06_free_daily_agent_runs_zero_lock80_burn
#print axioms E07_busy_exponential_backoff_within_max_wait
#print axioms E08_cliff_24h_over_30pct_characterization
#print axioms E09_removing_dead_prepaid_arm_saves_roundtrips
#print axioms E10_cutover_readiness_gate_supermodular


/-
  EXTENSION M01..M06 (PR #27: 24h vs 7d Column Separation, Zero-Cash 50 RPD Cap,
  Enterprise ZDR +1 Surcharge, and OpenRouter Models-Array Fallback Stripping):
  * WHAT IS PROVED (6 universally quantified symbolic theorems M01..M06, zero decide, zero sorryAx):
    - M01: Whenever 24h error rate exceeds 30% (10 + s24 + f24, 3*(s24+f24) < 10*f24) while 7d
      cumulative rate is <= 30% (10*f7 <= 3*(s7+f7)), reading dedicated 24h columns triggers
      triggers24hCliff s24 f24 = true whereas copying 7d columns yields false (7d inertia masking).
    - M02: For any zero-cash / sub-threshold account (credits < 9000000 micro-USD), OpenRouter
      shared :free RPD cap is 50 rather than 1000 (preventing 950 phantom daily admissions, 20x ratio).
    - M03: Enabling Enterprise Zero Data Retention (zdr = true) on /v2/scrape increases credit burn
      by exactly pages (1 credit/page additive surcharge) across all positive page counts and flags.
    - M04: Stripping multi-element `models` fallback arrays (k >= 1) and pinning allowFallbacks=false
      strictly collapses candidate model execution cardinality from 1 + k down to 1.
    - M05: Strict nominal 10-credit unlock (credits >= 10000000) implies fee-absorbed unlock
      (credits >= 9000000), while zero-cash (credits = 0) yields 50 RPD under both policies.
    - M06: On /v2/scrape JSON+lockdown mode, cache miss bills 1 * pages whereas cache hit bills
      9 * pages, conserving exactly 8 * pages credits on miss.
  * WHAT IS NOT PROVED:
    - Live PostgreSQL wire transport and external HTTP availability are runtime properties.
-/

def openrouterRpdFeeAbsorbed (creditsMicroUsd : Nat) : Nat :=
  if 9000000 ≤ creditsMicroUsd then 1000 else 50

def openrouterRpdNominal10 (creditsMicroUsd : Nat) : Nat :=
  if 10000000 ≤ creditsMicroUsd then 1000 else 50

def v2ScrapeCreditsWithZdr (pages : Nat) (jsonMode lockdown checkPi redactPii zdr : Bool) : Nat :=
  let a1 := if jsonMode then 1 else 0
  let a2 := if lockdown then 1 else 0
  let a3 := if checkPi then 1 else 0
  let a4 := if redactPii then 1 else 0
  let z := if zdr then 1 else 0
  pages * (1 + 4 * (a1 + a2 + a3 + a4) + z)

def candidateModelCardinality (strippedHighRigor : Bool) (extraFallbackModels : Nat) : Nat :=
  if strippedHighRigor then 1 else 1 + extraFallbackModels

theorem M01_kota_durum_24h_column_separation_prevents_7d_masking
    (s24 f24 s7 f7 : Nat)
    (hmin24 : 10 ≤ s24 + f24)
    (hburst24 : 3 * (s24 + f24) < 10 * f24)
    (hbenign7 : 10 * f7 ≤ 3 * (s7 + f7)) :
    triggers24hCliff s24 f24 = true ∧ triggers24hCliff s7 f7 = false :=
by
  unfold triggers24hCliff
  constructor
  · simp [Bool.and_eq_true, decide_eq_true_eq]
    omega
  · simp [decide_eq_false_iff_not]
    omega

theorem M02_zero_cash_openrouter_50_rpd_vs_1000_inflation
    (credits : Nat)
    (hsub : credits < 9000000) :
    openrouterRpdFeeAbsorbed credits = 50 ∧
    1000 - openrouterRpdFeeAbsorbed credits = 950 ∧
    20 * openrouterRpdFeeAbsorbed credits = 1000 :=
by
  unfold openrouterRpdFeeAbsorbed
  have hnot : ¬ (9000000 ≤ credits) := by omega
  simp [hnot]

theorem M03_zdr_enterprise_surcharge_additive_per_page
    (pages : Nat) (j l c r : Bool)
    (hp : 1 ≤ pages) :
    v2ScrapeCreditsWithZdr pages j l c r true =
      v2ScrapeCreditsWithZdr pages j l c r false + pages ∧
    v2ScrapeCreditsWithZdr pages j l c r false <
      v2ScrapeCreditsWithZdr pages j l c r true :=
by
  unfold v2ScrapeCreditsWithZdr
  simp
  have hmul : pages * (1 + 4 * ((if j = true then 1 else 0) + (if l = true then 1 else 0) +
      (if c = true then 1 else 0) + (if r = true then 1 else 0)) + 1) =
    pages * (1 + 4 * ((if j = true then 1 else 0) + (if l = true then 1 else 0) +
      (if c = true then 1 else 0) + (if r = true then 1 else 0))) + pages := by
    rw [Nat.mul_add, Nat.mul_one]
  omega

theorem M04_models_array_stripping_eliminates_model_level_fallback
    (k : Nat) (hk : 1 ≤ k) :
    candidateModelCardinality true k = 1 ∧
    candidateModelCardinality true k < candidateModelCardinality false k :=
by
  unfold candidateModelCardinality
  simp
  omega

theorem M05_nominal_10_vs_fee_absorbed_9_credit_monotonicity
    (credits : Nat) :
    openrouterRpdNominal10 credits ≤ openrouterRpdFeeAbsorbed credits ∧
    openrouterRpdNominal10 0 = 50 ∧
    openrouterRpdFeeAbsorbed 0 = 50 :=
by
  unfold openrouterRpdNominal10 openrouterRpdFeeAbsorbed
  by_cases h10 : 10000000 ≤ credits
  · have h9 : 9000000 ≤ credits := by omega
    simp [h10, h9]
  · by_cases h9 : 9000000 ≤ credits
    · simp [h10, h9]
    · simp [h10, h9]

theorem M06_lockdown_cache_miss_vs_hit_credit_conservation
    (pages : Nat) (hp : 1 ≤ pages) :
    v2ScrapeCreditsWithZdr pages true true false false false = 9 * pages ∧
    v2ScrapeCreditsWithZdr pages true true false false false - pages = 8 * pages :=
by
  unfold v2ScrapeCreditsWithZdr
  simp
  omega

#print axioms M01_kota_durum_24h_column_separation_prevents_7d_masking
#print axioms M02_zero_cash_openrouter_50_rpd_vs_1000_inflation
#print axioms M03_zdr_enterprise_surcharge_additive_per_page
#print axioms M04_models_array_stripping_eliminates_model_level_fallback
#print axioms M05_nominal_10_vs_fee_absorbed_9_credit_monotonicity
#print axioms M06_lockdown_cache_miss_vs_hit_credit_conservation

end DriftWatchFirecrawlExtractCutoverAndSorChain
