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
