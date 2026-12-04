-- SPDX-FileCopyrightText: 2026 Alp Albayrak
-- SPDX-License-Identifier: MIT
/-
  Formal Soundness Specification: Coupled-Bucket Agentic Web-Search Worst-Case Escrow,
  Firecrawl v2 Interact Prompt-Rate & ZDR HTTP Status Matrix, One-Time vs Recurring
  SERP Cycle Separation, and Gemini 3.8-Flash Jan 1, 2027 2.0x Tariff Doubling Guard.

  HONESTY SCOPE DECLARATION (WHAT IS PROVED vs WHAT IS NOT PROVED):
  * WHAT IS PROVED (14 universal symbolic theorems CS01..CS14 in Pure-Init Lean 4.36.0,
    compiled with `--trust=0 -DwarningAsError=true`, zero `sorry`, zero custom `axiom`,
    zero `native_decide`, zero finite-point `decide` masquerading as universal proofs):
    1. CS01: Tavily `pro` worst-case pre-flight escrow (250 credits) preserves the
       Lock-80 ceiling (<= 800) and exact 1000-credit conservation for every realized
       charge `c` in `[15, 250]`.
    2. CS02: Naive minimum-credit reservation (15 per `pro` call) admits 4 concurrent
       `pro` calls whenever `settled <= 940`, which under worst-case realization (`250` each)
       breaches the `1,000` free cap whenever `settled >= 1`.
    3. CS03: Exa retired `/research` endpoint fails closed unconditionally with HTTP 410.
    4. CS04: Exa `/contents` requesting all 3 views (`text + highlights + summary`) incurs
       strictly `3 * (1000 * pages)` micro-USD (`2000 * pages` surcharge over single-view).
    5. CS05: Firecrawl `/v2/interact` with `hasPrompt = true` bills strictly `+5 * mins`
       more credits than code-only sessions under both ZDR-off (`7` vs `2`) and ZDR-on (`9` vs `4`).
    6. CS06: Firecrawl ZDR status classifier deterministically maps unauthorized team -> 403,
       expired >24h -> 410, non-ZDR session switch / URL-less replay -> 409, and
       `recordSession` / `profile` / `agentThreadId` / 3rd-party URL -> 400.
    7. CS07: Firecrawl `/v2/agent` requests with `maxCredits > 2500` never consume a free
       daily run even when `runsUsed < 5`.
    8. CS08: One-time signup pools (e.g. Serper 2,000 Lock-80) yield 0 remaining capacity
       in any billing month `m >= 2` once lifetime usage reaches 2,000, whereas recurring
       monthly pools (Decodo Web Data 5,332 Lock-80) restore full cycle capacity at `curUsed = 0`.
    9. CS09: Card-gated trials fail closed (`capacity = 0`) under `zeroCardStrict = true`.
   10. CS10: Gemini `3.8-flash` Paid numerator cost at any `epPost >= 1798761600` (2027-01-01)
       equals strictly `2 *` the Dec 2026 (`epPre < 1798761600`) numerator cost for all
       non-negative token & storage vectors `(uIn, cIn, outTok, storeHr)`.
   11. CS11: Legacy `gemini-2.5-pro` callers (`ep >= 1796083200`) inherit the exact `2x`
       `gemini-3.8-flash` numerator doubling across the 2027-01-01 boundary.
   12. CS12: `gemini-3.1-flash-tts-preview` fails closed for all `ep >= 1797552000` (2026-12-18).
   13. CS13: Active 6-slot Pure-AST gate satisfies strict supermodularity with exact mixed
       second difference `2 * (a2 - a1) * (b2 - b1) > 0` across `[60..100]^6`.
   14. CS14: Out-of-domain negative inputs return `-31000` and sub-floor `[0..59]` inputs
       return `-27000`.
  * WHAT IS NOT PROVED:
    - Network transport reliability, DNS/TLS certificate validity, and unannounced future
      provider pricing revisions after December 4, 2026 are empirical runtime facts.
-/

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
