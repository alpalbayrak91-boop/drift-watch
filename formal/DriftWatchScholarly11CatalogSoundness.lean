-- SPDX-FileCopyrightText: 2026 Alp Albayrak
-- SPDX-License-Identifier: MIT
-- Drift-Watch v4.1 — Pure-Init Lean 4 Formal Soundness Kernel (Part 5: 12-Catalog Scholarly Quota Router)
-- Zero external dependencies (Init only); zero sorry; zero decide numeric shortcuts.

set_option autoImplicit false
set_option warningAsError true

namespace DriftWatch.Scholarly11CatalogSoundness

/-- INSPIRE-HEP (15 req/5s) & OpenAIRE (1h sliding window) counting-429 step:
    even blocked 429 requests increment the sliding-window counter when retryDelayMs < windowMs. -/
def counting429NextUsed (usedBefore retryDelayMs windowMs : Nat) : Nat :=
  if windowMs <= retryDelayMs then 0
  else usedBefore + 1

theorem S01_counting429_eager_retry_livelock
    (usedBefore cap retryDelayMs windowMs : Nat)
    (hOver : cap <= usedBefore)
    (hEager : retryDelayMs < windowMs) :
    cap < counting429NextUsed usedBefore retryDelayMs windowMs
    ∧ usedBefore < counting429NextUsed usedBefore retryDelayMs windowMs := by
  unfold counting429NextUsed
  split <;> omega

theorem S02_counting429_full_window_cooldown_clears
    (usedBefore cap cooldownMs windowMs : Nat)
    (hCap : 1 <= cap)
    (hWait : windowMs <= cooldownMs) :
    counting429NextUsed usedBefore cooldownMs windowMs = 0
    ∧ counting429NextUsed usedBefore cooldownMs windowMs < cap := by
  unfold counting429NextUsed
  split <;> omega

/-- Unpaywall v2 post-2026-09-18 route code:
    0 = DIRECT_DOI_OK, 1 = REDIRECT_SEARCH_TO_OPENALEX_FILTER (avoids HTTP 410 Gone), 2 = BLOCK_MISSING_EMAIL -/
def routeUnpaywallV2 (isSearchEndpoint hasEmail : Bool) : Nat :=
  if isSearchEndpoint then 1
  else if hasEmail then 0
  else 2

theorem S03_unpaywall_sept2026_410_sunset_redirect (isSearch hasEmail : Bool) :
    (isSearch = true → routeUnpaywallV2 isSearch hasEmail = 1)
    ∧ (routeUnpaywallV2 isSearch hasEmail = 0 ↔ (isSearch = false ∧ hasEmail = true))
    ∧ (routeUnpaywallV2 isSearch hasEmail = 2 ↔ (isSearch = false ∧ hasEmail = false)) := by
  unfold routeUnpaywallV2
  cases isSearch <;> cases hasEmail <;> simp

/-- OpenAlex v2.1 dual-clock admission:
    0 = ALLOW, 1 = PACE_WINDOW_COOLDOWN_300S (false-zero 429 safe), 2 = DAILY_EXHAUSTED_LOCK -/
def openAlexDualClockState (dailySpent paceSpent itemCost dailyCap paceCap : Nat) : Nat :=
  if dailyCap < dailySpent + itemCost then 2
  else if paceCap < paceSpent + itemCost then 1
  else 0

theorem S04_openalex_pace_vs_daily_false_zero_separation
    (dailySpent paceSpent itemCost dailyCap paceCap : Nat) :
    (openAlexDualClockState dailySpent paceSpent itemCost dailyCap paceCap = 0 ↔
      (dailySpent + itemCost <= dailyCap ∧ paceSpent + itemCost <= paceCap))
    ∧ (openAlexDualClockState dailySpent paceSpent itemCost dailyCap paceCap = 1 ↔
      (dailySpent + itemCost <= dailyCap ∧ paceCap < paceSpent + itemCost))
    ∧ (openAlexDualClockState dailySpent paceSpent itemCost dailyCap paceCap = 2 ↔
      dailyCap < dailySpent + itemCost) := by
  unfold openAlexDualClockState
  split
  · rename_i hd
    simp [hd]
    omega
  · rename_i hd
    split
    · rename_i hp
      simp [hd, hp]
      omega
    · rename_i hp
      simp [hd, hp]
      omega

theorem S05_openalex_pipe_batch_100x_savings
    (nDois : Nat) (hLo : 1 <= nDois) (hHi : nDois <= 100) :
    let batchFilterMicroUsd := 100
    let naiveSearchMicroUsd := 1000 * nDois
    batchFilterMicroUsd + 900 <= naiveSearchMicroUsd
    ∧ batchFilterMicroUsd <= 100 := by
  dsimp only
  omega

def conditionalPollParseTokens (etagHit : Bool) (fullParseTokens : Nat) : Nat :=
  if etagHit then 0 else fullParseTokens

theorem S06_rfc9110_etag_304_zero_parse_budget_monotonicity
    (etagHit : Bool) (fullParseTokens : Nat) :
    conditionalPollParseTokens etagHit fullParseTokens <= fullParseTokens
    ∧ (etagHit = true → conditionalPollParseTokens etagHit fullParseTokens = 0) := by
  unfold conditionalPollParseTokens
  cases etagHit <;> simp

def arxivTouAdmissible (activeConns elapsedMs : Nat) : Bool :=
  (activeConns == 0) && (decide (3000 <= elapsedMs))

theorem S07_arxiv_single_connection_3s_spacing_sound (activeConns elapsedMs : Nat) :
    arxivTouAdmissible activeConns elapsedMs = true ↔ (activeConns = 0 ∧ 3000 <= elapsedMs) := by
  unfold arxivTouAdmissible
  simp [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]

def whittlePriority (aoiUrgency freshnessBonus penalty429 : Int) : Int :=
  aoiUrgency + freshnessBonus - penalty429

theorem S08_discrete_whittle_index_monotone_in_aoi_and_429
    (u1 u2 b p1 p2 : Int) (hu : u1 <= u2) (hp : p1 <= p2) :
    whittlePriority u1 b p2 <= whittlePriority u2 b p1 := by
  unfold whittlePriority
  omega

def zeroCashAdmissible (paidOverride : Bool) (cashMicroUsd : Nat) : Bool :=
  if paidOverride then true else (cashMicroUsd == 0)

theorem S09_zero_cash_12catalog_invariant (cashMicroUsd : Nat) :
    zeroCashAdmissible false cashMicroUsd = true ↔ cashMicroUsd = 0 := by
  unfold zeroCashAdmissible
  simp [beq_iff_eq]

def escrowRealizedPayout (pledged minThreshold : Nat) : Nat :=
  if minThreshold <= pledged then pledged else 0

theorem S10_manifund_escrow_min_threshold_dominance
    (pledged minLow minHigh : Nat) (hPos : 1 <= minLow) (hMin : minLow <= minHigh) :
    escrowRealizedPayout pledged minHigh <= escrowRealizedPayout pledged minLow
    ∧ ((minLow <= pledged ∧ pledged < minHigh) →
        0 < escrowRealizedPayout pledged minLow ∧ escrowRealizedPayout pledged minHigh = 0) := by
  unfold escrowRealizedPayout
  split
  · rename_i hH
    split
    · omega
    · omega
  · rename_i hH
    split
    · omega
    · omega

theorem S11_empirical_iqr_ask_band_soundness
    (q1 q2 q3 : Int) (h12 : q1 <= q2) (h23 : q2 <= q3) :
    0 <= q3 - q1 ∧ q1 <= (q1 + q3) / 2 ∧ (q1 + q3) / 2 <= q3 := by
  omega

def timeoutBreakerAllows (consecTimeouts : Nat) : Bool :=
  decide (consecTimeouts < 2)

theorem S12_two_strike_timeout_breaker_bounds_waste
    (consecTimeouts timeoutMs : Nat) :
    (timeoutBreakerAllows consecTimeouts = false ↔ 2 <= consecTimeouts)
    ∧ (consecTimeouts <= 2 → consecTimeouts * timeoutMs <= 2 * timeoutMs) := by
  unfold timeoutBreakerAllows
  refine ⟨?_, ?_⟩
  · simp [decide_eq_false_iff_not]
  · intro hle
    exact Nat.mul_le_mul_right timeoutMs hle

#print axioms S01_counting429_eager_retry_livelock
#print axioms S02_counting429_full_window_cooldown_clears
#print axioms S03_unpaywall_sept2026_410_sunset_redirect
#print axioms S04_openalex_pace_vs_daily_false_zero_separation
#print axioms S05_openalex_pipe_batch_100x_savings
#print axioms S06_rfc9110_etag_304_zero_parse_budget_monotonicity
#print axioms S07_arxiv_single_connection_3s_spacing_sound
#print axioms S08_discrete_whittle_index_monotone_in_aoi_and_429
#print axioms S09_zero_cash_12catalog_invariant
#print axioms S10_manifund_escrow_min_threshold_dominance
#print axioms S11_empirical_iqr_ask_band_soundness
#print axioms S12_two_strike_timeout_breaker_bounds_waste

end DriftWatch.Scholarly11CatalogSoundness
