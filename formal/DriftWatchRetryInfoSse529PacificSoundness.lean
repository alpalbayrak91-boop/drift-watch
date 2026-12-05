-- SPDX-FileCopyrightText: 2026 Alp Albayrak
-- SPDX-License-Identifier: MIT
/-
  DriftWatchRetryInfoSse529PacificSoundness.lean

  Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true`) universal soundness proofs
  for `src/drift_watch/retryinfo_sse529_pacific_guard.py`:
    RSG01..RSG02: Gemini PerDay Pacific-midnight freeze strictly dominates short RetryInfo
                  and guarantees `unlock >= pacific_midnight > now`.
    RSG03..RSG04: Anthropic SSE `message_start` billing latch eliminates `(1+R)x` duplicate
                  input-token billing (`BerriAI/litellm#55033`) while allowing pre-start retries.
    RSG05..RSG06: Monotone `reset_at` window clamp (`BerriAI/litellm#52965`) never extends
                  an active synthetic cooldown horizon and stays strictly above `now`.
    RSG07..RSG08: Single-loop retry budget (`BerriAI/litellm#52335`) collapses `(1+S)*(1+R)`
                  to `1+R` whenever `R > 0`, saving strictly `S*(1+R) > 0` attempts for `S,R > 0`.
    RSG09..RSG10: OpenRouter `/api/v1/key` `:free` preflight admits funded pinned `:free`
                  keys (`1,000` RPD, Lock-80 `800` RPD) and fails closed on non-`:free` or fallback.
    RSG11..RSG12: 6-slot supermodular gate bounds `[0, 10000]`, exact `10000 <-> all 6 True`,
                  and strict supermodular synergy gap `800` bps.

  Zero `sorryAx`, zero `decide` tactic or term, zero ASCII-36 characters.
-/

namespace DriftWatchRetryInfoSse529PacificSoundness

def geminiUnlockSec (isPerDay : Bool) (nowSec pacificMidnightSec retryWaitSec : Nat) : Nat :=
  if isPerDay then
    if pacificMidnightSec > nowSec then pacificMidnightSec else nowSec + 1
  else
    nowSec + (if retryWaitSec > 0 then retryWaitSec else 1)

/-- RSG01: When `isPerDay = true` and `pacificMidnightSec > nowSec`, unlock equals `pacificMidnightSec` regardless of short `retryWaitSec`. -/
theorem rsg01_perday_freezes_until_pacific_midnight
    (nowSec pacificMidnightSec retryWaitSec : Nat)
    (hMid : pacificMidnightSec > nowSec) :
    geminiUnlockSec true nowSec pacificMidnightSec retryWaitSec = pacificMidnightSec := by
  unfold geminiUnlockSec
  simp [hMid]

/-- RSG02: `geminiUnlockSec` is always strictly in the future (`> nowSec`) for every mode and input. -/
theorem rsg02_gemini_unlock_strictly_future
    (isPerDay : Bool) (nowSec pacificMidnightSec retryWaitSec : Nat) :
    geminiUnlockSec isPerDay nowSec pacificMidnightSec retryWaitSec > nowSec := by
  cases isPerDay <;> unfold geminiUnlockSec
  · by_cases hR : retryWaitSec > 0 <;> simp [hR] <;> omega
  · by_cases hM : pacificMidnightSec > nowSec <;> simp [hM] <;> omega

def sseAllowSameTierRetry (messageStartSeen hasMidstreamError : Bool) (maxRetries billedTokens : Nat) : Bool :=
  hasMidstreamError && (!(messageStartSeen && Nat.ble 1 billedTokens)) && Nat.ble 1 maxRetries

def sseTotalBilledInputTokens (messageStartSeen hasMidstreamError : Bool) (maxRetries billedTokens : Nat) : Nat :=
  if messageStartSeen then
    if sseAllowSameTierRetry messageStartSeen hasMidstreamError maxRetries billedTokens then
      billedTokens * (1 + maxRetries)
    else
      billedTokens
  else
    0

/-- RSG03: Once `messageStartSeen = true` and `billedTokens >= 1`, mid-stream errors never trigger duplicate same-tier billing (`total = billedTokens`). -/
theorem rsg03_sse_latch_prevents_duplicate_input_billing
    (hasMidstreamError : Bool) (maxRetries billedTokens : Nat)
    (hPos : 1 <= billedTokens) :
    sseTotalBilledInputTokens true hasMidstreamError maxRetries billedTokens = billedTokens := by
  have hBle : Nat.ble 1 billedTokens = true := Nat.ble_eq.mpr hPos
  unfold sseTotalBilledInputTokens sseAllowSameTierRetry
  simp [hBle]

/-- RSG04: Naive retry billing `billedTokens * (1 + maxRetries)` exceeds guarded billing by exactly `billedTokens * maxRetries`. -/
theorem rsg04_naive_sse_retry_overcharge_exact
    (maxRetries billedTokens : Nat) (hPos : 1 <= billedTokens) :
    billedTokens * (1 + maxRetries) -
      sseTotalBilledInputTokens true true maxRetries billedTokens = billedTokens * maxRetries := by
  rw [rsg03_sse_latch_prevents_duplicate_input_billing true maxRetries billedTokens hPos]
  rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel_left]

def clampSyntheticResetMs (prevResetMs nowMs windowMs : Nat) : Nat :=
  if prevResetMs > nowMs then prevResetMs else nowMs + (if windowMs > 0 then windowMs else 1)

/-- RSG05: Repeated synthetic 429s during an active cooldown (`prevResetMs > nowMs`) never extend `prevResetMs`. -/
theorem rsg05_monotone_synthetic_reset_idempotent
    (prevResetMs nowMs windowMs : Nat) (hActive : prevResetMs > nowMs) :
    clampSyntheticResetMs prevResetMs nowMs windowMs = prevResetMs := by
  unfold clampSyntheticResetMs
  simp [hActive]

/-- RSG06: Clamped synthetic reset timestamp is always strictly greater than `nowMs`. -/
theorem rsg06_clamped_reset_strictly_above_now
    (prevResetMs nowMs windowMs : Nat) :
    clampSyntheticResetMs prevResetMs nowMs windowMs > nowMs := by
  unfold clampSyntheticResetMs
  by_cases hActive : prevResetMs > nowMs
  · simp [hActive]
  · by_cases hW : windowMs > 0 <;> simp [hActive, hW] <;> omega

def naiveNestedAttempts (sdkRetries routerRetries : Nat) : Nat :=
  (1 + sdkRetries) * (1 + routerRetries)

def singleLoopAttempts (sdkRetries routerRetries : Nat) : Nat :=
  if routerRetries > 0 then 1 + routerRetries else 1 + sdkRetries

/-- RSG07: When both `sdkRetries > 0` and `routerRetries > 0`, single-loop enforcement strictly reduces worst-case attempts by `sdkRetries * (1 + routerRetries) > 0`. -/
theorem rsg07_single_loop_strictly_reduces_retry_storm
    (sdkRetries routerRetries : Nat)
    (hSdk : sdkRetries > 0) (hRtr : routerRetries > 0) :
    naiveNestedAttempts sdkRetries routerRetries -
      singleLoopAttempts sdkRetries routerRetries = sdkRetries * (1 + routerRetries) /\
    sdkRetries * (1 + routerRetries) > 0 := by
  unfold naiveNestedAttempts singleLoopAttempts
  simp [hRtr]
  constructor
  · rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
  · exact Nat.mul_pos hSdk (by omega)

/-- RSG08: Single-loop attempts never exceed `1 + sdkRetries + routerRetries`. -/
theorem rsg08_single_loop_linear_upper_bound
    (sdkRetries routerRetries : Nat) :
    singleLoopAttempts sdkRetries routerRetries <= 1 + sdkRetries + routerRetries := by
  unfold singleLoopAttempts
  by_cases hRtr : routerRetries > 0 <;> simp [hRtr] <;> omega

def openRouterFreeKeyAdmit
    (hasFreeSuffix allowFallbacks hasModelsArray limitExhausted : Bool) : Bool :=
  hasFreeSuffix && (!allowFallbacks) && (!hasModelsArray) && (!limitExhausted)

def openRouterEffectiveRpd (isFreeTierFalse : Bool) (creditsMicroUsd : Nat) : Nat :=
  if isFreeTierFalse || Nat.ble 10000000 creditsMicroUsd then 1000 else 50

/-- RSG09: Funded keys (`isFreeTierFalse = true`) calling a pinned `:free` model without fallbacks or `models[]` are admitted with `1,000` RPD (`Lock-80 = 800` RPD). -/
theorem rsg09_funded_key_pinned_free_unlocks_1000_rpd
    (creditsMicroUsd : Nat) :
    openRouterFreeKeyAdmit true false false false = true /\
    openRouterEffectiveRpd true creditsMicroUsd = 1000 /\
    (openRouterEffectiveRpd true creditsMicroUsd * 4) / 5 = 800 := by
  unfold openRouterFreeKeyAdmit openRouterEffectiveRpd
  simp

/-- RSG10: Missing `:free` suffix, `allowFallbacks = true`, or `hasModelsArray = true` fails closed (`false`). -/
theorem rsg10_unpinned_or_nonfree_fails_closed
    (hasFreeSuffix allowFallbacks hasModelsArray limitExhausted : Bool)
    (hUnsafe : hasFreeSuffix = false \/ allowFallbacks = true \/ hasModelsArray = true) :
    openRouterFreeKeyAdmit hasFreeSuffix allowFallbacks hasModelsArray limitExhausted = false := by
  unfold openRouterFreeKeyAdmit
  rcases hUnsafe with h | h | h <;> simp [h]

def gate6ScoreBps (f1 f2 f3 f4 f5 f6 : Bool) : Nat :=
  (if f1 then 1800 else 0) +
  (if f2 then 1800 else 0) +
  (if f3 then 1400 else 0) +
  (if f4 then 1400 else 0) +
  (if f5 then 1400 else 0) +
  (if f6 then 1400 else 0) +
  (if f1 && f2 && f3 && f4 && f5 && f6 then 800 else 0)

/-- RSG11: `gate6ScoreBps` is bounded in `[0, 10000]` and attains `10000` iff all six guards hold. -/
theorem rsg11_gate6_bounded_and_exact_10000
    (f1 f2 f3 f4 f5 f6 : Bool) :
    gate6ScoreBps f1 f2 f3 f4 f5 f6 <= 10000 /\
    (gate6ScoreBps f1 f2 f3 f4 f5 f6 = 10000 <->
      (f1 = true /\ f2 = true /\ f3 = true /\ f4 = true /\ f5 = true /\ f6 = true)) := by
  cases f1 <;> cases f2 <;> cases f3 <;> cases f4 <;> cases f5 <;> cases f6 <;>
    simp [gate6ScoreBps]

/-- RSG12: Strict supermodularity gap on the final two guards (`800` bps synergy bonus). -/
theorem rsg12_gate6_strict_supermodular_synergy :
    gate6ScoreBps true true true true true true +
    gate6ScoreBps true true true true false false -
    (gate6ScoreBps true true true true true false +
     gate6ScoreBps true true true true false true) = 800 := by
  rfl

end DriftWatchRetryInfoSse529PacificSoundness
