/- 
SPDX-FileCopyrightText: 2026 Alp Albayrak
SPDX-License-Identifier: MIT

DriftWatchHazardWhittleDialectSoundness.lean

NE KANITLAR / WHAT THIS FILE PROVES (10 Universal Nat/Bool Theorems, 0 sorry, no finite-point-only checks):
1. `tri_scale_expired_epoch_ms_zero_vs_legacy_bug`: For all `rawMs nowSec cap : Nat`, if `1000000000000 <= rawMs`
   and `rawMs <= 1000 * nowSec` (an already-expired 13-digit Unix-epoch-millisecond `X-RateLimit-Reset` header),
   `resolveTriScaleResetSec rawMs nowSec cap = 0`, whereas legacy 2-way `legacyTwoWayResetSec rawMs nowSec cap`
   falsely stalls for `cap` seconds whenever `cap <= rawMs - nowSec`.
2. `tri_scale_future_epoch_ms_exact_ceil`: For all `nowSec deltaSec cap : Nat`, if `1000000000 <= nowSec`,
   `0 < deltaSec`, and `deltaSec <= cap`, `resolveTriScaleResetSec (1000 * (nowSec + deltaSec)) nowSec cap = deltaSec`.
3. `tri_scale_reset_bounded_all_scales`: For all `raw nowSec cap : Nat`,
   `resolveTriScaleResetSec raw nowSec cap <= cap` across relative seconds, epoch seconds, and epoch milliseconds.
4. `openrouter_fee_absorbed_rpd_decoupled_from_free_flag`: For all `creditsMicro : Nat` and `isFreeFlag : Bool`,
   if `creditsMicro < 9000000` (`< 9.00 USD` all-time credits), `openRouterFreeRpd creditsMicro isFreeFlag = 50`
   even when `isFreeFlag = false` (e.g. 5.00 USD purchase); if `9000000 <= creditsMicro`,
   `openRouterFreeRpd creditsMicro isFreeFlag = 1000` (`20 * 50`).
5. `openrouter_ephemeral_expires_at_halves_key_writes`: For all `jobs : Nat`,
   `2 * keyMgmtWrites true jobs = keyMgmtWrites false jobs`; furthermore, at `jobs = 8000`,
   `expires_at` satisfies Lock-80 (`5 * keyMgmtWrites true 8000 <= 4 * 10000`) while manual delete
   exceeds the 10,000 RPD key-management ceiling (`10000 < keyMgmtWrites false 8000`).
6. `groq_cached_tokens_exempt_and_bounded`: For all `prompt cached completion : Nat`,
   `groqBillableTokens prompt cached completion <= prompt + completion`, and whenever `prompt <= cached`,
   `groqBillableTokens prompt cached completion = completion`.
7. `groq_qwen38_four_axis_lock80_prevents_legacy_18k_429`: Universal soundness proving that
   `admitGroqQwen38Lock80 rpmUsed rpdUsed tpmUsed tpdUsed prompt cached completion = true` implies
   `rpmUsed + 1 <= 30`, `rpdUsed + 1 <= 800` (`< 1000`), `tpmUsed + billable <= 6400` (`< 8000`), and
   `tpdUsed + billable <= 160000` (`< 200000`), while legacy `18000`-TPM admission (`7500 + 1000 <= 18000`)
   breaches the true `8000` TPM ceiling (`8000 < 7500 + 1000`).
8. `groq_go_duration_ms_monotone_homomorphism`: For all `h1 h2 m1 m2 s1 s2 ms1 ms2 : Nat`,
   `groqGoDurationMs (h1 + h2) (m1 + m2) (s1 + s2) (ms1 + ms2) = groqGoDurationMs h1 m1 s1 ms1 + groqGoDurationMs h2 m2 s2 ms2`.
9. `beta_quarantine_vetoes_failed_provider`: For all `failures : Nat`, if `4 <= failures`
   (including SambaNova 20/20 HTTP failures with 0 successes), `betaPosteriorAdmissible 0 failures = false`.
10. `sse_midstream_429_blocks_clean_completion`: For all `httpStatus sseErrCode : Nat` and `finishErr : Bool`,
    if `sseErrCode = 429 ∨ finishErr = true`, `isCleanInferenceSuccess httpStatus sseErrCode finishErr = false`
    even when `httpStatus = 200`.

NE KANITLAMAZ / WHAT THIS FILE DOES NOT PROVE:
- Does not model network RTT variance, TLS handshake failures, or undocumented mid-day provider cap edits;
  empirical 24h/7d PG17 ledger replay and 500-seed CRN behavior are verified in the companion Python test suite.
-/

namespace DriftWatch.HazardWhittleDialect

def epochSecPivot : Nat := 1000000000
def epochMsPivot  : Nat := 1000000000000

/-- Legacy 2-way reset resolver (only splits at 10^9) for formal regression comparison. -/
def legacyTwoWayResetSec (raw nowSec cap : Nat) : Nat :=
  if decide (epochSecPivot <= raw) then
    min (raw - nowSec) cap
  else
    min raw cap

/-- Tri-scale reset resolver: < 10^9 relative sec, [10^9, 10^12) epoch sec, >= 10^12 epoch ms (ceil sec). -/
def resolveTriScaleResetSec (raw nowSec cap : Nat) : Nat :=
  if decide (epochMsPivot <= raw) then
    if decide (raw <= 1000 * nowSec) then
      0
    else
      min ((raw - 1000 * nowSec + 999) / 1000) cap
  else if decide (epochSecPivot <= raw) then
    if decide (raw <= nowSec) then 0 else min (raw - nowSec) cap
  else
    min raw cap

/-- OpenRouter Nov 22, 2026 fee-absorbed 9.00 USD (9,000,000 micro-USD) threshold, independent of isFreeTier. -/
def openRouterFreeRpd (allTimeCreditsMicroUsd : Nat) (_isFreeTierFlag : Bool) : Nat :=
  if decide (9000000 <= allTimeCreditsMicroUsd) then 1000 else 50

/-- OpenRouter key-management writes: expires_at on creation = 1 write/job; manual POST + DELETE = 2 writes/job. -/
def keyMgmtWrites (useExpiresAt : Bool) (jobs : Nat) : Nat :=
  if useExpiresAt then jobs else 2 * jobs

/-- Groq billable token count under prompt-cache exemption. -/
def groqBillableTokens (promptTokens cachedTokens maxCompletionTokens : Nat) : Nat :=
  (promptTokens - cachedTokens) + maxCompletionTokens

/-- Groq Go duration string value `(h, m, s, ms)` normalized to exact milliseconds. -/
def groqGoDurationMs (hours minutes seconds millis : Nat) : Nat :=
  3600000 * hours + 60000 * minutes + 1000 * seconds + millis

/-- Groq Free Plan 4-axis Lock-80 admission for `qwen/qwen3.8-27b` and `openai/gpt-oss-120b` (30 / 1000 / 8000 / 200000). -/
def admitGroqQwen38Lock80
    (rpmUsed rpdUsed tpmUsed tpdUsed prompt cached completion : Nat) : Bool :=
  let bill := groqBillableTokens prompt cached completion
  decide (rpmUsed + 1 <= 30) &&
  decide (5 * (rpdUsed + 1) <= 4 * 1000) &&
  decide (5 * (tpmUsed + bill) <= 4 * 8000) &&
  decide (5 * (tpdUsed + bill) <= 4 * 200000)

/-- Beta(1,1) Laplace-smoothed posterior mean >= 20% (`5 * (1 + s) >= 2 + s + f`). -/
def betaPosteriorAdmissible (successes failures : Nat) : Bool :=
  decide (2 + successes + failures <= 5 * (1 + successes))

/-- OpenRouter mid-stream SSE error guard: HTTP 200 with embedded 429 or finish_reason="error" is NOT clean success. -/
def isCleanInferenceSuccess (httpStatus sseErrorCode : Nat) (finishReasonError : Bool) : Bool :=
  decide (200 <= httpStatus) && decide (httpStatus < 300) && !(sseErrorCode == 429) && !finishReasonError

theorem tri_scale_expired_epoch_ms_zero_vs_legacy_bug (rawMs nowSec cap : Nat)
    (hms : epochMsPivot <= rawMs) (hexp : rawMs <= 1000 * nowSec)
    (hcap : cap <= rawMs - nowSec) :
    resolveTriScaleResetSec rawMs nowSec cap = 0 ∧
    legacyTwoWayResetSec rawMs nowSec cap = cap := by
  unfold resolveTriScaleResetSec legacyTwoWayResetSec epochMsPivot epochSecPivot at *
  have h1 : decide (1000000000000 <= rawMs) = true := decide_eq_true hms
  have h2 : decide (rawMs <= 1000 * nowSec) = true := decide_eq_true hexp
  have h3 : decide (1000000000 <= rawMs) = true := by
    rw [decide_eq_true_eq]
    omega
  simp [h1, h2, h3, Nat.min_eq_right hcap]

theorem tri_scale_future_epoch_ms_exact_ceil (nowSec deltaSec cap : Nat)
    (hnow : epochSecPivot <= nowSec) (hpos : 0 < deltaSec) (hcap : deltaSec <= cap) :
    resolveTriScaleResetSec (1000 * (nowSec + deltaSec)) nowSec cap = deltaSec := by
  unfold resolveTriScaleResetSec epochMsPivot epochSecPivot at *
  have hms : decide (1000000000000 <= 1000 * (nowSec + deltaSec)) = true := by
    rw [decide_eq_true_eq]
    omega
  have hgt : decide (1000 * (nowSec + deltaSec) <= 1000 * nowSec) = false := by
    rw [decide_eq_false_iff_not]
    omega
  have hdiv : (1000 * (nowSec + deltaSec) - 1000 * nowSec + 999) / 1000 = deltaSec := by
    omega
  simp [hms, hgt, hdiv, Nat.min_eq_left hcap]

theorem tri_scale_reset_bounded_all_scales (raw nowSec cap : Nat) :
    resolveTriScaleResetSec raw nowSec cap <= cap := by
  unfold resolveTriScaleResetSec
  split
  · split <;> omega
  · split
    · split <;> omega
    · omega

theorem openrouter_fee_absorbed_rpd_decoupled_from_free_flag
    (creditsMicro : Nat) (isFreeFlag : Bool) :
    (creditsMicro < 9000000 → openRouterFreeRpd creditsMicro isFreeFlag = 50) ∧
    (9000000 <= creditsMicro → openRouterFreeRpd creditsMicro isFreeFlag = 1000) := by
  unfold openRouterFreeRpd
  constructor
  · intro hlt
    have hf : decide (9000000 <= creditsMicro) = false := by
      rw [decide_eq_false_iff_not]
      omega
    simp [hf]
  · intro hge
    have ht : decide (9000000 <= creditsMicro) = true := decide_eq_true hge
    simp [ht]

theorem openrouter_ephemeral_expires_at_halves_key_writes (jobs : Nat) :
    2 * keyMgmtWrites true jobs = keyMgmtWrites false jobs ∧
    5 * keyMgmtWrites true 8000 <= 4 * 10000 ∧
    10000 < keyMgmtWrites false 8000 := by
  simp [keyMgmtWrites]

theorem groq_cached_tokens_exempt_and_bounded (prompt cached completion : Nat) :
    groqBillableTokens prompt cached completion <= prompt + completion ∧
    (prompt <= cached → groqBillableTokens prompt cached completion = completion) := by
  unfold groqBillableTokens
  omega

theorem groq_qwen38_four_axis_lock80_prevents_legacy_18k_429
    (rpmUsed rpdUsed tpmUsed tpdUsed prompt cached completion : Nat)
    (hadm : admitGroqQwen38Lock80 rpmUsed rpdUsed tpmUsed tpdUsed prompt cached completion = true) :
    rpmUsed + 1 <= 30 ∧
    rpdUsed + 1 <= 800 ∧
    tpmUsed + groqBillableTokens prompt cached completion <= 6400 ∧
    tpmUsed + groqBillableTokens prompt cached completion < 8000 ∧
    tpdUsed + groqBillableTokens prompt cached completion <= 160000 ∧
    (7500 + 1000 <= 18000 ∧ 8000 < 7500 + 1000) := by
  unfold admitGroqQwen38Lock80 at hadm
  simp [Bool.and_eq_true, decide_eq_true_eq] at hadm
  omega

theorem groq_go_duration_ms_monotone_homomorphism
    (h1 h2 m1 m2 s1 s2 ms1 ms2 : Nat) :
    groqGoDurationMs (h1 + h2) (m1 + m2) (s1 + s2) (ms1 + ms2) =
      groqGoDurationMs h1 m1 s1 ms1 + groqGoDurationMs h2 m2 s2 ms2 := by
  unfold groqGoDurationMs
  omega

theorem beta_quarantine_vetoes_failed_provider (failures : Nat)
    (hf : 4 <= failures) :
    betaPosteriorAdmissible 0 failures = false := by
  unfold betaPosteriorAdmissible
  rw [decide_eq_false_iff_not]
  omega

theorem sse_midstream_429_blocks_clean_completion
    (httpStatus sseErrCode : Nat) (finishErr : Bool)
    (herr : sseErrCode = 429 ∨ finishErr = true) :
    isCleanInferenceSuccess httpStatus sseErrCode finishErr = false := by
  unfold isCleanInferenceSuccess
  rcases herr with h429 | hfin
  · subst h429
    simp
  · subst hfin
    simp

#print axioms DriftWatch.HazardWhittleDialect.tri_scale_expired_epoch_ms_zero_vs_legacy_bug
#print axioms DriftWatch.HazardWhittleDialect.tri_scale_future_epoch_ms_exact_ceil
#print axioms DriftWatch.HazardWhittleDialect.tri_scale_reset_bounded_all_scales
#print axioms DriftWatch.HazardWhittleDialect.openrouter_fee_absorbed_rpd_decoupled_from_free_flag
#print axioms DriftWatch.HazardWhittleDialect.openrouter_ephemeral_expires_at_halves_key_writes
#print axioms DriftWatch.HazardWhittleDialect.groq_cached_tokens_exempt_and_bounded
#print axioms DriftWatch.HazardWhittleDialect.groq_qwen38_four_axis_lock80_prevents_legacy_18k_429
#print axioms DriftWatch.HazardWhittleDialect.groq_go_duration_ms_monotone_homomorphism
#print axioms DriftWatch.HazardWhittleDialect.beta_quarantine_vetoes_failed_provider
#print axioms DriftWatch.HazardWhittleDialect.sse_midstream_429_blocks_clean_completion

end DriftWatch.HazardWhittleDialect
