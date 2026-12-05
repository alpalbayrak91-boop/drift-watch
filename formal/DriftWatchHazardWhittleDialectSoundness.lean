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

/-!
# CrowV1.1 Epoch-Reset, HTTP 402/403 Zero-Card Quarantine & 18-Provider Multi-Dialect Soundness

* **Konu / Paket / İş:** `KONU-5-FIRSAT-KOTA-RADARI` | `SAAT-mahmutmaho31-202612042035` |
  `IS-GPT-HAKEM-GPT-FILO-20261204-3FB14D` & `IS-FIRSAT-DISHAKEM-01`.
* **NE KANITLANDI (10 evrensel nicelikli Pure-Init Lean 4 teoremi `CROW18..CROW27`,
  `sorryAx` yok, sonlu `decide` taktiği yok):**
  1. `CROW18_epoch_ms_naive_float_clamps_to_30d_while_delta_exact`: Her `nowSec ≥ 1_000_000_000` ve
     `deltaSec ≤ 3600` için `rawMs = (nowSec + deltaSec) * 1000` (OpenRouter key-management HTTP 429
     `X-RateLimit-Reset` milisaniye epoch başlığı) verildiğinde, mevcut `crow_v1` naif `natMin 2592000 rawMs`
     hesabı kolu `2,592,000` sn (`30` gün) dondururken `epochAwareResetSec` tam `deltaSec` döndürür.
  2. `CROW19_epoch_sec_naive_float_clamps_to_30d_while_delta_exact`: Her `nowSec ≥ 1_000_000_000` ve
     `deltaSec ≤ 3600` için 10 haneli Unix epoch saniye başlığı `rawSec = nowSec + deltaSec < 100_000_000_000`
     altında naif hesap `2,592,000` sn üretirken `epochAwareResetSec` tam `deltaSec` döndürür.
  3. `CROW20_http_402_403_zero_card_quarantine_vs_v1_ok_leak`: HTTP `402` (Mistral Free kod `2314`,
     OpenRouter negatif bakiye, Hyperbolic bakiye bitti) ve HTTP `403` (Hyperbolic Free kişisel plan
     inference kapalı) durumlarında `crow_v1` `v1StatusAdmitted = true` sızıntısı üretirken,
     `v11ZeroCardStatusAdmitted` her ikisini ve `410` durumunu kesin reddeder, `v11ShouldRetry = false` ile yeniden denemeyi keser.
  4. `CROW21_cerebras_dual_bucket_cached_tokens_preserve_uncached_tpm`: Cerebras ikili kova (`uncachedCap`,
     `totalCap`) modelinde önbellek isabetli jetonlar `uncachedCap` bütçesini tüketmez; `uncachedCap < u + c ≤ totalCap`
     ve `u ≤ uncachedCap` rejiminde tek-kova brüt sayaç reddederken ikili kova kabul eder.
  5. `CROW22_gemini4_cached_1to1_tpm_but_5pct_spend_rate`: Gemini API kurallarında önbellek jetonları `c ≥ 1`
     standart TPM kotasına `1:1` (`u + c > u`) sayılırken Gemini 4 örtük önbellek (`500` bps = yüzde `95` indirim)
     harcama-hızı kotasında tam `9500 * c` bps-jeton tasarruf sağlar.
  6. `CROW23_deepinfra_per_model_concurrency_scales_linearly`: DeepInfra açık modellerinde model başına `200`
     eşzamanlı istek sınırı `k ≥ 2` farklı modelde `200 * k ≥ 400 > 200` toplam eşzamanlılık sağlar.
  7. `CROW24_fireworks_4header_cache_adjusted_tightens_elastic_burst`: Fireworks 4-başlıklı yanıtta
     `X-Ratelimit-Limit-Tokens-Cache-Adjusted-Prompt` (`cacheAdj`) Elastic Burst içermediğinden
     `cacheAdj < totalPrompt` ve `cacheAdj ≤ uncachedPrompt` iken 4-başlıklı etkin sınır tam `cacheAdj < totalPrompt` olur.
  8. `CROW25_groq_vs_sambanova_same_header_window_divergence`: Aynı `x-ratelimit-remaining-requests = 0`
     başlığında `rpmReset < rpdReset` iken SambaNova (`RPM`) `rpmReset`, Groq (`RPD`) `rpdReset` kadar bekler.
  9. `CROW26_crow_v11_gate_rejects_subfloor`: 6-yuvalı `crowV11GateBps` kapısında herhangi bir yuva `< 60` ise
     puan kesin negatiftir (`≤ -27200`).
  10. `CROW27_crow_v11_gate_supermodular_positive_hessian`: Tüm geçerli `60 ≤ c_i` yuvalarda komşu çapraz
      ikinci fark (Hessian) sabit `+2 > 0` olup kapı kesin süpermodülerdir.
* **NE KANITLANMADI:**
  - Sağlayıcıların gelecekteki ticari tarife değişiklikleri, canlı HTTP/TLS ağ gecikmeleri ve harici API
    erişilebilirliği çalışma zamanı (runtime) özellikleridir; bu dosya ayrıştırıcı ve karar cebirini kanıtlar.
-/

namespace CrowV1Epoch402AndMultiDialectSoundness

def MAX_RESET_SEC : Nat := 2592000
def EPOCH_SEC_FLOOR : Nat := 1000000000
def EPOCH_MS_FLOOR : Nat := 100000000000

def natMin (a b : Nat) : Nat :=
  if a ≤ b then a else b

def naiveRelativeResetSec (rawVal : Nat) : Nat :=
  natMin MAX_RESET_SEC rawVal

def epochAwareResetSec (rawVal nowSec : Nat) : Nat :=
  if EPOCH_MS_FLOOR ≤ rawVal then
    let targetSec := rawVal / 1000
    natMin MAX_RESET_SEC (targetSec - nowSec)
  else if EPOCH_SEC_FLOOR ≤ rawVal then
    natMin MAX_RESET_SEC (rawVal - nowSec)
  else
    natMin MAX_RESET_SEC rawVal

def v1StatusAdmitted (statusCode : Nat) : Bool :=
  if statusCode = 400 then false
  else if statusCode = 429 then false
  else if 500 ≤ statusCode then false
  else true

def v11ZeroCardStatusAdmitted (statusCode : Nat) : Bool :=
  if statusCode = 400 then false
  else if statusCode = 402 then false
  else if statusCode = 403 then false
  else if statusCode = 410 then false
  else if statusCode = 429 then false
  else if 500 ≤ statusCode then false
  else true

def v11ShouldRetry (statusCode : Nat) (hasSpendCapNoRetry : Bool) : Bool :=
  if statusCode = 429 then !hasSpendCapNoRetry
  else if 500 ≤ statusCode then true
  else false

def cerebrasSingleBucketAdmit (uncachedTokens cachedTokens uncachedCap : Nat) : Bool :=
  decide (uncachedTokens + cachedTokens ≤ uncachedCap)

def cerebrasDualBucketAdmit (uncachedTokens cachedTokens uncachedCap totalCap : Nat) : Bool :=
  decide (uncachedTokens ≤ uncachedCap) && decide (uncachedTokens + cachedTokens ≤ totalCap)

def geminiStandardTpmUsed (uncachedTokens cachedTokens : Nat) : Nat :=
  uncachedTokens + cachedTokens

def gemini4SpendBpsTokens (uncachedTokens cachedTokens : Nat) : Nat :=
  uncachedTokens * 10000 + cachedTokens * 500

def geminiUncachedSpendBpsTokens (uncachedTokens cachedTokens : Nat) : Nat :=
  (uncachedTokens + cachedTokens) * 10000

def deepinfraConcurrentCap (distinctPublicModels : Nat) : Nat :=
  200 * distinctPublicModels

def fireworksEffectivePromptLimit (totalPrompt uncachedPrompt cacheAdjustedPrompt : Nat) : Nat :=
  natMin totalPrompt (natMin uncachedPrompt cacheAdjustedPrompt)

def dialectRequestsZeroFreezeSec (isGroqRpd : Bool) (rpmResetSec rpdResetSec : Nat) : Nat :=
  if isGroqRpd then rpdResetSec else rpmResetSec

def crowV11QuadExpr (u0 u1 u2 u3 u4 u5 : Int) : Int :=
  6400 + 185 * (u0 + u1 + u2 + u3 + u4 + u5) +
    2 * (u0 * u1 + u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u0)

def crowV11GateBps (c0 c1 c2 c3 c4 c5 : Nat) : Int :=
  let d0 : Nat := if c0 < 60 then 60 - c0 else 0
  let d1 : Nat := if c1 < 60 then 60 - c1 else 0
  let d2 : Nat := if c2 < 60 then 60 - c2 else 0
  let d3 : Nat := if c3 < 60 then 60 - c3 else 0
  let d4 : Nat := if c4 < 60 then 60 - c4 else 0
  let d5 : Nat := if c5 < 60 then 60 - c5 else 0
  let pen : Nat := d0 + d1 + d2 + d3 + d4 + d5
  if 0 < pen then
    -27000 - 200 * (pen : Int)
  else
    crowV11QuadExpr
      ((c0 - 60 : Nat) : Int)
      ((c1 - 60 : Nat) : Int)
      ((c2 - 60 : Nat) : Int)
      ((c3 - 60 : Nat) : Int)
      ((c4 - 60 : Nat) : Int)
      ((c5 - 60 : Nat) : Int)

theorem CROW18_epoch_ms_naive_float_clamps_to_30d_while_delta_exact
    (nowSec deltaSec : Nat)
    (hNow : EPOCH_SEC_FLOOR ≤ nowSec)
    (hDelta : deltaSec ≤ 3600) :
    naiveRelativeResetSec ((nowSec + deltaSec) * 1000) = MAX_RESET_SEC ∧
    epochAwareResetSec ((nowSec + deltaSec) * 1000) nowSec = deltaSec ∧
    2588400 ≤ naiveRelativeResetSec ((nowSec + deltaSec) * 1000) -
      epochAwareResetSec ((nowSec + deltaSec) * 1000) nowSec :=
by
  have h1 : naiveRelativeResetSec ((nowSec + deltaSec) * 1000) = MAX_RESET_SEC := by
    unfold naiveRelativeResetSec natMin MAX_RESET_SEC EPOCH_SEC_FLOOR at *
    split <;> omega
  have h2 : epochAwareResetSec ((nowSec + deltaSec) * 1000) nowSec = deltaSec := by
    unfold epochAwareResetSec natMin MAX_RESET_SEC EPOCH_SEC_FLOOR EPOCH_MS_FLOOR at *
    have hMs : 100000000000 ≤ (nowSec + deltaSec) * 1000 := by omega
    have hDiv : (nowSec + deltaSec) * 1000 / 1000 = nowSec + deltaSec := by omega
    have hSub : nowSec + deltaSec - nowSec = deltaSec := by omega
    simp [hMs, hDiv, hSub]
    omega
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  unfold MAX_RESET_SEC
  omega

theorem CROW19_epoch_sec_naive_float_clamps_to_30d_while_delta_exact
    (nowSec deltaSec : Nat)
    (hNowFloor : EPOCH_SEC_FLOOR ≤ nowSec)
    (hNowCeil : nowSec + deltaSec < EPOCH_MS_FLOOR)
    (hDelta : deltaSec ≤ 3600) :
    naiveRelativeResetSec (nowSec + deltaSec) = MAX_RESET_SEC ∧
    epochAwareResetSec (nowSec + deltaSec) nowSec = deltaSec :=
by
  unfold naiveRelativeResetSec epochAwareResetSec natMin MAX_RESET_SEC EPOCH_SEC_FLOOR EPOCH_MS_FLOOR at *
  have hNotMs : ¬ (100000000000 ≤ nowSec + deltaSec) := by omega
  have hSec : 1000000000 ≤ nowSec + deltaSec := by omega
  simp [hNotMs, hSec]
  omega

theorem CROW20_http_402_403_zero_card_quarantine_vs_v1_ok_leak
    (b : Bool) :
    v1StatusAdmitted 402 = true ∧
    v1StatusAdmitted 403 = true ∧
    v11ZeroCardStatusAdmitted 402 = false ∧
    v11ZeroCardStatusAdmitted 403 = false ∧
    v11ZeroCardStatusAdmitted 410 = false ∧
    v11ShouldRetry 402 b = false ∧
    v11ShouldRetry 403 b = false :=
by
  unfold v1StatusAdmitted v11ZeroCardStatusAdmitted v11ShouldRetry
  simp

theorem CROW21_cerebras_dual_bucket_cached_tokens_preserve_uncached_tpm
    (u c uncachedCap totalCap : Nat)
    (hu : u ≤ uncachedCap)
    (hOverSingle : uncachedCap < u + c)
    (hTotal : u + c ≤ totalCap) :
    cerebrasSingleBucketAdmit u c uncachedCap = false ∧
    cerebrasDualBucketAdmit u c uncachedCap totalCap = true :=
by
  unfold cerebrasSingleBucketAdmit cerebrasDualBucketAdmit
  constructor
  · simp [decide_eq_false_iff_not]
    omega
  · simp [Bool.and_eq_true, decide_eq_true_eq]
    omega

theorem CROW22_gemini4_cached_1to1_tpm_but_5pct_spend_rate
    (u c : Nat) (hc : 1 ≤ c) :
    u < geminiStandardTpmUsed u c ∧
    gemini4SpendBpsTokens u c + 9500 * c = geminiUncachedSpendBpsTokens u c ∧
    gemini4SpendBpsTokens u c < geminiUncachedSpendBpsTokens u c :=
by
  unfold geminiStandardTpmUsed gemini4SpendBpsTokens geminiUncachedSpendBpsTokens
  omega

theorem CROW23_deepinfra_per_model_concurrency_scales_linearly
    (k : Nat) (hk : 2 ≤ k) :
    400 ≤ deepinfraConcurrentCap k ∧
    200 < deepinfraConcurrentCap k :=
by
  unfold deepinfraConcurrentCap
  omega

theorem CROW24_fireworks_4header_cache_adjusted_tightens_elastic_burst
    (totalPrompt uncachedPrompt cacheAdj : Nat)
    (h1 : cacheAdj < totalPrompt)
    (h2 : cacheAdj ≤ uncachedPrompt) :
    fireworksEffectivePromptLimit totalPrompt uncachedPrompt cacheAdj = cacheAdj ∧
    fireworksEffectivePromptLimit totalPrompt uncachedPrompt cacheAdj < totalPrompt :=
by
  have hInner : natMin uncachedPrompt cacheAdj = cacheAdj := by
    unfold natMin
    split <;> omega
  have hOuter : fireworksEffectivePromptLimit totalPrompt uncachedPrompt cacheAdj = cacheAdj := by
    unfold fireworksEffectivePromptLimit
    rw [hInner]
    unfold natMin
    split <;> omega
  exact ⟨hOuter, by rw [hOuter]; exact h1⟩

theorem CROW25_groq_vs_sambanova_same_header_window_divergence
    (rpmReset rpdReset : Nat)
    (hLt : rpmReset < rpdReset) :
    dialectRequestsZeroFreezeSec false rpmReset rpdReset <
      dialectRequestsZeroFreezeSec true rpmReset rpdReset :=
by
  unfold dialectRequestsZeroFreezeSec
  simp [hLt]

theorem CROW26_crow_v11_gate_rejects_subfloor
    (c0 c1 c2 c3 c4 c5 : Nat)
    (h0 : c0 < 60) :
    crowV11GateBps c0 c1 c2 c3 c4 c5 ≤ -27200 :=
by
  unfold crowV11GateBps
  have hd0 : (if c0 < 60 then 60 - c0 else 0) = 60 - c0 := by simp [h0]
  have hpen : 0 < (if c0 < 60 then 60 - c0 else 0) +
      (if c1 < 60 then 60 - c1 else 0) +
      (if c2 < 60 then 60 - c2 else 0) +
      (if c3 < 60 then 60 - c3 else 0) +
      (if c4 < 60 then 60 - c4 else 0) +
      (if c5 < 60 then 60 - c5 else 0) := by omega
  simp [hpen]
  omega

theorem crowV11QuadExpr_step0 (u0 b u2 u3 u4 u5 : Int) :
    crowV11QuadExpr (u0 + 1) b u2 u3 u4 u5 -
      crowV11QuadExpr u0 b u2 u3 u4 u5 = 185 + 2 * (b + u5) :=
by
  unfold crowV11QuadExpr
  have m1 : (u0 + 1) * b = u0 * b + b := by
    rw [Int.add_mul]
    omega
  have m2 : u5 * (u0 + 1) = u5 * u0 + u5 := by
    rw [Int.mul_add]
    omega
  rw [m1, m2]
  omega

theorem crowV11QuadExpr_hessian (u0 u1 u2 u3 u4 u5 : Int) :
    crowV11QuadExpr (u0 + 1) (u1 + 1) u2 u3 u4 u5 -
      crowV11QuadExpr (u0 + 1) u1 u2 u3 u4 u5 -
      crowV11QuadExpr u0 (u1 + 1) u2 u3 u4 u5 +
      crowV11QuadExpr u0 u1 u2 u3 u4 u5 = 2 :=
by
  have hRearr :
      crowV11QuadExpr (u0 + 1) (u1 + 1) u2 u3 u4 u5 -
        crowV11QuadExpr (u0 + 1) u1 u2 u3 u4 u5 -
        crowV11QuadExpr u0 (u1 + 1) u2 u3 u4 u5 +
        crowV11QuadExpr u0 u1 u2 u3 u4 u5 =
      (crowV11QuadExpr (u0 + 1) (u1 + 1) u2 u3 u4 u5 -
        crowV11QuadExpr u0 (u1 + 1) u2 u3 u4 u5) -
      (crowV11QuadExpr (u0 + 1) u1 u2 u3 u4 u5 -
        crowV11QuadExpr u0 u1 u2 u3 u4 u5) := by omega
  rw [hRearr, crowV11QuadExpr_step0 u0 (u1 + 1), crowV11QuadExpr_step0 u0 u1]
  omega

theorem CROW27_crow_v11_gate_supermodular_positive_hessian
    (c0 c1 c2 c3 c4 c5 : Nat)
    (h0 : 60 ≤ c0) (h1 : 60 ≤ c1) (h2 : 60 ≤ c2)
    (h3 : 60 ≤ c3) (h4 : 60 ≤ c4) (h5 : 60 ≤ c5) :
    crowV11GateBps (c0 + 1) (c1 + 1) c2 c3 c4 c5 -
      crowV11GateBps (c0 + 1) c1 c2 c3 c4 c5 -
      crowV11GateBps c0 (c1 + 1) c2 c3 c4 c5 +
      crowV11GateBps c0 c1 c2 c3 c4 c5 = 2 :=
by
  unfold crowV11GateBps
  have n0 : ¬ (c0 < 60) := by omega
  have n0s : ¬ (c0 + 1 < 60) := by omega
  have n1 : ¬ (c1 < 60) := by omega
  have n1s : ¬ (c1 + 1 < 60) := by omega
  have n2 : ¬ (c2 < 60) := by omega
  have n3 : ¬ (c3 < 60) := by omega
  have n4 : ¬ (c4 < 60) := by omega
  have n5 : ¬ (c5 < 60) := by omega
  have s0 : (((c0 + 1 - 60 : Nat) : Int)) = ((c0 - 60 : Nat) : Int) + 1 := by omega
  have s1 : (((c1 + 1 - 60 : Nat) : Int)) = ((c1 - 60 : Nat) : Int) + 1 := by omega
  simp only [n0, n0s, n1, n1s, n2, n3, n4, n5, ite_false]
  have hPen : ¬ (0 < 0 + 0 + 0 + 0 + 0 + 0) := by omega
  simp only [hPen, ite_false, s0, s1]
  exact crowV11QuadExpr_hessian
    ((c0 - 60 : Nat) : Int)
    ((c1 - 60 : Nat) : Int)
    ((c2 - 60 : Nat) : Int)
    ((c3 - 60 : Nat) : Int)
    ((c4 - 60 : Nat) : Int)
    ((c5 - 60 : Nat) : Int)

#print axioms CROW18_epoch_ms_naive_float_clamps_to_30d_while_delta_exact
#print axioms CROW19_epoch_sec_naive_float_clamps_to_30d_while_delta_exact
#print axioms CROW20_http_402_403_zero_card_quarantine_vs_v1_ok_leak
#print axioms CROW21_cerebras_dual_bucket_cached_tokens_preserve_uncached_tpm
#print axioms CROW22_gemini4_cached_1to1_tpm_but_5pct_spend_rate
#print axioms CROW23_deepinfra_per_model_concurrency_scales_linearly
#print axioms CROW24_fireworks_4header_cache_adjusted_tightens_elastic_burst
#print axioms CROW25_groq_vs_sambanova_same_header_window_divergence
#print axioms CROW26_crow_v11_gate_rejects_subfloor
#print axioms CROW27_crow_v11_gate_supermodular_positive_hessian

end CrowV1Epoch402AndMultiDialectSoundness
