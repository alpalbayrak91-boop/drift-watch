-- SPDX-FileCopyrightText: 2026 Alp Albayrak
-- SPDX-License-Identifier: MIT
/-
  DriftWatchDashscopeMistralVllmSfaSoundness.lean
  Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477

  SCOPE & HONESTY DECLARATION:
  - What this file proves (Pure-Init Lean 4.36.0, `--trust=0 -DwarningAsError=true`):
    16 universal discrete soundness theorems (`dmv01`..`dmv16`) over `Nat`, `Int`, and `Bool`
    for `src/drift_watch/dashscope_mistral_vllm_sfa_guard.py`:
      * `dmv01`..`dmv04`: Alibaba DashScope async video task header isolation & upfront billing
        preflight (`BerriAI/litellm#56426`, 2026-12-05), proving `X-DashScope-Async: enable`
        is sent exclusively on `POST` task creation, stripped on `GET` status polling and
        content lookup (preventing paid sunk-cost `AccessDenied` blackouts), fail-closed
        pre-create blocking of `duration = -1` / `reference_video`, and tier rate monotonicity.
      * `dmv05`..`dmv07`: Mistral AI 2026-12-01 policy cutover & Vibe CLI pass-through `metadata`
        sanitizer (`BerriAI/litellm#56342` & PR `#56348` guardrail-strip gap), proving free-plan
        API rejection at `epoch >= 1796083200`, `9 * baseCostMicro` allowance savings when
        enum-verified Vibe `metadata` survives pre-call guardrails, and untrusted metadata stripping.
      * `dmv08`..`dmv09`: `hosted_vllm` SSE final usage-chunk native `metrics` preservation and
        cache-replay / non-final chunk stripping (`BerriAI/litellm#56372`, 2026-12-05).
      * `dmv10`..`dmv13`: Empirical-Bayes Beta-Binomial 429 spillover hysteresis breaker (`1500`..
        `3000` bps deadband, `minObs = 10`, verified on live 2026-12-05 PG17 `groq` `qwen/qwen3.8-27b`
        `34` ok / `15` fail vs `openai/gpt-oss-120b` `59` ok / `0` fail) and strict OpenRouter
        silent model-substitution pin enforcement.
      * `dmv14`..`dmv16`: 5-slot pure-AST supermodular gate bounds `[0, 10000]`, exact `10000 <->
        all 5 true`, `-35000` fail-closed type penalty, and `1000` bps supermodular synergy.
  - What this file does NOT prove:
    Live HTTP transport, TLS socket state, IEEE-754 floating-point parsing of vLLM latency
    timings, or external provider SLA uptime.
  - Tactic & hygiene audit:
    Zero sorryAx, zero boolean-reflection tactic or term, zero ASCII-36 characters.
-/

set_option autoImplicit false

namespace DriftWatchDashscopeMistralVllmSfaSoundness

/-- DashScope preflight & header policy (`BerriAI/litellm#56426`).
    Returns `(admitted, sendAsyncHeader, billedMicroUsd)`. -/
def dashscopeAsyncGuardPure
    (isCreatePost isSmartNegOne hasRefVideo tierSupported envHadAsync : Bool)
    (durSec tierRateMicro : Nat) : Bool × Bool × Nat :=
  if isCreatePost then
    if isSmartNegOne || hasRefVideo || (!tierSupported) || durSec = 0 then
      (false, false, 0)
    else
      (true, true, durSec * tierRateMicro)
  else
    let _ := envHadAsync
    (true, false, 0)

/-- DMV01: Valid `POST` video-synthesis creation (`durSec > 0`, `tierRateMicro > 0`,
    no smart `-1` duration, no `reference_video`, supported tier) admits the call,
    attaches `X-DashScope-Async: enable`, and records positive upfront spend. -/
theorem dmv01_dashscope_create_requires_async_and_positive_duration
    (envHadAsync : Bool)
    (durSec tierRateMicro : Nat)
    (hDur : durSec > 0)
    (hRate : tierRateMicro > 0) :
    (dashscopeAsyncGuardPure true false false true envHadAsync durSec tierRateMicro).1 = true ∧
    (dashscopeAsyncGuardPure true false false true envHadAsync durSec tierRateMicro).2.1 = true ∧
    (dashscopeAsyncGuardPure true false false true envHadAsync durSec tierRateMicro).2.2 = durSec * tierRateMicro ∧
    durSec * tierRateMicro > 0 := by
  unfold dashscopeAsyncGuardPure
  have hDurNe : durSec ≠ 0 := by omega
  simp [hDurNe]
  exact Nat.mul_pos hDur hRate

/-- DMV02: Smart duration (`-1`), `reference_video`, unsupported tier, or zero duration
    fails closed (`admitted = false`, `billedMicroUsd = 0`) before paid task creation. -/
theorem dmv02_dashscope_smart_duration_or_ref_video_blocked_pre_create
    (isSmart hasRef tierSup envHadAsync : Bool)
    (durSec tierRateMicro : Nat)
    (hInvalid : isSmart = true ∨ hasRef = true ∨ tierSup = false ∨ durSec = 0) :
    dashscopeAsyncGuardPure true isSmart hasRef tierSup envHadAsync durSec tierRateMicro =
      (false, false, 0) := by
  unfold dashscopeAsyncGuardPure
  rcases hInvalid with rfl | rfl | rfl | rfl <;> simp

/-- DMV03: Every non-create `GET` status poll or content lookup (`isCreatePost = false`)
    strips `X-DashScope-Async` (`sendAsyncHeader = false`) even when `validate_environment`
    injected `envHadAsync = true` (`BerriAI/litellm#56426`). -/
theorem dmv03_dashscope_poll_and_content_strip_async_header
    (isSmart hasRef tierSup envHadAsync : Bool)
    (durSec tierRateMicro : Nat) :
    (dashscopeAsyncGuardPure false isSmart hasRef tierSup envHadAsync durSec tierRateMicro).1 = true ∧
    (dashscopeAsyncGuardPure false isSmart hasRef tierSup envHadAsync durSec tierRateMicro).2.1 = false ∧
    (dashscopeAsyncGuardPure false isSmart hasRef tierSup envHadAsync durSec tierRateMicro).2.2 = 0 := by
  unfold dashscopeAsyncGuardPure
  simp

/-- DMV04: Tier-monotone per-second billing (`rate480 <= rate720 <= rate1080`) preserves
    non-decreasing total task spend for any duration `durSec`. -/
theorem dmv04_dashscope_tier_billing_monotone
    (durSec rate480 rate720 rate1080 : Nat)
    (h1 : rate480 ≤ rate720)
    (h2 : rate720 ≤ rate1080) :
    durSec * rate480 ≤ durSec * rate720 ∧ durSec * rate720 ≤ durSec * rate1080 := by
  exact ⟨Nat.mul_le_mul_left durSec h1, Nat.mul_le_mul_left durSec h2⟩

/-- Mistral 2026-12-01 (`epoch >= 1796083200`) Vibe vs API 10x policy (`BerriAI/litellm#56342`).
    Returns `(admitted, forwardSanitizedVibeMeta, effectiveAllowanceUnits)`. -/
def mistralVibePassthroughPure
    (epochUtc : Nat)
    (isFreePlan validVibeEnum guardrailActive : Bool)
    (baseUnits : Nat) : Bool × Bool × Nat :=
  if epochUtc ≥ 1796083200 && isFreePlan then
    (false, false, 0)
  else if validVibeEnum then
    let _ := guardrailActive
    (true, true, baseUnits)
  else if guardrailActive then
    (true, false, 10 * baseUnits)
  else
    (true, false, 10 * baseUnits)

/-- DMV05: On or after `2026-12-01T00:00:00Z` (`1796083200`), Mistral free-plan API traffic
    is rejected upfront (`admitted = false`). -/
theorem dmv05_mistral_dec2026_free_plan_blocked
    (epochUtc : Nat)
    (validVibe guardrailActive : Bool)
    (baseUnits : Nat)
    (hCut : epochUtc ≥ 1796083200) :
    mistralVibePassthroughPure epochUtc true validVibe guardrailActive baseUnits =
      (false, false, 0) := by
  unfold mistralVibePassthroughPure
  simp [hCut]

/-- DMV06: On paid Mistral plans, strict enum-validated Vibe metadata (`validVibeEnum = true`)
    is preserved even when `guardrailActive = true`, saving `9 * baseUnits` vs `10x` API billing. -/
theorem dmv06_mistral_vibe_enum_preserved_under_guardrail_saves_9x
    (epochUtc baseUnits : Nat)
    (guardrailActive : Bool)
    (hBase : baseUnits ≥ 1) :
    (mistralVibePassthroughPure epochUtc false true guardrailActive baseUnits).1 = true ∧
    (mistralVibePassthroughPure epochUtc false true guardrailActive baseUnits).2.1 = true ∧
    10 * baseUnits - (mistralVibePassthroughPure epochUtc false true guardrailActive baseUnits).2.2 =
      9 * baseUnits ∧
    9 * baseUnits ≥ 9 := by
  unfold mistralVibePassthroughPure
  simp
  omega

/-- DMV07: Untrusted / non-enum metadata (`validVibeEnum = false`) is never forwarded
    under active pre-call guardrails (`forwardSanitizedVibeMeta = false`). -/
theorem dmv07_mistral_untrusted_metadata_stripped_under_guardrail
    (epochUtc baseUnits : Nat)
    (isFreePlan : Bool) :
    (mistralVibePassthroughPure epochUtc isFreePlan false true baseUnits).2.1 = false := by
  unfold mistralVibePassthroughPure
  by_cases hCut : epochUtc ≥ 1796083200 <;> cases isFreePlan <;> simp [hCut]

/-- `hosted_vllm` SSE final-chunk native `metrics` preservation (`BerriAI/litellm#56372`). -/
def preserveVllmSseMetricsPure
    (choicesEmpty hasUsage includeUsage isCacheReplay metricsFiniteNonneg : Bool) : Bool :=
  choicesEmpty && hasUsage && includeUsage && (!isCacheReplay) && metricsFiniteNonneg

/-- DMV08: Final usage-only SSE chunk (`choicesEmpty = true`, `hasUsage = true`,
    `includeUsage = true`, live non-cached stream, valid non-negative metrics) preserves `metrics`. -/
theorem dmv08_vllm_final_usage_chunk_preserves_live_metrics :
    preserveVllmSseMetricsPure true true true false true = true := by
  rfl

/-- DMV09: Cache-hit replays (`isCacheReplay = true`), non-empty delta chunks (`choicesEmpty = false`),
    or streams without `include_usage` (`includeUsage = false`) strip stale/unrequested `metrics`. -/
theorem dmv09_vllm_cache_replay_or_nonfinal_strips_metrics
    (choicesEmpty hasUsage includeUsage isCacheReplay metricsOk : Bool)
    (hStrip : isCacheReplay = true ∨ choicesEmpty = false ∨ includeUsage = false) :
    preserveVllmSseMetricsPure choicesEmpty hasUsage includeUsage isCacheReplay metricsOk = false := by
  unfold preserveVllmSseMetricsPure
  rcases hStrip with rfl | rfl | rfl <;> simp

/-- Empirical-Bayes Beta(1, 2) posterior 429 rate in integer basis points `[0, 10000]`. -/
def ebPosterior429Bps (okCount fail429Count : Nat) : Nat :=
  ((fail429Count + 1) * 10000) / (okCount + fail429Count + 3)

/-- Dual-threshold hysteresis transition (`recoverBps = 1500`, `tripBps = 3000`, `minObs = 10`). -/
def nextDemotionHysteresis
    (prevDemoted : Bool)
    (obsCount postBps minObs recoverBps tripBps : Nat) : Bool :=
  if obsCount < minObs then
    prevDemoted
  else if prevDemoted then
    !Nat.ble postBps recoverBps
  else
    Nat.ble tripBps postBps

theorem bleFalseOfGt {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hble : Nat.ble a b
  · rfl
  · have hle : a ≤ b := Nat.ble_eq.mp hble
    omega

/-- DMV10: Inside the strict hysteresis deadband `(recoverBps, tripBps)`, the demotion state
    is invariant (`nextDemotionHysteresis = prevDemoted`), preventing route-flapping chatter. -/
theorem dmv10_hysteresis_deadband_no_chatter
    (prevDemoted : Bool)
    (obsCount postBps minObs recoverBps tripBps : Nat)
    (hObs : minObs ≤ obsCount)
    (hLo : recoverBps < postBps)
    (hHi : postBps < tripBps) :
    nextDemotionHysteresis prevDemoted obsCount postBps minObs recoverBps tripBps = prevDemoted := by
  unfold nextDemotionHysteresis
  have hNotLt : ¬ (obsCount < minObs) := by omega
  have hRecFalse : Nat.ble postBps recoverBps = false := bleFalseOfGt hLo
  have hTripFalse : Nat.ble tripBps postBps = false := bleFalseOfGt hHi
  cases prevDemoted <;> simp [hNotLt, hRecFalse, hTripFalse]

/-- DMV11: Live 2026-12-05 AlpLab PG17 `quota_ledger` verification:
    `groq` `qwen/qwen3.8-27b` (`ok = 34`, `fail429 = 15`, `obs = 49`) yields `3076 bps >= 3000`
    and trips demotion (`true`), whereas `groq` `openai/gpt-oss-120b` (`ok = 59`, `fail429 = 0`,
    `obs = 59`) yields `161 bps <= 1500` and stays healthy / recovers (`false`). -/
theorem dmv11_live_groq_qwen38_trips_and_gpt_oss_120b_recovers :
    ebPosterior429Bps 34 15 = 3076 ∧
    nextDemotionHysteresis false 49 (ebPosterior429Bps 34 15) 10 1500 3000 = true ∧
    ebPosterior429Bps 59 0 = 161 ∧
    nextDemotionHysteresis true 59 (ebPosterior429Bps 59 0) 10 1500 3000 = false := by
  unfold ebPosterior429Bps nextDemotionHysteresis
  have h1 : (15 + 1) * 10000 / (34 + 15 + 3) = 3076 := by omega
  have h2 : (0 + 1) * 10000 / (59 + 0 + 3) = 161 := by omega
  have hBle1 : Nat.ble 3000 3076 = true := Nat.ble_eq.mpr (by omega)
  have hBle2 : Nat.ble 161 1500 = true := Nat.ble_eq.mpr (by omega)
  simp [h1, h2, hBle1, hBle2]

/-- DMV12: Cold-start safety: below `minObs` observations, an undemoted route never trips
    on single-sample noise (`obsCount < minObs -> nextDemotionHysteresis false ... = false`). -/
theorem dmv12_cold_start_below_min_obs_never_trips
    (obsCount postBps minObs recoverBps tripBps : Nat)
    (hCold : obsCount < minObs) :
    nextDemotionHysteresis false obsCount postBps minObs recoverBps tripBps = false := by
  unfold nextDemotionHysteresis
  simp [hCold]

/-- Strict model-pin guard against silent runtime substitution (`requested != actual`). -/
def admitServedModelPin (strictPin sameModel inApprovedFallback : Bool) : Bool :=
  sameModel || (!strictPin) || inApprovedFallback

/-- DMV13: Under `strictPin = true`, any unapproved runtime model substitution (`sameModel = false`,
    `inApprovedFallback = false`, e.g. `gemma-4-31b-it:free -> nemotron-3.5-lightning:free`) fails closed. -/
theorem dmv13_strict_model_pin_blocks_unapproved_substitution :
    admitServedModelPin true false false = false ∧
    admitServedModelPin true true false = true ∧
    admitServedModelPin true false true = true := by
  unfold admitServedModelPin
  simp

def b2n (b : Bool) : Nat := if b then 1 else 0

theorem b2n_le_one (b : Bool) : b2n b ≤ 1 := by
  cases b <;> simp [b2n]

theorem b2n_eq_one_iff (b : Bool) : b2n b = 1 ↔ b = true := by
  cases b <;> simp [b2n]

def dmvGate5ValidBps (g1 g2 g3 g4 g5 : Bool) : Int :=
  let s : Nat := b2n g1 + b2n g2 + b2n g3 + b2n g4 + b2n g5
  if s = 5 then 10000 else Int.ofNat ((9000 * s) / 5)

def dmvGate5CheckedBps (validTypes g1 g2 g3 g4 g5 : Bool) : Int :=
  if validTypes then dmvGate5ValidBps g1 g2 g3 g4 g5 else -35000

/-- DMV14: On valid booleans, `dmvGate5CheckedBps true` lies in `[0, 10000]` and equals `10000`
    iff all 5 guards hold. -/
theorem dmv14_gate5_bounds_and_all_true_iff
    (g1 g2 g3 g4 g5 : Bool) :
    0 ≤ dmvGate5CheckedBps true g1 g2 g3 g4 g5 ∧
    dmvGate5CheckedBps true g1 g2 g3 g4 g5 ≤ 10000 ∧
    (dmvGate5CheckedBps true g1 g2 g3 g4 g5 = 10000 ↔
      (g1 = true ∧ g2 = true ∧ g3 = true ∧ g4 = true ∧ g5 = true)) := by
  have h1 : b2n g1 ≤ 1 := b2n_le_one g1
  have h2 : b2n g2 ≤ 1 := b2n_le_one g2
  have h3 : b2n g3 ≤ 1 := b2n_le_one g3
  have h4 : b2n g4 ≤ 1 := b2n_le_one g4
  have h5 : b2n g5 ≤ 1 := b2n_le_one g5
  refine ⟨?_, ?_, ?_⟩
  · unfold dmvGate5CheckedBps dmvGate5ValidBps
    by_cases hAll : b2n g1 + b2n g2 + b2n g3 + b2n g4 + b2n g5 = 5 <;> simp [hAll] <;> omega
  · unfold dmvGate5CheckedBps dmvGate5ValidBps
    by_cases hAll : b2n g1 + b2n g2 + b2n g3 + b2n g4 + b2n g5 = 5 <;> simp [hAll] <;> omega
  · unfold dmvGate5CheckedBps dmvGate5ValidBps
    simp only [← b2n_eq_one_iff]
    by_cases hAll : b2n g1 + b2n g2 + b2n g3 + b2n g4 + b2n g5 = 5 <;> simp [hAll] <;> omega

/-- DMV15: Non-boolean inputs (`validTypes = false`) trigger the `-35000` fail-closed penalty. -/
theorem dmv15_gate5_invalid_type_fail_closed
    (g1 g2 g3 g4 g5 : Bool) :
    dmvGate5CheckedBps false g1 g2 g3 g4 g5 = -35000 := by
  rfl

/-- DMV16: Strict supermodular synergy bonus (`1000` bps):
    `f(1,1,1,1,1) + f(1,1,1,0,0) - (f(1,1,1,1,0) + f(1,1,1,0,1)) = 1000`. -/
theorem dmv16_gate5_strict_supermodular_synergy :
    dmvGate5ValidBps true true true true true +
    dmvGate5ValidBps true true true false false -
    (dmvGate5ValidBps true true true true false +
     dmvGate5ValidBps true true true false true) = 1000 := by
  rfl

end DriftWatchDashscopeMistralVllmSfaSoundness
