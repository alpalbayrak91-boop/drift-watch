/- 
SPDX-FileCopyrightText: 2026 Alp Albayrak
SPDX-License-Identifier: MIT

DriftWatchScholarlyHubTariff304Soundness.lean

WHAT THIS FILE PROVES:
A. 16 Universal Symbolic Soundness Theorems (`t01..t16`, quantified with `∀` over `Nat`, `Bool`, `Option Nat`,
   and `List (Nat × Nat)`, proved symbolically via structural induction, case analysis, `simp`, and `omega`,
   with 0 `sorryAx` and 0 `native_decide`):
1. `retry_after_ignored_on_2xx_and_304` (`t01`): `Retry-After` is forced to `0` on all `2xx` and `304` statuses.
2. `retry_after_honored_on_429_503` (`t02`): `Retry-After` (`0 < ra <= cap`) is honored on `429` and `503`.
3. `reset_disambiguator_bounded_and_delta_exact` (`t03`): `resolveResetDeltaSec raw now cap <= cap`, and exact `raw`
   whenever `raw < 1_000_000_000` and `raw <= cap`.
4. `local_ttl_hit_preserves_lock80_all_providers` (`t04`): Local TTL cache hits burn `0` upstream units.
5. `hf_resolver_sixfold_lock80_expansion` (`t05`): Rewriting HF `api` (`500/5m`) to `resolvers` (`3000/5m`) scales Lock-80 by `6x`.
6. `openalex_singleton_always_preserves_dual_lock80` (`t06`): `k` zero-credit singletons preserve daily and 5m Lock-80.
7. `openalex_dual_lock80_strictly_prevents_429` (`t07`): Admitted calls stay `<= 8000 < 10000` (daily) and `<= 800 < 1000` (5m).
8. `crossref_polite_dominates_public_pool` (`t08`): Crossref `polite-single` (`3, 10`) strictly dominates `public-single` (`1, 5`).
9. `t09_zero_credit_singleton_admitted_even_when_exhausted`: Zero-credit singletons pass even when paid quota is exhausted.
10. `t10_keyless_vs_keyed_lock80_tenfold_and_429_safe`: Keyless Lock-80 (`800/1000`) scales `10x` under free API key (`8000/10000`).
11. `t11_zero_credit_200_never_false_backoffs_at_zero_remaining`: `200 OK` with `creditsUsed = 0` yields `0` wait even at `rem = 0`.
12. `t12_cache_control_ttl_bounded_and_non200_zero`: Legacy non-200 / `privOrNoStore` zero-TTL and `<= cap` bound.
13. `t13_multi_bucket_weakest_link_exhausted_blocks_and_bounds_wait`: For any RFC 8941 bucket list `bs : List (Nat × Nat)`,
    `multiBucketWaitSec bs cap <= cap`, and if `(0, t) ∈ bs`, then `hasExhaustedBucket bs = true` and
    `min t cap <= multiBucketWaitSec bs cap` (closing CE-1a/1b).
14. `t14_rfc9111_explicit_zero_or_must_revalidate_blocks_default_ttl`: With explicit `sMaxAge maxAge : Option Nat`,
    `mustReval : Bool`, and arbitrary `defTtl cap : Nat`, `sMaxAge = some 0`, `(sMaxAge = none ∧ maxAge = some 0)`, or
    `(sMaxAge = none ∧ maxAge = none ∧ mustReval = true)` forces `resolveCacheControlRfc9111 200 privOrNoStore sMaxAge maxAge mustReval defTtl cap = 0`
    regardless of `defTtl` (closing CE-2a..2e stale-cache poisoning).
15. `t15_reset_disambiguator_ms_epoch_bounded_and_exact`: Millisecond-epoch headers (`>= 1_000_000_000_000`) convert via
    ceiling seconds `((raw - 1000 * now + 999) / 1000)` bounded by `cap` (closing the 60x Lean-Python spec gap).
16. `t16_subresource_and_traversal_never_zero_credit_singleton`: Any OpenAlex route with path traversal (`hasTraversal = true`)
    or non-external sub-resource depth (`segCount != 2 ∧ isExternalUrlId = false`, e.g. `/works/W123/ngrams`) never receives
    `0`-credit `SINGLETON` classification (closing CE-3b/3c+).

B. 4 Concrete Inhabited & Contrastive Boundary Witness Checks (`w_ce1_multi_bucket` .. `w_t15_ms_epoch_10s`),
   explicitly marked as finite `decide` witnesses solely to certify non-vacuity and non-tautology (ZAEH W-HAB / W-NONTRIV).
   Finite `decide` checks are NOT claimed as universal proofs; universal guarantees come strictly from `t01..t16`.

WHAT THIS FILE DOES NOT PROVE:
- String/UTF-8 character-level regex parsing, TCP/TLS transport jitter, or upstream server clock drift.
- Empirical multi-provider traffic distributions are verified separately by the Python unittest and CRN-500 suites.
-/

namespace DriftWatch.ScholarlyHubTariff304

def lock80Allows (used limit : Nat) : Prop :=
  5 * used <= 4 * limit

def isRetryAfterStatus (status : Nat) : Bool :=
  status == 429 || status == 503 || (decide (300 <= status) && decide (status < 400) && status != 304)

def effectiveRetryAfterSec (status retryAfter cap : Nat) : Nat :=
  if isRetryAfterStatus status && decide (0 < retryAfter) then
    min retryAfter cap
  else
    0

def epochResetPivot : Nat := 1000000000
def epochResetMsPivot : Nat := 1000000000000

def resolveResetDeltaSec (rawReset nowEpoch cap : Nat) : Nat :=
  if decide (epochResetMsPivot <= rawReset) then
    if decide (rawReset <= 1000 * nowEpoch) then
      0
    else
      min ((rawReset - 1000 * nowEpoch + 999) / 1000) cap
  else if decide (epochResetPivot <= rawReset) then
    min (rawReset - nowEpoch) cap
  else
    min rawReset cap

def effectiveCallUnits (providerTag : Nat) (ttlHit : Bool) (httpStatus : Nat) : Nat :=
  if ttlHit then
    0
  else if providerTag == 0 && httpStatus == 304 then
    0
  else
    1

def openAlexOpCredits (opTag : Nat) : Nat :=
  match opTag with
  | 0 => 0
  | 1 => 1
  | 2 => 10
  | 3 => 20
  | _ => 100

def openAlexDailyCap (hasKey : Bool) : Nat :=
  if hasKey then 10000 else 1000

def admitOpenAlexDualLock80 (dailyUsed burst5mUsed opTag : Nat) : Bool :=
  let c := openAlexOpCredits opTag
  decide (5 * (dailyUsed + c) <= 4 * 10000) && decide (5 * (burst5mUsed + c) <= 4 * 1000)

def admitOpenAlexTieredLock80 (hasKey : Bool) (dailyUsed burst5mUsed opTag : Nat) : Bool :=
  let c := openAlexOpCredits opTag
  if c == 0 then
    true
  else
    decide (5 * (dailyUsed + c) <= 4 * openAlexDailyCap hasKey) && decide (5 * (burst5mUsed + c) <= 4 * 1000)

def scholarlyPostResponseWait (status creditsUsed remaining rawReset nowEpoch cap : Nat) : Nat :=
  let zeroCredit2xx := decide (200 <= status) && decide (status < 300) && (creditsUsed == 0)
  if status == 429 || status == 503 || ((remaining == 0) && !zeroCredit2xx) then
    if decide (0 < rawReset) then
      resolveResetDeltaSec rawReset nowEpoch cap
    else
      min 60 cap
  else
    0

def resolveCacheControlTtlSec (status : Nat) (privOrNoStore : Bool) (maxAge cap : Nat) : Nat :=
  if (status == 200) && !privOrNoStore then
    min maxAge cap
  else
    0

def resolveCacheControlRfc9111
    (status : Nat) (privOrNoStore : Bool)
    (sMaxAge maxAge : Option Nat) (mustReval : Bool)
    (defTtl cap : Nat) : Nat :=
  if (status != 200) || privOrNoStore || decide (cap == 0) then
    0
  else
    match sMaxAge with
    | some s => min s cap
    | none =>
      match maxAge with
      | some m => min m cap
      | none =>
        if mustReval then 0 else min defTtl cap

def hasExhaustedBucket : List (Nat × Nat) → Bool
  | [] => false
  | (r, _) :: rest => (r == 0) || hasExhaustedBucket rest

def maxExhaustedReset : List (Nat × Nat) → Nat
  | [] => 0
  | (r, t) :: rest =>
    if r == 0 then max t (maxExhaustedReset rest) else maxExhaustedReset rest

def multiBucketWaitSec (bs : List (Nat × Nat)) (cap : Nat) : Nat :=
  if hasExhaustedBucket bs then
    min (max (maxExhaustedReset bs) 1) cap
  else
    0

def classifyOpenAlexSingletonCredits
    (hasTraversal isContentPdf isValidEntity isReservedSeg isExternalUrlId : Bool)
    (segCount : Nat) : Nat :=
  if hasTraversal || isContentPdf then
    100
  else if isValidEntity && !isReservedSeg && ((segCount == 2) || isExternalUrlId) then
    0
  else
    1

def crossrefAdmit (polite : Bool) (inFlight rps : Nat) : Bool :=
  if polite then
    decide (inFlight <= 3) && decide (rps <= 10)
  else
    decide (inFlight <= 1) && decide (rps <= 5)

theorem retry_after_ignored_on_2xx_and_304 (status ra cap : Nat)
    (h : (200 <= status ∧ status < 300) ∨ status = 304) :
    effectiveRetryAfterSec status ra cap = 0 := by
  unfold effectiveRetryAfterSec isRetryAfterStatus
  rcases h with ⟨hge, hlt⟩ | h304
  · have h1 : (status == 429) = false := by
      apply beq_false_of_ne
      omega
    have h2 : (status == 503) = false := by
      apply beq_false_of_ne
      omega
    have h3 : decide (300 <= status) = false := by
      rw [decide_eq_false_iff_not]
      omega
    simp [h1, h2, h3]
  · subst h304
    simp

theorem retry_after_honored_on_429_503 (ra cap : Nat)
    (hra : 0 < ra) (hcap : ra <= cap) :
    effectiveRetryAfterSec 429 ra cap = ra ∧ effectiveRetryAfterSec 503 ra cap = ra := by
  unfold effectiveRetryAfterSec isRetryAfterStatus
  simp [hra, Nat.min_eq_left hcap]

theorem reset_disambiguator_bounded_and_delta_exact (raw now cap : Nat) :
    resolveResetDeltaSec raw now cap <= cap ∧
    (raw < epochResetPivot → raw <= cap → resolveResetDeltaSec raw now cap = raw) := by
  unfold resolveResetDeltaSec epochResetPivot epochResetMsPivot
  constructor
  · split
    · split <;> omega
    · split <;> omega
  · intro hlt hcap
    have hms : decide (1000000000000 <= raw) = false := by
      rw [decide_eq_false_iff_not]
      omega
    have hsec : decide (1000000000 <= raw) = false := by
      rw [decide_eq_false_iff_not]
      omega
    simp [hms, hsec, Nat.min_eq_left hcap]

theorem local_ttl_hit_preserves_lock80_all_providers (providerTag status used limit : Nat)
    (h : lock80Allows used limit) :
    lock80Allows (used + effectiveCallUnits providerTag true status) limit := by
  simpa [lock80Allows, effectiveCallUnits] using h

theorem hf_resolver_sixfold_lock80_expansion (used : Nat)
    (h : lock80Allows used 500) :
    lock80Allows (6 * used) 3000 := by
  unfold lock80Allows at *
  omega

theorem openalex_singleton_always_preserves_dual_lock80 (dUsed bUsed k : Nat)
    (hd : lock80Allows dUsed 10000) (hb : lock80Allows bUsed 1000) :
    lock80Allows (dUsed + k * openAlexOpCredits 0) 10000 ∧
    lock80Allows (bUsed + k * openAlexOpCredits 0) 1000 := by
  simpa [lock80Allows, openAlexOpCredits] using And.intro hd hb

theorem openalex_dual_lock80_strictly_prevents_429 (dUsed bUsed opTag : Nat)
    (hadm : admitOpenAlexDualLock80 dUsed bUsed opTag = true) :
    dUsed + openAlexOpCredits opTag <= 8000 ∧
    dUsed + openAlexOpCredits opTag < 10000 ∧
    bUsed + openAlexOpCredits opTag <= 800 ∧
    bUsed + openAlexOpCredits opTag < 1000 := by
  unfold admitOpenAlexDualLock80 at hadm
  revert hadm
  cases openAlexOpCredits opTag <;> simp <;> omega

theorem crossref_polite_dominates_public_pool (inFlight rps : Nat)
    (hpub : crossrefAdmit false inFlight rps = true) :
    crossrefAdmit true inFlight rps = true := by
  unfold crossrefAdmit at *
  simp at *
  omega

theorem t09_zero_credit_singleton_admitted_even_when_exhausted (hasKey : Bool) (dUsed bUsed : Nat) :
    admitOpenAlexTieredLock80 hasKey dUsed bUsed 0 = true := by
  simp [admitOpenAlexTieredLock80, openAlexOpCredits]

theorem t10_keyless_vs_keyed_lock80_tenfold_and_429_safe (dUsed bUsed opTag : Nat)
    (hnz : opTag != 0)
    (hadm : admitOpenAlexTieredLock80 false dUsed bUsed opTag = true) :
    dUsed + openAlexOpCredits opTag <= 800 ∧
    dUsed + openAlexOpCredits opTag < 1000 ∧
    admitOpenAlexTieredLock80 true (10 * dUsed) bUsed opTag = true := by
  unfold admitOpenAlexTieredLock80 openAlexDailyCap at *
  have hcpos : 0 < openAlexOpCredits opTag := by
    cases opTag with
    | zero => simp at hnz
    | succ k =>
      cases k with
      | zero => simp [openAlexOpCredits]
      | succ m =>
        cases m with
        | zero => simp [openAlexOpCredits]
        | succ r =>
          cases r <;> simp [openAlexOpCredits]
  have hcne : (openAlexOpCredits opTag == 0) = false := by
    apply beq_false_of_ne
    omega
  simp [hcne] at hadm ⊢
  omega

theorem t11_zero_credit_200_never_false_backoffs_at_zero_remaining (rem rst now cap : Nat) :
    scholarlyPostResponseWait 200 0 rem rst now cap = 0 ∧
    (0 < rst → rst <= cap → rst < epochResetPivot →
      scholarlyPostResponseWait 429 1 0 rst now cap = rst) := by
  constructor
  · unfold scholarlyPostResponseWait
    simp
  · intro hrst hcap hlt
    have hres : resolveResetDeltaSec rst now cap = rst :=
      (reset_disambiguator_bounded_and_delta_exact rst now cap).2 hlt hcap
    unfold scholarlyPostResponseWait
    simp [hrst, hres]

theorem t12_cache_control_ttl_bounded_and_non200_zero (status : Nat) (privOrNoStore : Bool) (maxAge cap : Nat) :
    resolveCacheControlTtlSec status privOrNoStore maxAge cap <= cap ∧
    ((status != 200 || privOrNoStore) = true →
      resolveCacheControlTtlSec status privOrNoStore maxAge cap = 0) := by
  unfold resolveCacheControlTtlSec
  constructor
  · split <;> omega
  · intro hdis
    cases privOrNoStore with
    | true => simp
    | false =>
      simp at hdis
      have hne : (status == 200) = false := by
        apply beq_false_of_ne
        exact hdis
      simp [hne]

private theorem mem_exhausted_implies_has_and_le (bs : List (Nat × Nat)) (t : Nat)
    (hmem : (0, t) ∈ bs) :
    hasExhaustedBucket bs = true ∧ t <= maxExhaustedReset bs := by
  induction bs with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨r, t0⟩
    simp only [List.mem_cons] at hmem
    rcases hmem with heq | htl
    · injection heq with hr ht
      subst hr
      subst ht
      constructor
      · simp [hasExhaustedBucket]
      · unfold maxExhaustedReset
        simp
        omega
    · obtain ⟨hhas, hle⟩ := ih htl
      constructor
      · simp [hasExhaustedBucket, hhas]
      · unfold maxExhaustedReset
        split <;> omega

theorem t13_multi_bucket_weakest_link_exhausted_blocks_and_bounds_wait
    (bs : List (Nat × Nat)) (t cap : Nat) :
    multiBucketWaitSec bs cap <= cap ∧
    ((0, t) ∈ bs →
      hasExhaustedBucket bs = true ∧
      min t cap <= multiBucketWaitSec bs cap) := by
  constructor
  · unfold multiBucketWaitSec
    split <;> omega
  · intro hmem
    obtain ⟨hhas, hle⟩ := mem_exhausted_implies_has_and_le bs t hmem
    refine ⟨hhas, ?_⟩
    unfold multiBucketWaitSec
    simp [hhas]
    omega

theorem t14_rfc9111_explicit_zero_or_must_revalidate_blocks_default_ttl
    (privOrNoStore mustReval : Bool) (sMaxAge maxAge : Option Nat) (defTtl cap : Nat) :
    resolveCacheControlRfc9111 200 privOrNoStore (some 0) maxAge mustReval defTtl cap = 0 ∧
    resolveCacheControlRfc9111 200 privOrNoStore none (some 0) mustReval defTtl cap = 0 ∧
    resolveCacheControlRfc9111 200 privOrNoStore none none true defTtl cap = 0 ∧
    resolveCacheControlRfc9111 200 privOrNoStore sMaxAge maxAge mustReval defTtl cap <= cap := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold resolveCacheControlRfc9111
    split <;> simp
  · unfold resolveCacheControlRfc9111
    split <;> simp
  · unfold resolveCacheControlRfc9111
    split <;> simp
  · unfold resolveCacheControlRfc9111
    split
    · omega
    · cases sMaxAge with
      | some s => dsimp; omega
      | none =>
        cases maxAge with
        | some m => dsimp; omega
        | none => dsimp; split <;> omega

theorem t15_reset_disambiguator_ms_epoch_bounded_and_exact (raw now cap : Nat)
    (hms : epochResetMsPivot <= raw) (hgt : 1000 * now < raw) :
    resolveResetDeltaSec raw now cap = min ((raw - 1000 * now + 999) / 1000) cap ∧
    resolveResetDeltaSec raw now cap <= cap := by
  unfold resolveResetDeltaSec epochResetMsPivot at *
  have h1 : decide (1000000000000 <= raw) = true := decide_eq_true hms
  have h2 : decide (raw <= 1000 * now) = false := by
    rw [decide_eq_false_iff_not]
    omega
  simp [h1, h2, Nat.min_le_right]

theorem t16_subresource_and_traversal_never_zero_credit_singleton
    (hasTraversal isContentPdf isValidEntity isReservedSeg isExternalUrlId : Bool)
    (segCount : Nat) :
    (hasTraversal = true →
      classifyOpenAlexSingletonCredits hasTraversal isContentPdf isValidEntity isReservedSeg isExternalUrlId segCount = 100) ∧
    ((segCount != 2) = true → isExternalUrlId = false →
      0 < classifyOpenAlexSingletonCredits hasTraversal isContentPdf isValidEntity isReservedSeg isExternalUrlId segCount) := by
  constructor
  · intro htr
    subst htr
    simp [classifyOpenAlexSingletonCredits]
  · intro hseg hext
    subst hext
    unfold classifyOpenAlexSingletonCredits
    have hne : (segCount == 2) = false := by
      cases h : (segCount == 2)
      · rfl
      · simp [bne, h] at hseg
    split
    · omega
    · simp [hne]

-- Finite boundary witnesses (`decide` used ONLY here to certify non-vacuity and non-tautology):
theorem w_ce1_multi_bucket :
    multiBucketWaitSec [(0, 12), (450, 3600)] 600 = 12 ∧
    multiBucketWaitSec [(450, 5), (0, 3600)] 600 = 600 ∧
    multiBucketWaitSec [(450, 5), (450, 3600)] 600 = 0 := by decide

theorem w_ce2_rfc9111_zero_blocks_def3600 :
    resolveCacheControlRfc9111 200 false none (some 0) true 3600 14400 = 0 ∧
    resolveCacheControlRfc9111 200 false (some 0) (some 7200) false 3600 14400 = 0 ∧
    resolveCacheControlRfc9111 200 false none none false 3600 14400 = 3600 := by decide

theorem w_ce3_ngrams_and_traversal_blocked :
    classifyOpenAlexSingletonCredits false false true false false 2 = 0 ∧
    classifyOpenAlexSingletonCredits false false true false false 3 = 1 ∧
    classifyOpenAlexSingletonCredits true false true false false 2 = 100 := by decide

theorem w_t15_ms_epoch_10s :
    resolveResetDeltaSec 1796334710000 1796334700 600 = 10 := by decide

#print axioms DriftWatch.ScholarlyHubTariff304.retry_after_ignored_on_2xx_and_304
#print axioms DriftWatch.ScholarlyHubTariff304.retry_after_honored_on_429_503
#print axioms DriftWatch.ScholarlyHubTariff304.reset_disambiguator_bounded_and_delta_exact
#print axioms DriftWatch.ScholarlyHubTariff304.local_ttl_hit_preserves_lock80_all_providers
#print axioms DriftWatch.ScholarlyHubTariff304.hf_resolver_sixfold_lock80_expansion
#print axioms DriftWatch.ScholarlyHubTariff304.openalex_singleton_always_preserves_dual_lock80
#print axioms DriftWatch.ScholarlyHubTariff304.openalex_dual_lock80_strictly_prevents_429
#print axioms DriftWatch.ScholarlyHubTariff304.crossref_polite_dominates_public_pool
#print axioms DriftWatch.ScholarlyHubTariff304.t09_zero_credit_singleton_admitted_even_when_exhausted
#print axioms DriftWatch.ScholarlyHubTariff304.t10_keyless_vs_keyed_lock80_tenfold_and_429_safe
#print axioms DriftWatch.ScholarlyHubTariff304.t11_zero_credit_200_never_false_backoffs_at_zero_remaining
#print axioms DriftWatch.ScholarlyHubTariff304.t12_cache_control_ttl_bounded_and_non200_zero
#print axioms DriftWatch.ScholarlyHubTariff304.t13_multi_bucket_weakest_link_exhausted_blocks_and_bounds_wait
#print axioms DriftWatch.ScholarlyHubTariff304.t14_rfc9111_explicit_zero_or_must_revalidate_blocks_default_ttl
#print axioms DriftWatch.ScholarlyHubTariff304.t15_reset_disambiguator_ms_epoch_bounded_and_exact
#print axioms DriftWatch.ScholarlyHubTariff304.t16_subresource_and_traversal_never_zero_credit_singleton

end DriftWatch.ScholarlyHubTariff304
