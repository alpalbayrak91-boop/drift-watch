/- 
SPDX-FileCopyrightText: 2026 Alp Albayrak
SPDX-License-Identifier: MIT

DriftWatchScholarlyHubTariff304Soundness.lean

WHAT THIS FILE PROVES (12 Universal Nat/Bool Soundness Theorems, 0 sorry, 0 native_decide, no finite-point-only checks):
1. `retry_after_ignored_on_2xx_and_304`: For all `status ra cap : Nat`, if `(200 <= status ∧ status < 300) ∨ status = 304`,
   `effectiveRetryAfterSec status ra cap = 0` (eliminating Zenodo HTTP 200 + `Retry-After: 60` false stalls per RFC 9110 Sec 10.2.3).
2. `retry_after_honored_on_429_503`: For all `ra cap : Nat` with `0 < ra` and `ra <= cap`,
   `effectiveRetryAfterSec 429 ra cap = ra` and `effectiveRetryAfterSec 503 ra cap = ra`.
3. `reset_disambiguator_bounded_and_delta_exact`: For all `raw now cap : Nat`,
   `resolveResetDeltaSec raw now cap <= cap`; moreover, whenever `raw < 1000000000` and `raw <= cap`
   (e.g., OpenAlex relative `x-ratelimit-reset` seconds to 00:00 UTC or HF `RateLimit;t=`),
   `resolveResetDeltaSec raw now cap = raw` regardless of `now` (preventing negative `raw - now` underflow).
4. `local_ttl_hit_preserves_lock80_all_providers`: For all `providerTag status used limit : Nat`,
   if `5 * used <= 4 * limit`, then a local TTL cache hit (`ttlHit = true`) yields `0` upstream units
   and universally preserves `5 * (used + effectiveCallUnits providerTag true status) <= 4 * limit`
   even on providers where HTTP 304 or ignored `If-None-Match` burns 1 unit (HF `api`, Zenodo).
5. `hf_resolver_sixfold_lock80_expansion`: For all `used : Nat`, if `used` satisfies Lock-80 on
   Hugging Face anonymous `api` (`5 * used <= 4 * 500`), then `6 * used` satisfies Lock-80 on
   Hugging Face `resolvers` (`5 * (6 * used) <= 4 * 3000`).
6. `openalex_singleton_always_preserves_dual_lock80`: For all `dUsed bUsed k : Nat`, if daily and
   5-minute burst counters satisfy Lock-80 (`5 * dUsed <= 4 * 10000` and `5 * bUsed <= 4 * 1000`),
   executing `k` singleton lookups (`opTag = 0`, `0` credits) preserves both Lock-80 bounds.
7. `openalex_dual_lock80_strictly_prevents_429`: For all `dUsed bUsed opTag : Nat`, if
   `admitOpenAlexDualLock80 dUsed bUsed opTag = true`, then `dUsed + openAlexOpCredits opTag <= 8000`
   (`< 10000` daily cap) and `bUsed + openAlexOpCredits opTag <= 800` (`< 1000` 5-minute new-key ramp cap).
8. `crossref_polite_dominates_public_pool`: For all `inFlight rps : Nat`, admissibility under Crossref
   `public-single` (`inFlight <= 1 ∧ rps <= 5`) implies admissibility under `polite-single`
   (`inFlight <= 3 ∧ rps <= 10`), with strictly larger capacity (`3 * 1 = 3` and `2 * 5 = 10`).
9. `t09_zero_credit_singleton_admitted_even_when_exhausted`: For all `hasKey : Bool` and `dUsed bUsed : Nat`,
   `admitOpenAlexTieredLock80 hasKey dUsed bUsed 0 = true` even when `dUsed` exceeds keyless (`1000`) or
   authenticated (`10000`) daily credit caps.
10. `t10_keyless_vs_keyed_lock80_tenfold_and_429_safe`: For all `dUsed bUsed opTag : Nat` with `opTag != 0`,
    keyless admission (`hasKey = false`) guarantees `dUsed + openAlexOpCredits opTag <= 800 < 1000`, and
    moreover implies authenticated admission at `10 * dUsed` (`admitOpenAlexTieredLock80 true (10 * dUsed) bUsed opTag = true`).
11. `t11_zero_credit_200_never_false_backoffs_at_zero_remaining`: For all `rem rst now cap : Nat`,
    a `200 OK` zero-credit singleton (`creditsUsed = 0`) yields `scholarlyPostResponseWait 200 0 rem rst now cap = 0`
    even when `rem = 0` and `0 < rst`, whereas `status = 429` with `0 < rst <= cap` (`rst < epochResetPivot`)
    yields exact backoff `rst`.
12. `t12_cache_control_ttl_bounded_and_non200_zero`: For all `status : Nat`, `privOrNoStore : Bool`, and `maxAge cap : Nat`,
    `resolveCacheControlTtlSec status privOrNoStore maxAge cap <= cap`, and whenever `status != 200 ∨ privOrNoStore = true`,
    `resolveCacheControlTtlSec status privOrNoStore maxAge cap = 0`.

WHAT THIS FILE DOES NOT PROVE:
- It does not model TCP/TLS transport jitter, DNS failures, or provider-side dynamic policy edits
  between requests; empirical multi-provider traffic behavior is evaluated by the CRN-500 Python suite.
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

def resolveResetDeltaSec (rawReset nowEpoch cap : Nat) : Nat :=
  if decide (epochResetPivot <= rawReset) then
    min (rawReset - nowEpoch) cap
  else
    min rawReset cap

/-- Provider tags: 0 = GitHub (304 costs 0), 1 = HuggingFace API (304 costs 1), 2 = Zenodo (ignores If-None-Match -> 200 costs 1). -/
def effectiveCallUnits (providerTag : Nat) (ttlHit : Bool) (httpStatus : Nat) : Nat :=
  if ttlHit then
    0
  else if providerTag == 0 && httpStatus == 304 then
    0
  else
    1

/-- OpenAlex Dec 2026 credit schedule: 0=singleton(0), 1=filter(1), 2=search(10), 3=rerankSearch(20), 4=contentPdf(100). -/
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
  unfold resolveResetDeltaSec epochResetPivot
  constructor
  · split <;> omega
  · intro hlt hcap
    have hcond : decide (1000000000 <= raw) = false := by
      rw [decide_eq_false_iff_not]
      omega
    simp [hcond, Nat.min_eq_left hcap]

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

end DriftWatch.ScholarlyHubTariff304
