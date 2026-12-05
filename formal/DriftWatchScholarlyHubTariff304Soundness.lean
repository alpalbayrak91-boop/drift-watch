/-
SPDX-FileCopyrightText: 2026 Alp Albayrak
SPDX-License-Identifier: MIT

DriftWatchScholarlyHubTariff304Soundness.lean

WHAT THIS FILE PROVES (13 Universal Nat/Bool Soundness Theorems, 0 sorryAx, 0 native_decide, no finite-point-only checks):
1. `retry_after_ignored_on_2xx_and_304`: For all `status ra cap : Nat`, if `(200 <= status ∧ status < 300) ∨ status = 304`,
   `effectiveRetryAfterSec status ra cap = 0` (eliminating Zenodo HTTP 200 + `Retry-After: 60` false stalls per RFC 9110 Sec 10.2.3).
2. `retry_after_honored_on_429_503`: For all `ra cap : Nat` with `0 < ra` and `ra <= cap`,
   `effectiveRetryAfterSec 429 ra cap = ra` and `effectiveRetryAfterSec 503 ra cap = ra`.
3. `reset_disambiguator_bounded_and_delta_exact`: For all `raw now cap : Nat`,
   `resolveResetDeltaSec raw now cap <= cap`; moreover, whenever `raw < 1000000000` and `raw <= cap`,
   `resolveResetDeltaSec raw now cap = raw` regardless of `now`.
4. `local_ttl_hit_preserves_lock80_all_providers`: For all `providerTag status used limit : Nat`,
   if `5 * used <= 4 * limit`, then a local TTL cache hit (`ttlHit = true`) yields `0` upstream units
   and universally preserves Lock-80.
5. `hf_resolver_sixfold_lock80_expansion`: For all `used : Nat`, Lock-80 on HF `api` (`500`)
   implies Lock-80 for `6 * used` on HF `resolvers` (`3000`).
6. `openalex_singleton_always_preserves_dual_lock80`: For all `dUsed bUsed k : Nat`, `k` singleton
   lookups (`0` credits) preserve both daily (`10000`) and 5-minute (`1000`) Lock-80 bounds.
7. `openalex_dual_lock80_strictly_prevents_429`: For all `dUsed bUsed opTag : Nat`,
   `admitOpenAlexDualLock80 dUsed bUsed opTag = true` strictly bounds post-call usage below caps.
8. `crossref_polite_dominates_public_pool`: Admissibility under Crossref `public-single` (`1, 5`)
   implies admissibility under `polite-single` (`3, 10`).
9. `crossref_array_strictly_tighter_than_single`: For all `polite : Bool` and `inFlight rps : Nat`,
   admissibility on Crossref list/array routes (`polite-array` `3 RPS`, `public-array` `1 RPS`)
   implies admissibility on singleton routes (`10 RPS` / `5 RPS`).
10. `crossref_polite_dominates_public_all_routes`: For all `isArray : Bool` and `inFlight rps : Nat`,
    admissibility in Crossref public pool implies admissibility in polite pool across both single and array routes.
11. `hf_redirect_hops_amplify_burn_unless_ttl`: For all `hops : Nat`, local TTL short-circuiting
    burns `0` units regardless of `hops`, whereas cache-miss HF `307` repo-rename chains burn `1 + hops` units.
12. `unpaywall_sunset_search_blocked_and_doi_lock80_safe`: For all `hasEmail : Bool` and `used : Nat`,
    retired `/v2/search` (`isSearch = true`) is unconditionally rejected, and admitted `/v2/{doi}`
    strictly satisfies `used + 1 <= 80000 < 100000`.
13. `epmc_missing_resultlist_zero_cache_ttl`: For all `httpStatus ttlSec : Nat`, an Europe PMC
    envelope lacking `resultList` (`hasResultList = false`) receives `0` cache TTL even on `HTTP 200`.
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

/-- Provider tags: 0 = GitHub (304 costs 0 when hops=0), 1 = HuggingFace API, 2 = Zenodo, 3 = EuropePMC. -/
def effectiveCallUnits (providerTag : Nat) (ttlHit : Bool) (httpStatus : Nat) : Nat :=
  if ttlHit then
    0
  else if providerTag == 0 && httpStatus == 304 then
    0
  else
    1

def effectiveCallUnitsWithRedirects (providerTag : Nat) (ttlHit : Bool) (httpStatus hops : Nat) : Nat :=
  if ttlHit then
    0
  else if providerTag == 0 && httpStatus == 304 && hops == 0 then
    0
  else
    1 + hops

/-- OpenAlex Nov 2026 credit schedule: 0=singleton(0), 1=filter(1), 2=search(10), 3=rerankSearch(20), 4=contentPdf(100). -/
def openAlexOpCredits (opTag : Nat) : Nat :=
  match opTag with
  | 0 => 0
  | 1 => 1
  | 2 => 10
  | 3 => 20
  | _ => 100

def admitOpenAlexDualLock80 (dailyUsed burst5mUsed opTag : Nat) : Bool :=
  let c := openAlexOpCredits opTag
  decide (5 * (dailyUsed + c) <= 4 * 10000) && decide (5 * (burst5mUsed + c) <= 4 * 1000)

def crossrefAdmit (polite : Bool) (inFlight rps : Nat) : Bool :=
  if polite then
    decide (inFlight <= 3) && decide (rps <= 10)
  else
    decide (inFlight <= 1) && decide (rps <= 5)

def crossrefRouteAdmit (polite isArray : Bool) (inFlight rps : Nat) : Bool :=
  match polite, isArray with
  | true, true => decide (inFlight <= 3) && decide (rps <= 3)
  | true, false => decide (inFlight <= 3) && decide (rps <= 10)
  | false, true => decide (inFlight <= 1) && decide (rps <= 1)
  | false, false => decide (inFlight <= 1) && decide (rps <= 5)

def admitUnpaywallRoute (isSearch hasEmail : Bool) (dailyUsed : Nat) : Bool :=
  if isSearch || !hasEmail then
    false
  else
    decide (5 * (dailyUsed + 1) <= 4 * 100000)

def effectiveCacheTtlSec (providerTag httpStatus : Nat) (hasResultList : Bool) (ttlSec : Nat) : Nat :=
  if httpStatus != 200 then
    0
  else if providerTag == 3 && !hasResultList then
    0
  else
    ttlSec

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

theorem crossref_array_strictly_tighter_than_single (polite : Bool) (inFlight rps : Nat)
    (harr : crossrefRouteAdmit polite true inFlight rps = true) :
    crossrefRouteAdmit polite false inFlight rps = true := by
  cases polite <;> simp [crossrefRouteAdmit] at * <;> omega

theorem crossref_polite_dominates_public_all_routes (isArray : Bool) (inFlight rps : Nat)
    (hpub : crossrefRouteAdmit false isArray inFlight rps = true) :
    crossrefRouteAdmit true isArray inFlight rps = true := by
  cases isArray <;> simp [crossrefRouteAdmit] at * <;> omega

theorem hf_redirect_hops_amplify_burn_unless_ttl (hops : Nat) :
    effectiveCallUnitsWithRedirects 1 true 200 hops = 0 ∧
    effectiveCallUnitsWithRedirects 1 false 200 hops = 1 + hops := by
  simp [effectiveCallUnitsWithRedirects]

theorem unpaywall_sunset_search_blocked_and_doi_lock80_safe (hasEmail : Bool) (used : Nat) :
    admitUnpaywallRoute true hasEmail used = false ∧
    (admitUnpaywallRoute false hasEmail used = true → used + 1 <= 80000 ∧ used + 1 < 100000) := by
  constructor
  · simp [admitUnpaywallRoute]
  · intro hadm
    cases hasEmail
    · simp [admitUnpaywallRoute] at hadm
    · simp [admitUnpaywallRoute] at hadm
      omega

theorem epmc_missing_resultlist_zero_cache_ttl (httpStatus ttlSec : Nat) :
    effectiveCacheTtlSec 3 httpStatus false ttlSec = 0 := by
  unfold effectiveCacheTtlSec
  split <;> simp

#print axioms DriftWatch.ScholarlyHubTariff304.retry_after_ignored_on_2xx_and_304
#print axioms DriftWatch.ScholarlyHubTariff304.retry_after_honored_on_429_503
#print axioms DriftWatch.ScholarlyHubTariff304.reset_disambiguator_bounded_and_delta_exact
#print axioms DriftWatch.ScholarlyHubTariff304.local_ttl_hit_preserves_lock80_all_providers
#print axioms DriftWatch.ScholarlyHubTariff304.hf_resolver_sixfold_lock80_expansion
#print axioms DriftWatch.ScholarlyHubTariff304.openalex_singleton_always_preserves_dual_lock80
#print axioms DriftWatch.ScholarlyHubTariff304.openalex_dual_lock80_strictly_prevents_429
#print axioms DriftWatch.ScholarlyHubTariff304.crossref_polite_dominates_public_pool
#print axioms DriftWatch.ScholarlyHubTariff304.crossref_array_strictly_tighter_than_single
#print axioms DriftWatch.ScholarlyHubTariff304.crossref_polite_dominates_public_all_routes
#print axioms DriftWatch.ScholarlyHubTariff304.hf_redirect_hops_amplify_burn_unless_ttl
#print axioms DriftWatch.ScholarlyHubTariff304.unpaywall_sunset_search_blocked_and_doi_lock80_safe
#print axioms DriftWatch.ScholarlyHubTariff304.epmc_missing_resultlist_zero_cache_ttl

end DriftWatch.ScholarlyHubTariff304
