/-
SPDX-FileCopyrightText: 2026 Alp Albayrak
SPDX-License-Identifier: MIT

DriftWatchGitHubNatRateLimit304Soundness.lean

WHAT THIS FILE PROVES (Universal Nat Soundness Theorems, 0 sorry, 0 native_decide):
1. `etag_304_preserves_lock80`: For all `used limit : Nat`, if `5 * used <= 4 * limit`,
   then adding an HTTP 304 Not Modified conditional ETag hit (`primaryCost 304 c = 0`)
   universally preserves `5 * (used + primaryCost 304 c) <= 4 * limit`.
2. `unauth_code_search_rejected_zero_burn`: For all `used : Nat`, unauthenticated
   `/search/code` preflight (`admitCodeSearch false used`) evaluates to `false`.
3. `rest_mutating_secondary_cost_fivefold`: For all `reads muts : Nat`, adding one
   mutating REST request (`POST`/`PUT`/`PATCH`/`DELETE`) increases secondary-window
   points by exactly `5` and satisfies `5 * (muts + 1) <= restSecondaryPoints reads (muts + 1)`.
4. `lock80_strict_headroom_ge_five`: For all `used limit : Nat` with `limit >= 5`,
   the integer Lock-80 guard `5 * used <= 4 * limit` strictly implies `used < limit`
   (preventing primary exhaustion across all GitHub buckets: 10, 30, 60, 900, 2000, 5000).
5. `secondary_wait_at_least_60s`: For all `attempt cap : Nat` with `cap >= 60`,
   the secondary 403/429 backoff satisfies `60 <= secondaryWaitSec attempt cap`
   and `secondaryWaitSec attempt cap <= cap`.
6. `secondary_wait_monotone`: For all `a1 a2 cap : Nat`, `a1 <= a2` implies
   `secondaryWaitSec a1 cap <= secondaryWaitSec a2 cap`.
7. `graphql_coalescing_strict_saving`: For all `used k c : Nat` with `1 <= c` and `c < k`,
   coalescing `k` REST calls into one GraphQL query of cost `c` strictly reduces cumulative
   primary quota consumption (`used + c < used + k`).
8. `precedence_retry_after_overrides_reset`: For all `ra rem rst now attempt cap : Nat`,
   whenever `ra > 0` and `ra <= cap`, `resolve403WaitSec ra rem rst now attempt cap = ra`.

WHAT THIS FILE DOES NOT PROVE:
- It does not model network packet loss, TLS handshake latency, or GitHub server-side clock
  skew beyond integer UTC epoch seconds (`rst - now`).
- Empirical traffic distributions are evaluated separately by the CRN-500 Python test suite.
-/

namespace DriftWatch.GitHubNatRateLimit304

def lock80Allows (used limit : Nat) : Prop :=
  5 * used <= 4 * limit

def primaryCost (statusCode graphqlCost : Nat) : Nat :=
  if statusCode == 304 then 0 else max 1 graphqlCost

def admitCodeSearch (authenticated : Bool) (used : Nat) : Bool :=
  authenticated && decide (5 * (used + 1) <= 4 * 10)

def restSecondaryPoints (readCalls mutatingCalls : Nat) : Nat :=
  readCalls + 5 * mutatingCalls

def pow2Clamped (attempt : Nat) : Nat :=
  2 ^ (min attempt 10)

def secondaryWaitSec (attempt cap : Nat) : Nat :=
  min (60 * pow2Clamped attempt) cap

def resolve403WaitSec (retryAfter remaining resetEpoch nowEpoch attempt cap : Nat) : Nat :=
  if retryAfter > 0 then
    min retryAfter cap
  else if remaining == 0 then
    if resetEpoch > nowEpoch then min (resetEpoch - nowEpoch) cap else min 60 cap
  else
    secondaryWaitSec attempt cap

theorem etag_304_preserves_lock80 (used limit c : Nat)
    (h : lock80Allows used limit) :
    lock80Allows (used + primaryCost 304 c) limit := by
  simpa [lock80Allows, primaryCost] using h

theorem unauth_code_search_rejected_zero_burn (used : Nat) :
    admitCodeSearch false used = false := by
  simp [admitCodeSearch]

theorem rest_mutating_secondary_cost_fivefold (reads muts : Nat) :
    restSecondaryPoints reads (muts + 1) = restSecondaryPoints reads muts + 5 /\
    5 * (muts + 1) <= restSecondaryPoints reads (muts + 1) := by
  unfold restSecondaryPoints
  omega

theorem lock80_strict_headroom_ge_five (used limit : Nat)
    (hlim : 5 <= limit) (hlock : lock80Allows used limit) :
    used < limit := by
  unfold lock80Allows at hlock
  omega

private theorem one_le_pow2 (n : Nat) : 1 <= 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih => omega

private theorem pow2_mono {m n : Nat} (h : m <= n) : 2 ^ m <= 2 ^ n := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step b _ ih =>
    have h2 : 2 ^ b <= 2 ^ (b + 1) := by
      rw [Nat.pow_succ]
      omega
    exact Nat.le_trans ih h2

theorem secondary_wait_at_least_60s (attempt cap : Nat) (hcap : 60 <= cap) :
    60 <= secondaryWaitSec attempt cap /\ secondaryWaitSec attempt cap <= cap := by
  unfold secondaryWaitSec pow2Clamped
  have hp : 1 <= 2 ^ (min attempt 10) := one_le_pow2 (min attempt 10)
  have h60 : 60 <= 60 * 2 ^ (min attempt 10) := by
    have := Nat.mul_le_mul_left 60 hp
    simpa using this
  omega

theorem secondary_wait_monotone {a1 a2 : Nat} (cap : Nat) (h : a1 <= a2) :
    secondaryWaitSec a1 cap <= secondaryWaitSec a2 cap := by
  unfold secondaryWaitSec pow2Clamped
  have hmin : min a1 10 <= min a2 10 := by omega
  have hp : 2 ^ (min a1 10) <= 2 ^ (min a2 10) := pow2_mono hmin
  have hm : 60 * 2 ^ (min a1 10) <= 60 * 2 ^ (min a2 10) := Nat.mul_le_mul_left 60 hp
  omega

theorem graphql_coalescing_strict_saving (used k c : Nat)
    (_hc : 1 <= c) (hlt : c < k) :
    used + c < used + k := by
  omega

theorem precedence_retry_after_overrides_reset
    (ra rem rst now attempt cap : Nat)
    (hra : 0 < ra) (hcap : ra <= cap) :
    resolve403WaitSec ra rem rst now attempt cap = ra := by
  unfold resolve403WaitSec
  simp [hra, Nat.min_eq_left hcap]

#print axioms DriftWatch.GitHubNatRateLimit304.etag_304_preserves_lock80
#print axioms DriftWatch.GitHubNatRateLimit304.unauth_code_search_rejected_zero_burn
#print axioms DriftWatch.GitHubNatRateLimit304.rest_mutating_secondary_cost_fivefold
#print axioms DriftWatch.GitHubNatRateLimit304.lock80_strict_headroom_ge_five
#print axioms DriftWatch.GitHubNatRateLimit304.secondary_wait_at_least_60s
#print axioms DriftWatch.GitHubNatRateLimit304.secondary_wait_monotone
#print axioms DriftWatch.GitHubNatRateLimit304.graphql_coalescing_strict_saving
#print axioms DriftWatch.GitHubNatRateLimit304.precedence_retry_after_overrides_reset

end DriftWatch.GitHubNatRateLimit304
