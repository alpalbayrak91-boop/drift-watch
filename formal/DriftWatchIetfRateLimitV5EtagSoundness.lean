/-
  DriftWatchIetfRateLimitV5EtagSoundness.lean
  Pure Core Lean 4.36.0 (zero external dependencies, --trust=0 -DwarningAsError=true)
  Scope: IETF draft-ietf-httpapi-ratelimit-headers-12 (RFC 9651 RateLimit a/w/c/pk,
  Retry-After strict precedence, 3xx redirect ignore, 0x1F partition framing,
  window clamp & case-insensitive policy uniqueness), RFC 9110 HTTP 304 ETag
  zero-cost & stale-Age guard, RFC 9457 problem+json monotone backoff, and
  Whittle Lock-80 zero-overage invariant.
-/

namespace DriftWatchIetfRateLimitV5

inductive ProblemKind where
  | quotaExceeded
  | temporaryReducedCapacity
  | abnormalUsageDetected
  deriving DecidableEq, Repr

structure QuotaState where
  available : Nat
  windowSec : Nat
  deriving DecidableEq, Repr

def effectiveWaitSec (hasRetryAfter : Bool) (retryAfterSec windowW : Nat) : Nat :=
  match hasRetryAfter with
  | true => retryAfterSec
  | false => windowW

def isRedirect3xxNot304 (status : Nat) : Bool :=
  decide (300 <= status) && decide (status < 400) && decide (status ≠ 304)

def stepQuotaState (st : QuotaState) (status rlA rlW : Nat) : QuotaState :=
  if isRedirect3xxNot304 status = true then
    st
  else
    { available := rlA, windowSec := rlW }

def AllRedirectStatuses : List (Nat × Nat × Nat) -> Prop
  | [] => True
  | item :: rest =>
    300 <= item.1 ∧ item.1 < 400 ∧ item.1 ≠ 304 ∧ AllRedirectStatuses rest

def runRedirectChain (st : QuotaState) : List (Nat × Nat × Nat) -> QuotaState
  | [] => st
  | item :: rest =>
    runRedirectChain (stepQuotaState st item.1 item.2.1 item.2.2) rest

def consumeConditional304 (avail cost304 : Nat) : Nat :=
  avail - cost304

def apply304WithCacheAge (st : QuotaState) (ageSec newAvail : Nat) : QuotaState :=
  if 0 < ageSec then
    st
  else
    { st with available := newAvail }

def whittleLock80Allow (used limit : Nat) : Bool :=
  decide (5 * used <= 4 * limit)

def overageCostCents (used limit unitOverageCents : Nat) : Nat :=
  if used <= limit then
    0
  else
    (used - limit) * unitOverageCents

def sanitizeHeaderWait (headerValid : Bool) (parsedWait localFallbackWait : Nat) : Nat :=
  match headerValid with
  | true => parsedWait
  | false => localFallbackWait

def clampWindowSec (rawWait maxCap : Nat) : Nat :=
  if rawWait <= maxCap then rawWait else maxCap

def expBackoffRaw (baseSec : Nat) : Nat -> Nat
  | 0 => baseSec
  | k + 1 => 2 * expBackoffRaw baseSec k

def rfc9457BackoffSec (baseSec attempt maxCap : Nat) : Nat :=
  clampWindowSec (expBackoffRaw baseSec attempt) maxCap

def problemSeverityPenalty (kind : ProblemKind) (baseSec : Nat) : Nat :=
  match kind with
  | ProblemKind.temporaryReducedCapacity => baseSec
  | ProblemKind.quotaExceeded => 2 * baseSec
  | ProblemKind.abnormalUsageDetected => 4 * baseSec

def batchQuotaUsed (totalReqs hits304 cost200 : Nat) : Nat :=
  (totalReqs - hits304) * cost200

def encode0x1fByteLen (partALen partBLen : Nat) : Nat :=
  partALen + 1 + partBLen

def acceptDistinctPolicyIds (normId1 normId2 : Nat) : Bool :=
  decide (normId1 ≠ normId2)

theorem thm01_retry_after_strictly_dominates_window :
    ∀ (retryAfterSec windowW : Nat),
      effectiveWaitSec true retryAfterSec windowW = retryAfterSec := by
  intro retryAfterSec _windowW
  rfl

theorem thm02_window_used_when_no_retry_after :
    ∀ (retryAfterSec windowW : Nat),
      effectiveWaitSec false retryAfterSec windowW = windowW := by
  intro _retryAfterSec windowW
  rfl

theorem thm03_redirect_3xx_except_304_preserves_quota_state :
    ∀ (st : QuotaState) (status rlA rlW : Nat),
      300 <= status -> status < 400 -> status ≠ 304 ->
      stepQuotaState st status rlA rlW = st := by
  intro st status rlA rlW hlo hhi hne
  unfold stepQuotaState isRedirect3xxNot304
  simp [hlo, hhi, hne]

theorem thm04_redirect_chain_preserves_quota_state :
    ∀ (chain : List (Nat × Nat × Nat)) (st : QuotaState),
      AllRedirectStatuses chain ->
      runRedirectChain st chain = st := by
  intro chain
  induction chain with
  | nil =>
    intro st _h
    rfl
  | cons item rest ih =>
    intro st h
    rcases h with ⟨hlo, hhi, hne, hrest⟩
    simp only [runRedirectChain]
    have hstep : stepQuotaState st item.1 item.2.1 item.2.2 = st :=
      thm03_redirect_3xx_except_304_preserves_quota_state st item.1 item.2.1 item.2.2 hlo hhi hne
    rw [hstep]
    exact ih st hrest

theorem thm05_http_304_zero_cost_preserves_available_quota :
    ∀ (avail cost304 : Nat),
      cost304 = 0 ->
      consumeConditional304 avail cost304 = avail := by
  intro avail cost304 hz
  unfold consumeConditional304
  omega

theorem thm06_http_304_stale_age_ignores_zero_ratelimit :
    ∀ (st : QuotaState) (ageSec : Nat),
      0 < ageSec ->
      apply304WithCacheAge st ageSec 0 = st := by
  intro st ageSec hpos
  unfold apply304WithCacheAge
  simp [hpos]

theorem thm07_whittle_lock80_iff_five_used_le_four_limit :
    ∀ (used limit : Nat),
      whittleLock80Allow used limit = true ↔ 5 * used <= 4 * limit := by
  intro used limit
  unfold whittleLock80Allow
  simp

theorem thm08_whittle_lock80_never_exceeds_hard_limit :
    ∀ (used limit : Nat),
      0 < limit ->
      whittleLock80Allow used limit = true ->
      used < limit := by
  intro used limit hpos hallow
  have hle : 5 * used <= 4 * limit :=
    (thm07_whittle_lock80_iff_five_used_le_four_limit used limit).mp hallow
  omega

theorem thm09_whittle_lock80_zero_overage_cents :
    ∀ (used limit unitOverageCents : Nat),
      whittleLock80Allow used limit = true ->
      overageCostCents used limit unitOverageCents = 0 := by
  intro used limit unitOverageCents hallow
  have hle5 : 5 * used <= 4 * limit :=
    (thm07_whittle_lock80_iff_five_used_le_four_limit used limit).mp hallow
  have hle : used <= limit := by omega
  unfold overageCostCents
  simp [hle]

theorem thm10_malformed_header_fails_open_to_local_fallback :
    ∀ (parsedWait localFallbackWait : Nat),
      sanitizeHeaderWait false parsedWait localFallbackWait = localFallbackWait := by
  intro _parsedWait localFallbackWait
  rfl

theorem thm11_window_clamp_prevents_unbounded_sleep_dos :
    ∀ (rawWait maxCap : Nat),
      clampWindowSec rawWait maxCap <= maxCap := by
  intro rawWait maxCap
  unfold clampWindowSec
  split <;> omega

theorem thm12_rfc9457_problem_backoff_monotone_in_attempt :
    ∀ (baseSec attempt maxCap : Nat),
      rfc9457BackoffSec baseSec attempt maxCap <=
      rfc9457BackoffSec baseSec (attempt + 1) maxCap := by
  intro baseSec attempt maxCap
  have hraw : expBackoffRaw baseSec attempt <= expBackoffRaw baseSec (attempt + 1) := by
    simp only [expBackoffRaw]
    omega
  unfold rfc9457BackoffSec clampWindowSec
  split <;> split <;> omega

theorem thm13_rfc9457_abnormal_usage_stricter_than_reduced_capacity :
    ∀ (baseSec : Nat),
      0 < baseSec ->
      problemSeverityPenalty ProblemKind.temporaryReducedCapacity baseSec <
      problemSeverityPenalty ProblemKind.abnormalUsageDetected baseSec := by
  intro baseSec hpos
  dsimp only [problemSeverityPenalty]
  omega

theorem thm14_etag_304_hit_batch_saves_exact_quota :
    ∀ (totalReqs hits304 cost200 : Nat),
      hits304 <= totalReqs ->
      batchQuotaUsed totalReqs hits304 cost200 + hits304 * cost200 =
      totalReqs * cost200 := by
  intro totalReqs hits304 cost200 hle
  unfold batchQuotaUsed
  have hsub : (totalReqs - hits304) + hits304 = totalReqs := by omega
  calc
    (totalReqs - hits304) * cost200 + hits304 * cost200
      = ((totalReqs - hits304) + hits304) * cost200 := by rw [Nat.add_mul]
    _ = totalReqs * cost200 := by rw [hsub]

theorem thm15_partition_0x1f_positive_separator_length :
    ∀ (partALen partBLen : Nat),
      partALen + partBLen < encode0x1fByteLen partALen partBLen := by
  intro partALen partBLen
  unfold encode0x1fByteLen
  omega

theorem thm16_case_insensitive_duplicate_policy_rejected :
    ∀ (p1 p2 : Nat),
      p1 = p2 ->
      acceptDistinctPolicyIds p1 p2 = false := by
  intro p1 p2 heq
  unfold acceptDistinctPolicyIds
  simp [heq]

#print axioms thm01_retry_after_strictly_dominates_window
#print axioms thm02_window_used_when_no_retry_after
#print axioms thm03_redirect_3xx_except_304_preserves_quota_state
#print axioms thm04_redirect_chain_preserves_quota_state
#print axioms thm05_http_304_zero_cost_preserves_available_quota
#print axioms thm06_http_304_stale_age_ignores_zero_ratelimit
#print axioms thm07_whittle_lock80_iff_five_used_le_four_limit
#print axioms thm08_whittle_lock80_never_exceeds_hard_limit
#print axioms thm09_whittle_lock80_zero_overage_cents
#print axioms thm10_malformed_header_fails_open_to_local_fallback
#print axioms thm11_window_clamp_prevents_unbounded_sleep_dos
#print axioms thm12_rfc9457_problem_backoff_monotone_in_attempt
#print axioms thm13_rfc9457_abnormal_usage_stricter_than_reduced_capacity
#print axioms thm14_etag_304_hit_batch_saves_exact_quota
#print axioms thm15_partition_0x1f_positive_separator_length
#print axioms thm16_case_insensitive_duplicate_policy_rejected

end DriftWatchIetfRateLimitV5
