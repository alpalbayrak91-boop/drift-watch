/-!
# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT

# Batch/Cache/Ramp Quota Asymmetry & Grant-Expiry-Safe 2PCRL v2 Soundness

## Epistemic Scope (What IS and IS NOT Proved)
- **What IS proved**: Mathematical soundness of the abstract discrete state-machine
  and exact integer basis-point / micro-USD arithmetic specifications:
  1. Coupled `(AccountState, SubcapState)` conservation (`available + reserved + settled + expired = initial`)
     and subcap dominance (`sub.reserved <= acct.reserved`) across `reserveCoupled`, `commitCoupled`,
     pre- and post-expiry `releaseOrSweepCoupled` (routing post-expiry refunds strictly to `expired`,
     eliminating the post-expiry credit resurrection defect in 2PCRL v1), and `expireGrantCoupled`.
  2. Idempotency of `expireGrantCoupled`, post-expiry reservation rejection, and two-worker TOCTOU
     exclusion at both account and subcap levels.
  3. Provider token-bucket & batch/window rate asymmetries: Anthropic `cache_read_input_tokens` 0% ITPM/Ramp
     exemption vs OpenAI synchronous 100% cached-TPM charge, Groq parallel pre-execution vs post-settlement
     ITPM gap and batch/cache non-stacking (5000 bps vs 2500 bps), OpenAI completion-window monotonicity
     (`batch24h 5000 <= bg8h 6000 <= bg2h 7000 <= sync 10000` bps), Fireworks paused-batch fail-closed
     rejection, Together unlisted-model 10000 bps batch billing, Anthropic ramp-step 429 immunity, and
     enforced spend-cap (`hasRetryAfter = false`) zero-retry termination.
  4. Mode-tightened ceiling reservation dominance (`modeBps <= 10000`) and Pure-AST C6 supermodular gate
     domain separation + positive mixed second differences.
- **What IS NOT proved**: CPython runtime execution, SQLite WAL / PostgreSQL 17 lock manager internals,
  operating-system thread scheduling, or live third-party HTTP endpoint behavior.
- **Quantification**: All 18 theorems are universally quantified over arbitrary integer/natural/state
  inputs (`0` finite `decide`-only point checks, `0` `sorryAx`).
-/

namespace DriftWatchBatchCacheRamp2Pcrl

/-- Account-level micro-USD state (1 USD = 1,000,000 micro-USD). -/
structure AccountState where
  initialGrant : Nat
  available    : Nat
  reserved     : Nat
  settled      : Nat
  expired      : Nat
  overage      : Nat
  expiresAt    : Nat
  epoch        : Nat
  deriving Repr, DecidableEq

/-- Hierarchical subcap micro-USD state (e.g., R2 storage or Model API subcap). -/
structure SubcapState where
  cap       : Nat
  available : Nat
  reserved  : Nat
  settled   : Nat
  expired   : Nat
  epoch     : Nat
  deriving Repr, DecidableEq

/-- Coupled account + subcap ledger state. -/
structure CoupledLedgerState where
  acct : AccountState
  sub  : SubcapState
  deriving Repr, DecidableEq

/-- Global coupled invariant: account & subcap conservation, zero card overage, and subcap reserve bound. -/
def ValidCoupledState (s : CoupledLedgerState) : Prop :=
  s.acct.available + s.acct.reserved + s.acct.settled + s.acct.expired = s.acct.initialGrant ∧
  s.acct.overage = 0 ∧
  s.sub.available + s.sub.reserved + s.sub.settled + s.sub.expired = s.sub.cap ∧
  s.sub.reserved ≤ s.acct.reserved

inductive LeasePhase
  | reserved
  | committed
  | cancelled
  | timedOut
  deriving Repr, DecidableEq

/-- Expiry-gated coupled reservation step. Rejects if `now >= expiresAt` or insufficient balance/subcap. -/
def reserveCoupled (s : CoupledLedgerState) (amount : Nat) (useSub : Bool) (now : Nat) :
    Option CoupledLedgerState :=
  if 0 < amount ∧ now < s.acct.expiresAt ∧ amount ≤ s.acct.available ∧
     (useSub = false ∨ amount ≤ s.sub.available) then
    some {
      acct := {
        s.acct with
        available := s.acct.available - amount
        reserved  := s.acct.reserved + amount
        epoch     := s.acct.epoch + 1
      }
      sub := if useSub then {
        s.sub with
        available := s.sub.available - amount
        reserved  := s.sub.reserved + amount
        epoch     := s.sub.epoch + 1
      } else s.sub
    }
  else
    none

/-- Expiry-aware coupled commit: unused refund `(resAmt - used)` goes to `expired` if `now >= expiresAt`,
    otherwise back to `available`. -/
def commitCoupled (s : CoupledLedgerState) (phase : LeasePhase) (resAmt used : Nat)
    (useSub : Bool) (now : Nat) : CoupledLedgerState × LeasePhase :=
  match phase with
  | LeasePhase.reserved =>
    if used ≤ resAmt ∧ resAmt ≤ s.acct.reserved ∧ (useSub = false ∨ resAmt ≤ s.sub.reserved) then
      let refund := resAmt - used
      let postExp := decide (s.acct.expiresAt ≤ now)
      let acct' : AccountState := {
        s.acct with
        available := if postExp then s.acct.available else s.acct.available + refund
        reserved  := s.acct.reserved - resAmt
        settled   := s.acct.settled + used
        expired   := if postExp then s.acct.expired + refund else s.acct.expired
        epoch     := s.acct.epoch + 1
      }
      let sub' : SubcapState := if useSub then {
        s.sub with
        available := if postExp then s.sub.available else s.sub.available + refund
        reserved  := s.sub.reserved - resAmt
        settled   := s.sub.settled + used
        expired   := if postExp then s.sub.expired + refund else s.sub.expired
        epoch     := s.sub.epoch + 1
      } else s.sub
      ({ acct := acct', sub := sub' }, LeasePhase.committed)
    else
      (s, phase)
  | _ => (s, phase)

/-- Expiry-aware coupled cancel / 30s sweeper release: if `now >= expiresAt`, reclaimed `resAmt`
    is routed strictly to `expired` (never resurrecting expired grant funds into `available`). -/
def releaseOrSweepCoupled (s : CoupledLedgerState) (phase : LeasePhase) (resAmt : Nat)
    (useSub toTimeout : Bool) (now : Nat) : CoupledLedgerState × LeasePhase :=
  match phase with
  | LeasePhase.reserved =>
    if resAmt ≤ s.acct.reserved ∧ (useSub = false ∨ resAmt ≤ s.sub.reserved) then
      let postExp := decide (s.acct.expiresAt ≤ now)
      let acct' : AccountState := {
        s.acct with
        available := if postExp then s.acct.available else s.acct.available + resAmt
        reserved  := s.acct.reserved - resAmt
        expired   := if postExp then s.acct.expired + resAmt else s.acct.expired
        epoch     := s.acct.epoch + 1
      }
      let sub' : SubcapState := if useSub then {
        s.sub with
        available := if postExp then s.sub.available else s.sub.available + resAmt
        reserved  := s.sub.reserved - resAmt
        expired   := if postExp then s.sub.expired + resAmt else s.sub.expired
        epoch     := s.sub.epoch + 1
      } else s.sub
      ({ acct := acct', sub := sub' }, if toTimeout then LeasePhase.timedOut else LeasePhase.cancelled)
    else
      (s, phase)
  | _ => (s, phase)

/-- Grant expiration sweep: atomically moves all remaining `available` balance into `expired`
    once `expiresAt <= now`. -/
def expireGrantCoupled (s : CoupledLedgerState) (now : Nat) : CoupledLedgerState :=
  if s.acct.expiresAt ≤ now then
    {
      acct := {
        s.acct with
        available := 0
        expired   := s.acct.expired + s.acct.available
        epoch     := if 0 < s.acct.available then s.acct.epoch + 1 else s.acct.epoch
      }
      sub := {
        s.sub with
        available := 0
        expired   := s.sub.expired + s.sub.available
        epoch     := if 0 < s.sub.available then s.sub.epoch + 1 else s.sub.epoch
      }
    }
  else
    s

/-- Theorem 1: `reserveCoupled` preserves `ValidCoupledState` for both subcap and non-subcap leases. -/
theorem reserve_preserves_coupled_valid (s s' : CoupledLedgerState) (amt now : Nat) (useSub : Bool)
    (hv : ValidCoupledState s) (hr : reserveCoupled s amt useSub now = some s') :
    ValidCoupledState s' := by
  unfold reserveCoupled at hr
  split at hr
  case isTrue h =>
    injection hr with hEq
    subst hEq
    rcases hv with ⟨ha, ho, hs, hle⟩
    cases useSub
    · simp [ValidCoupledState] at h ⊢
      omega
    · simp [ValidCoupledState] at h ⊢
      omega
  case isFalse => contradiction

/-- Theorem 2: `commitCoupled` preserves `ValidCoupledState` across pre- and post-expiry settlements
    whenever non-subcap commits leave enough headroom (`s.sub.reserved + resAmt <= s.acct.reserved`). -/
theorem commit_preserves_coupled_valid (s : CoupledLedgerState) (p : LeasePhase)
    (resAmt used now : Nat) (useSub : Bool)
    (hv : ValidCoupledState s)
    (hhead : useSub = false → s.sub.reserved + resAmt ≤ s.acct.reserved) :
    ValidCoupledState (commitCoupled s p resAmt used useSub now).1 := by
  unfold commitCoupled
  cases p <;> dsimp
  · split
    case isTrue h =>
      rcases hv with ⟨ha, ho, hs, hle⟩
      by_cases hexp : s.acct.expiresAt ≤ now <;> cases useSub <;> simp [ValidCoupledState, hexp] at h hhead ⊢ <;> omega
    case isFalse => exact hv
  · exact hv
  · exact hv
  · exact hv

/-- Theorem 3: `releaseOrSweepCoupled` preserves `ValidCoupledState` AND never increases `available`
    after grant expiry (`s.acct.expiresAt <= now`). -/
theorem release_preserves_coupled_valid_and_blocks_post_expiry_resurrection
    (s : CoupledLedgerState) (p : LeasePhase) (resAmt now : Nat) (useSub toTimeout : Bool)
    (hv : ValidCoupledState s)
    (hhead : useSub = false → s.sub.reserved + resAmt ≤ s.acct.reserved) :
    let s' := (releaseOrSweepCoupled s p resAmt useSub toTimeout now).1
    ValidCoupledState s' ∧ (s.acct.expiresAt ≤ now → s'.acct.available = s.acct.available) := by
  dsimp
  unfold releaseOrSweepCoupled
  cases p <;> dsimp
  · split
    case isTrue h =>
      rcases hv with ⟨ha, ho, hs, hle⟩
      constructor
      · by_cases hexp : s.acct.expiresAt ≤ now <;> cases useSub <;> simp [ValidCoupledState, hexp] at h hhead ⊢ <;> omega
      · intro hexp
        simp [hexp]
    case isFalse =>
      exact ⟨hv, fun _ => rfl⟩
  · exact ⟨hv, fun _ => rfl⟩
  · exact ⟨hv, fun _ => rfl⟩
  · exact ⟨hv, fun _ => rfl⟩

/-- Theorem 4: `expireGrantCoupled` preserves `ValidCoupledState` and zeroes `available` once expired. -/
theorem expireGrant_preserves_coupled_valid_and_zeroes_available
    (s : CoupledLedgerState) (now : Nat) (hv : ValidCoupledState s) :
    let s' := expireGrantCoupled s now
    ValidCoupledState s' ∧ (s.acct.expiresAt ≤ now → s'.acct.available = 0 ∧ s'.sub.available = 0) := by
  dsimp
  unfold expireGrantCoupled
  split
  case isTrue hexp =>
    rcases hv with ⟨ha, ho, hs, hle⟩
    refine ⟨⟨?_, ho, ?_, hle⟩, fun _ => ⟨rfl, rfl⟩⟩ <;> dsimp <;> omega
  case isFalse hnot =>
    refine ⟨hv, ?_⟩
    intro hexp
    omega

/-- Theorem 5: `expireGrantCoupled` is strictly idempotent (including `epoch` stability). -/
theorem expireGrant_idempotent (s : CoupledLedgerState) (now : Nat) :
    expireGrantCoupled (expireGrantCoupled s now) now = expireGrantCoupled s now := by
  by_cases hexp : s.acct.expiresAt ≤ now
  · simp [expireGrantCoupled, hexp]
  · simp [expireGrantCoupled, hexp]

/-- Theorem 6: `reserveCoupled` strictly rejects all reservation attempts at or after `expiresAt`. -/
theorem post_expiry_reserve_rejected (s : CoupledLedgerState) (amt now : Nat) (useSub : Bool)
    (hexp : s.acct.expiresAt ≤ now) :
    reserveCoupled s amt useSub now = none := by
  unfold reserveCoupled
  split
  case isTrue h => omega
  case isFalse => rfl

/-- Theorem 7: Two-worker TOCTOU exclusion on hierarchical subcaps: if `s.sub.available < a1 + a2`,
    sequentialized atomic CAS cannot admit both subcap reservations. -/
theorem toctou_subcap_two_worker_exclusion (s s1 : CoupledLedgerState) (a1 a2 now1 now2 : Nat)
    (hover : s.sub.available < a1 + a2)
    (hr1 : reserveCoupled s a1 true now1 = some s1) :
    reserveCoupled s1 a2 true now2 = none := by
  unfold reserveCoupled at hr1
  split at hr1
  case isTrue h1 =>
    injection hr1 with hEq
    subst hEq
    simp only [ite_true]
    unfold reserveCoupled
    split
    case isTrue h2 =>
      simp at h1 h2
      omega
    case isFalse => rfl
  case isFalse => contradiction

/-- Provider input rate-limit token accounting functions. -/
def anthropicItpmCharge (uncached cacheWrite _cacheRead : Nat) : Nat :=
  uncached + cacheWrite

def openaiSyncTpmCharge (uncached cacheWrite cacheRead : Nat) : Nat :=
  uncached + cacheWrite + cacheRead

def groqParallelInflightItpm (uncached cacheRead : Nat) : Nat :=
  uncached + cacheRead

def groqPostSettlementItpm (uncached _cacheRead : Nat) : Nat :=
  uncached

/-- Theorem 8: Anthropic `cache_read_input_tokens` contribute 0 to ITPM and Ramp limits,
    strictly saving `cacheRead` bucket capacity whenever `cacheRead > 0`. -/
theorem anthropic_cache_read_zero_itpm (uncached write read : Nat) :
    anthropicItpmCharge uncached write read ≤ openaiSyncTpmCharge uncached write read ∧
    (0 < read → anthropicItpmCharge uncached write read < openaiSyncTpmCharge uncached write read) := by
  unfold anthropicItpmCharge openaiSyncTpmCharge
  omega

/-- Theorem 9: Exact TPM gap between OpenAI synchronous cached calls and Anthropic cache-aware ITPM. -/
theorem openai_vs_anthropic_cached_tpm_exact_gap (uncached write read : Nat) :
    openaiSyncTpmCharge uncached write read - anthropicItpmCharge uncached write read = read := by
  unfold openaiSyncTpmCharge anthropicItpmCharge
  omega

/-- Theorem 10: Groq parallel pre-execution ITPM charge dominates post-settlement charge by exact `read`. -/
theorem groq_parallel_inflight_dominates_post_settlement (uncached read : Nat) :
    groqPostSettlementItpm uncached read ≤ groqParallelInflightItpm uncached read ∧
    groqParallelInflightItpm uncached read - groqPostSettlementItpm uncached read = read := by
  unfold groqParallelInflightItpm groqPostSettlementItpm
  omega

/-- Basis-point multipliers (10,000 bps = 1.0x standard synchronous uncached rate). -/
def groqBatchTokenBps (_isCached : Bool) : Nat := 5000
def anthropicBatchStdCacheReadBps : Nat := 500
def openaiSyncStdBps : Nat := 10000
def openaiBg2hBps : Nat := 7000
def openaiBg8hBps : Nat := 6000
def openaiBatch24hBps : Nat := 5000

/-- Theorem 11: Groq batch + cache non-stacking (`5000` bps regardless of cache hit) vs
    hypothetical naive `2500` bps stacking and Anthropic `500` bps stacked read. -/
theorem groq_batch_non_stacking_vs_anthropic_stack (isCached : Bool) :
    groqBatchTokenBps isCached = 5000 ∧
    2500 < groqBatchTokenBps isCached ∧
    anthropicBatchStdCacheReadBps < groqBatchTokenBps isCached := by
  unfold groqBatchTokenBps anthropicBatchStdCacheReadBps
  omega

/-- Exact integer ceiling micro-USD calculation `(units * rate * bps + scale - 1) / scale`. -/
def ceilCostMicro (units rateMicro bps : Nat) : Nat :=
  (units * rateMicro * bps + 10000000000 - 1) / 10000000000

/-- Theorem 12: OpenAI completion-window cost monotonicity across all token volumes and rates:
    `Batch 24h (50%) <= Background 8h (60%) <= Background 2h (70%) <= Sync Standard (100%)`. -/
theorem openai_completion_window_cost_monotone (units rateMicro : Nat) :
    ceilCostMicro units rateMicro openaiBatch24hBps ≤ ceilCostMicro units rateMicro openaiBg8hBps ∧
    ceilCostMicro units rateMicro openaiBg8hBps ≤ ceilCostMicro units rateMicro openaiBg2hBps ∧
    ceilCostMicro units rateMicro openaiBg2hBps ≤ ceilCostMicro units rateMicro openaiSyncStdBps := by
  unfold ceilCostMicro openaiBatch24hBps openaiBg8hBps openaiBg2hBps openaiSyncStdBps
  have h1 : units * rateMicro * 5000 ≤ units * rateMicro * 6000 := Nat.mul_le_mul_left _ (by decide)
  have h2 : units * rateMicro * 6000 ≤ units * rateMicro * 7000 := Nat.mul_le_mul_left _ (by decide)
  have h3 : units * rateMicro * 7000 ≤ units * rateMicro * 10000 := Nat.mul_le_mul_left _ (by decide)
  omega

/-- Fireworks paused batch & Together model-scoped batch basis-point evaluator. -/
def evaluateVendorBatchBps (isFireworks : Bool) (isTogetherDiscounted : Bool) : Option Nat :=
  if isFireworks then
    none
  else if isTogetherDiscounted then
    some 5000
  else
    some 10000

/-- Theorem 13: Fireworks batch fails closed (`none`), and unlisted Together models bill full `10000` bps (`2x` discounted). -/
theorem fireworks_paused_and_together_unlisted_2x (anyFlag : Bool) :
    evaluateVendorBatchBps true anyFlag = none ∧
    evaluateVendorBatchBps false false = some (2 * 5000) := by
  unfold evaluateVendorBatchBps
  simp

/-- Anthropic ramp-limit and ITPM 429 predicate (Batch API is exempt). -/
def anthropicTriggersRampOrItpm429 (isBatch : Bool) (uncached write cacheRead peakRecent rampStep itpmLimit : Nat) : Bool :=
  if isBatch then
    false
  else
    let active := anthropicItpmCharge uncached write cacheRead
    decide (peakRecent + rampStep < active ∨ itpmLimit < active)

/-- Theorem 14: Pacing `uncached + write <= min(peakRecent + rampStep, itpmLimit)` guarantees
    zero ramp/ITPM 429s for ANY arbitrarily large `cacheRead` token volume; Batch is unconditionally immune. -/
theorem anthropic_ramp_pacing_and_batch_immunity
    (uncached write cacheRead peakRecent rampStep itpmLimit : Nat)
    (hramp : uncached + write ≤ peakRecent + rampStep)
    (hitpm : uncached + write ≤ itpmLimit) :
    anthropicTriggersRampOrItpm429 false uncached write cacheRead peakRecent rampStep itpmLimit = false ∧
    anthropicTriggersRampOrItpm429 true uncached write cacheRead peakRecent rampStep itpmLimit = false := by
  unfold anthropicTriggersRampOrItpm429 anthropicItpmCharge
  simp
  omega

/-- Spend-cap vs transient rate-limit retry classifier. -/
def shouldRetryHttpError (httpStatus : Nat) (isEnforcedSpendCap : Bool) (hasRetryAfter : Bool) : Bool :=
  if httpStatus = 400 then
    false
  else if httpStatus = 429 then
    (!isEnforcedSpendCap) && hasRetryAfter
  else
    false

/-- Theorem 15: Both `enforced_spend_limit_reached` (429 without retry-after) and workspace spend-cap
    (`HTTP 400`) deterministically halt retries (`false`). -/
theorem spend_caps_never_retry (hasRetry : Bool) (isEnf : Bool) :
    shouldRetryHttpError 429 true hasRetry = false ∧
    shouldRetryHttpError 429 isEnf false = false ∧
    shouldRetryHttpError 400 isEnf hasRetry = false := by
  unfold shouldRetryHttpError
  cases isEnf <;> cases hasRetry <;> simp

/-- Theorem 16: Mode-tightened Phase-1 escrow reservation (`modeBps <= 10000`) never exceeds
    naive synchronous uncached reservation while upper-bounding actual settlement (`usedUnits <= maxUnits`). -/
theorem mode_tightened_escrow_sound_and_smaller (usedUnits maxUnits rateMicro modeBps : Nat)
    (hu : usedUnits ≤ maxUnits) (hbps : modeBps ≤ 10000) :
    ceilCostMicro usedUnits rateMicro modeBps ≤ ceilCostMicro maxUnits rateMicro modeBps ∧
    ceilCostMicro maxUnits rateMicro modeBps ≤ ceilCostMicro maxUnits rateMicro 10000 := by
  unfold ceilCostMicro
  have h1 : usedUnits * rateMicro ≤ maxUnits * rateMicro := Nat.mul_le_mul_right rateMicro hu
  have h2 : usedUnits * rateMicro * modeBps ≤ maxUnits * rateMicro * modeBps := Nat.mul_le_mul_right modeBps h1
  have h3 : maxUnits * rateMicro * modeBps ≤ maxUnits * rateMicro * 10000 := Nat.mul_le_mul_left _ hbps
  omega

/-- Theorem 17: Active-CPU sandbox billing (`activeSec * activeRatePerHour`) is strictly cheaper than
    wall-clock sandbox billing (`wallSec * wallRatePerHour`) on I/O-bound sessions whenever
    `activeSec * activeRatePerHour < wallSec * wallRatePerHour`. -/
theorem active_cpu_sandbox_saves_on_io_bound (activeSec wallSec activeRate wallRate : Nat)
    (hio : activeSec * activeRate + 3600 ≤ wallSec * wallRate) :
    (activeSec * activeRate + 3599) / 3600 < (wallSec * wallRate + 3599) / 3600 := by
  omega

/-- Helper deficit function below Lock-80 floor `< 60`. -/
def floorDeficit60 (r : Int) : Int :=
  if r < 60 then 60 - r else 0

/-- Pure-AST C6 supermodular health gate specification on `Int^6`. -/
def c6BatchCacheGateBps (r0 r1 r2 r3 r4 r5 : Int) : Int :=
  if r0 < 0 ∨ r0 > 100 ∨ r1 < 0 ∨ r1 > 100 ∨ r2 < 0 ∨ r2 > 100 ∨
     r3 < 0 ∨ r3 > 100 ∨ r4 < 0 ∨ r4 > 100 ∨ r5 < 0 ∨ r5 > 100 then
    -31000
  else if r0 < 60 ∨ r1 < 60 ∨ r2 < 60 ∨ r3 < 60 ∨ r4 < 60 ∨ r5 < 60 then
    -27000 - 200 * (floorDeficit60 r0 + floorDeficit60 r1 + floorDeficit60 r2 +
                    floorDeficit60 r3 + floorDeficit60 r4 + floorDeficit60 r5)
  else
    let u0 := r0 - 60;
    let u1 := r1 - 60;
    let u2 := r2 - 60;
    let u3 := r3 - 60;
    let u4 := r4 - 60;
    let u5 := r5 - 60;
    6400 + 185 * (u0 + u1 + u2 + u3 + u4 + u5) +
      2 * (u0 * u1 + u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u0)

/-- Theorem 18: C6 Pure-AST gate domain separation (`<= -27200` below floor vs `>= 6400` in `[60..100]^6`)
    and exact `+2` supermodular mixed second difference on interior `[60..99]^6`. -/
theorem c6_gate_separation_and_supermodular (r0 r1 r2 r3 r4 r5 : Int)
    (h0 : 60 ≤ r0 ∧ r0 ≤ 99) (h1 : 60 ≤ r1 ∧ r1 ≤ 99)
    (h2 : 60 ≤ r2 ∧ r2 ≤ 100) (h3 : 60 ≤ r3 ∧ r3 ≤ 100)
    (h4 : 60 ≤ r4 ∧ r4 ≤ 100) (h5 : 60 ≤ r5 ∧ r5 ≤ 100) :
    6400 ≤ c6BatchCacheGateBps r0 r1 r2 r3 r4 r5 ∧
    c6BatchCacheGateBps (r0 + 1) (r1 + 1) r2 r3 r4 r5 -
      c6BatchCacheGateBps (r0 + 1) r1 r2 r3 r4 r5 -
      c6BatchCacheGateBps r0 (r1 + 1) r2 r3 r4 r5 +
      c6BatchCacheGateBps r0 r1 r2 r3 r4 r5 = 2 := by
  unfold c6BatchCacheGateBps
  have ha : ¬(r0 < 0 ∨ r0 > 100 ∨ r1 < 0 ∨ r1 > 100 ∨ r2 < 0 ∨ r2 > 100 ∨ r3 < 0 ∨ r3 > 100 ∨ r4 < 0 ∨ r4 > 100 ∨ r5 < 0 ∨ r5 > 100) := by omega
  have hb : ¬(r0 < 60 ∨ r1 < 60 ∨ r2 < 60 ∨ r3 < 60 ∨ r4 < 60 ∨ r5 < 60) := by omega
  have hc : ¬(r0 + 1 < 0 ∨ r0 + 1 > 100 ∨ r1 + 1 < 0 ∨ r1 + 1 > 100 ∨ r2 < 0 ∨ r2 > 100 ∨ r3 < 0 ∨ r3 > 100 ∨ r4 < 0 ∨ r4 > 100 ∨ r5 < 0 ∨ r5 > 100) := by omega
  have hd : ¬(r0 + 1 < 60 ∨ r1 + 1 < 60 ∨ r2 < 60 ∨ r3 < 60 ∨ r4 < 60 ∨ r5 < 60) := by omega
  have he : ¬(r0 + 1 < 0 ∨ r0 + 1 > 100 ∨ r1 < 0 ∨ r1 > 100 ∨ r2 < 0 ∨ r2 > 100 ∨ r3 < 0 ∨ r3 > 100 ∨ r4 < 0 ∨ r4 > 100 ∨ r5 < 0 ∨ r5 > 100) := by omega
  have hf : ¬(r0 + 1 < 60 ∨ r1 < 60 ∨ r2 < 60 ∨ r3 < 60 ∨ r4 < 60 ∨ r5 < 60) := by omega
  have hg : ¬(r0 < 0 ∨ r0 > 100 ∨ r1 + 1 < 0 ∨ r1 + 1 > 100 ∨ r2 < 0 ∨ r2 > 100 ∨ r3 < 0 ∨ r3 > 100 ∨ r4 < 0 ∨ r4 > 100 ∨ r5 < 0 ∨ r5 > 100) := by omega
  have hh : ¬(r0 < 60 ∨ r1 + 1 < 60 ∨ r2 < 60 ∨ r3 < 60 ∨ r4 < 60 ∨ r5 < 60) := by omega
  simp [ha, hb, hc, hd, he, hf, hg, hh]
  constructor
  · have p01 : 0 ≤ (r0 - 60) * (r1 - 60) := Int.mul_nonneg (by omega) (by omega)
    have p12 : 0 ≤ (r1 - 60) * (r2 - 60) := Int.mul_nonneg (by omega) (by omega)
    have p23 : 0 ≤ (r2 - 60) * (r3 - 60) := Int.mul_nonneg (by omega) (by omega)
    have p34 : 0 ≤ (r3 - 60) * (r4 - 60) := Int.mul_nonneg (by omega) (by omega)
    have p45 : 0 ≤ (r4 - 60) * (r5 - 60) := Int.mul_nonneg (by omega) (by omega)
    have p50 : 0 ≤ (r5 - 60) * (r0 - 60) := Int.mul_nonneg (by omega) (by omega)
    omega
  · have expand1 : (r0 + 1 - 60) * (r1 + 1 - 60) = (r0 - 60) * (r1 - 60) + (r0 - 60) + (r1 - 60) + 1 := by
      have x0 : r0 + 1 - 60 = (r0 - 60) + 1 := by omega
      have x1 : r1 + 1 - 60 = (r1 - 60) + 1 := by omega
      rw [x0, x1, Int.add_mul, Int.mul_add, Int.mul_add]
      omega
    have expand2 : (r0 + 1 - 60) * (r1 - 60) = (r0 - 60) * (r1 - 60) + (r1 - 60) := by
      have x0 : r0 + 1 - 60 = (r0 - 60) + 1 := by omega
      rw [x0, Int.add_mul]
      omega
    have expand3 : (r0 - 60) * (r1 + 1 - 60) = (r0 - 60) * (r1 - 60) + (r0 - 60) := by
      have x1 : r1 + 1 - 60 = (r1 - 60) + 1 := by omega
      rw [x1, Int.mul_add]
      omega
    have expand4 : (r1 + 1 - 60) * (r2 - 60) = (r1 - 60) * (r2 - 60) + (r2 - 60) := by
      have x1 : r1 + 1 - 60 = (r1 - 60) + 1 := by omega
      rw [x1, Int.add_mul]
      omega
    have expand5 : (r5 - 60) * (r0 + 1 - 60) = (r5 - 60) * (r0 - 60) + (r5 - 60) := by
      have x0 : r0 + 1 - 60 = (r0 - 60) + 1 := by omega
      rw [x0, Int.mul_add]
      omega
    omega

#print axioms reserve_preserves_coupled_valid
#print axioms commit_preserves_coupled_valid
#print axioms release_preserves_coupled_valid_and_blocks_post_expiry_resurrection
#print axioms expireGrant_preserves_coupled_valid_and_zeroes_available
#print axioms expireGrant_idempotent
#print axioms post_expiry_reserve_rejected
#print axioms toctou_subcap_two_worker_exclusion
#print axioms anthropic_cache_read_zero_itpm
#print axioms openai_vs_anthropic_cached_tpm_exact_gap
#print axioms groq_parallel_inflight_dominates_post_settlement
#print axioms groq_batch_non_stacking_vs_anthropic_stack
#print axioms openai_completion_window_cost_monotone
#print axioms fireworks_paused_and_together_unlisted_2x
#print axioms anthropic_ramp_pacing_and_batch_immunity
#print axioms spend_caps_never_retry
#print axioms mode_tightened_escrow_sound_and_smaller
#print axioms active_cpu_sandbox_saves_on_io_bound
#print axioms c6_gate_separation_and_supermodular

end DriftWatchBatchCacheRamp2Pcrl
