-- SPDX-FileCopyrightText: 2026 Alp Albayrak
-- SPDX-License-Identifier: MIT
-- Drift-Watch v4.1.0 — Pure-Init Lean 4 Formal Soundness Kernel (Part 4: PCM16 Voice Escrow & TLBV Receipt Guards)
-- Zero external dependencies (Init only); verified with `lean --trust=0 -DwarningAsError=true`.

set_option autoImplicit false
set_option warningAsError true

namespace DriftWatch.VoiceEscrowSoundness

/-- Bytes per minute for 16 kHz mono 16-bit little-endian PCM (32,000 B/s * 60 s). -/
def pcmBytesPerMin : Nat := 1920000

/-- Exact integer ceiling micro-USD (uCR) billing for a transmitted PCM16 byte chunk. -/
def ceilChunkUcr (chunkBytes rateUcrPerMin : Nat) : Nat :=
  (chunkBytes * rateUcrPerMin + 1919999) / 1920000

/-- Exact integer half-up VAD active speech seconds matching ES6 `Math.max(1, Math.round(raw * vad / 100))`. -/
def exactVadActiveSec (rawSec vadPct : Nat) : Nat :=
  Nat.max 1 ((2 * (rawSec * vadPct) + 100) / 200)

/-- 80 percent local fail-closed hard-stop cap for a credit pool (`160M` for `200M`, `960M` for `1200M`). -/
def hardStop80 (poolUcr : Nat) : Nat :=
  (poolUcr * 4) / 5

/-- Credit tier enumeration for Tahta Lab / Deepgram Nova-3 voice escrow. -/
inductive VoiceCreditTier where
  | free200
  | startup1200
  deriving DecidableEq, Repr

/-- Canonical local hard-stop ceiling (in uCR) per credit tier. -/
def tierStopUcr : VoiceCreditTier → Nat
  | .free200 => 160000000
  | .startup1200 => 960000000

/-- Stateful fail-closed voice escrow ledger state. -/
structure LedgerState where
  spentUcr : Nat
  hardStopUcr : Nat
  locked : Bool
  deriving DecidableEq, Repr

/-- Single-frame fail-closed reservation step matching `reserveAndBillBytes` / `VoiceHardStopLedger.reserve_chunk`. -/
def reserveStep (st : LedgerState) (chunkBytes rateUcrPerMin : Nat) : LedgerState :=
  if st.locked then
    st
  else if st.spentUcr + ceilChunkUcr chunkBytes rateUcrPerMin > st.hardStopUcr then
    { st with locked := true }
  else
    { st with spentUcr := st.spentUcr + ceilChunkUcr chunkBytes rateUcrPerMin }

/-- Inductive multi-chunk session trace execution over an arbitrary list of PCM16 frame byte lengths. -/
def runTrace (st : LedgerState) (rateUcrPerMin : Nat) : List Nat → LedgerState
  | [] => st
  | c :: cs => runTrace (reserveStep st c rateUcrPerMin) rateUcrPerMin cs

/-- Abstract verification input model for a `TLBV-*` (`TAHTA-FSRS5-VAD-DG-RFC6962-V2`) receipt. -/
structure TlbvReceiptModel where
  tier : VoiceCreditTier
  hardStopUcr : Nat
  spentUcr : Nat
  vadDutyBps : Nat
  merkleValid : Bool
  receiptIdValid : Bool
  transcriptHashHex64 : Bool
  svgHashHex64 : Bool
  strictTypesOk : Bool
  hasForbiddenRawField : Bool
  zeroServerCost : Bool
  deriving DecidableEq, Repr

/-- Executable fail-closed `TLBV-*` verifier predicate mirroring `verify_voice_escrow_receipt`. -/
def verifyTlbvModel (r : TlbvReceiptModel) : Bool :=
  r.strictTypesOk &&
  (!r.hasForbiddenRawField) &&
  r.zeroServerCost &&
  r.merkleValid &&
  r.receiptIdValid &&
  r.transcriptHashHex64 &&
  r.svgHashHex64 &&
  (r.hardStopUcr == tierStopUcr r.tier) &&
  (r.spentUcr <= tierStopUcr r.tier) &&
  (r.vadDutyBps <= 10000)

-- ============================================================================
-- Section 1: Exact Integer Ceiling PCM16 Billing Theorems (T1..T5)
-- ============================================================================

/-- T1: Zero transmitted bytes always incur exactly 0 uCR (silent VAD = 0.0000 USD). -/
theorem ceil_pcm16_chunk_zero (rate : Nat) :
    ceilChunkUcr 0 rate = 0 := by
  simp [ceilChunkUcr]

/-- T2: Universal zero-underbilling lower bound: integer ceiling never underbills exact rational cost. -/
theorem ceil_pcm16_chunk_lower_bound (chunkBytes rate : Nat) :
    chunkBytes * rate ≤ ceilChunkUcr chunkBytes rate * 1920000 := by
  unfold ceilChunkUcr
  have hdiv := Nat.div_add_mod (chunkBytes * rate + 1919999) 1920000
  have hmod : (chunkBytes * rate + 1919999) % 1920000 < 1920000 :=
    Nat.mod_lt _ (by decide)
  generalize (chunkBytes * rate + 1919999) / 1920000 = q at *
  generalize (chunkBytes * rate + 1919999) % 1920000 = r at *
  generalize chunkBytes * rate = n at *
  have hmul : 1920000 * q = q * 1920000 := Nat.mul_comm 1920000 q
  omega

/-- T3: Universal tight upper bound: integer ceiling slack is strictly less than 1 uCR (`1920000` scaled units). -/
theorem ceil_pcm16_chunk_tight_upper_bound (chunkBytes rate : Nat) :
    ceilChunkUcr chunkBytes rate * 1920000 ≤ chunkBytes * rate + 1919999 := by
  unfold ceilChunkUcr
  have hdiv := Nat.div_add_mod (chunkBytes * rate + 1919999) 1920000
  generalize (chunkBytes * rate + 1919999) / 1920000 = q at *
  generalize (chunkBytes * rate + 1919999) % 1920000 = r at *
  generalize chunkBytes * rate = n at *
  have hmul : 1920000 * q = q * 1920000 := Nat.mul_comm 1920000 q
  omega

/-- T4: Monotonicity in transmitted PCM16 bytes: gating silent frames via VAD never increases billed uCR. -/
theorem ceil_pcm16_chunk_monotone_bytes (b1 b2 rate : Nat) (h : b1 ≤ b2) :
    ceilChunkUcr b1 rate ≤ ceilChunkUcr b2 rate := by
  unfold ceilChunkUcr
  have hmul : b1 * rate + 1919999 ≤ b2 * rate + 1919999 :=
    Nat.add_le_add_right (Nat.mul_le_mul_right rate h) 1919999
  exact Nat.div_le_div_right hmul

/-- T5: Universal subadditivity + monotonicity between chunked streaming and batch billing. -/
theorem ceil_pcm16_chunk_subadditive (b1 b2 rate : Nat) :
    ceilChunkUcr (b1 + b2) rate ≤ ceilChunkUcr b1 rate + ceilChunkUcr b2 rate ∧
    ceilChunkUcr b1 rate ≤ ceilChunkUcr (b1 + b2) rate := by
  refine ⟨?_, ceil_pcm16_chunk_monotone_bytes b1 (b1 + b2) rate (Nat.le_add_right b1 b2)⟩
  unfold ceilChunkUcr
  have hdist : (b1 + b2) * rate = b1 * rate + b2 * rate := Nat.add_mul b1 b2 rate
  rw [hdist]
  have hd12 := Nat.div_add_mod (b1 * rate + b2 * rate + 1919999) 1920000
  have hd1 := Nat.div_add_mod (b1 * rate + 1919999) 1920000
  have hm1 : (b1 * rate + 1919999) % 1920000 < 1920000 := Nat.mod_lt _ (by decide)
  have hd2 := Nat.div_add_mod (b2 * rate + 1919999) 1920000
  have hm2 : (b2 * rate + 1919999) % 1920000 < 1920000 := Nat.mod_lt _ (by decide)
  generalize (b1 * rate + b2 * rate + 1919999) / 1920000 = q12 at *
  generalize (b1 * rate + b2 * rate + 1919999) % 1920000 = r12 at *
  generalize (b1 * rate + 1919999) / 1920000 = q1 at *
  generalize (b1 * rate + 1919999) % 1920000 = r1 at *
  generalize (b2 * rate + 1919999) / 1920000 = q2 at *
  generalize (b2 * rate + 1919999) % 1920000 = r2 at *
  generalize b1 * rate = a at *
  generalize b2 * rate = b at *
  have hlt : 1920000 * q12 < 1920000 * (q1 + q2 + 1) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  have hq : q12 < q1 + q2 + 1 := Nat.lt_of_mul_lt_mul_left hlt
  omega

-- ============================================================================
-- Section 2: Stateful Hard-Stop Ledger & Inductive Zero-Overage Theorems (T6..T10)
-- ============================================================================

/-- T6: Single-step hard-stop invariance: `reserveStep` never allows `spentUcr` to exceed `hardStopUcr`. -/
theorem reserve_step_never_exceeds_hard_stop (st : LedgerState) (chunk rate : Nat)
    (hInv : st.spentUcr ≤ st.hardStopUcr) :
    (reserveStep st chunk rate).spentUcr ≤ (reserveStep st chunk rate).hardStopUcr ∧
    (reserveStep st chunk rate).hardStopUcr = st.hardStopUcr := by
  unfold reserveStep
  generalize ceilChunkUcr chunk rate = delta
  cases hL : st.locked
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hGt : st.spentUcr + delta > st.hardStopUcr
    · simp only [hGt, ↓reduceIte]
      exact ⟨hInv, trivial⟩
    · simp only [hGt, ↓reduceIte]
      exact ⟨Nat.le_of_not_lt hGt, trivial⟩
  · simp only [↓reduceIte]
    exact ⟨hInv, trivial⟩

/-- T7: Monotonicity of cumulative ledger spend across every reservation step. -/
theorem reserve_step_spent_monotone (st : LedgerState) (chunk rate : Nat) :
    st.spentUcr ≤ (reserveStep st chunk rate).spentUcr := by
  unfold reserveStep
  generalize ceilChunkUcr chunk rate = delta
  cases hL : st.locked
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hGt : st.spentUcr + delta > st.hardStopUcr
    · simp only [hGt, ↓reduceIte]
      exact Nat.le_refl _
    · simp only [hGt, ↓reduceIte]
      exact Nat.le_add_right st.spentUcr delta
  · simp only [↓reduceIte]
    exact Nat.le_refl _

/-- T8: Absorbing kill-switch lock: once `locked = true`, all subsequent chunks are rejected with 0 spend change. -/
theorem locked_ledger_absorbing (st : LedgerState) (chunk rate : Nat)
    (hLock : st.locked = true) :
    reserveStep st chunk rate = st := by
  unfold reserveStep
  simp only [hLock, ↓reduceIte]

/-- T9: Inductive universal zero-overage theorem across arbitrary multi-chunk WebSocket sessions. -/
theorem reserve_trace_zero_overage (chunks : List Nat) (st : LedgerState) (rate : Nat)
    (hInv : st.spentUcr ≤ st.hardStopUcr) :
    (runTrace st rate chunks).spentUcr ≤ st.hardStopUcr := by
  induction chunks generalizing st with
  | nil =>
    simpa [runTrace] using hInv
  | cons c cs ih =>
    simp only [runTrace]
    have hStep := reserve_step_never_exceeds_hard_stop st c rate hInv
    have hNext : (reserveStep st c rate).spentUcr ≤ (reserveStep st c rate).hardStopUcr := hStep.1
    have hCapEq : (reserveStep st c rate).hardStopUcr = st.hardStopUcr := hStep.2
    have hTail := ih (reserveStep st c rate) hNext
    rw [hCapEq] at hTail
    exact hTail

/-- T10: 80% Lock-80 buffer theorem: `hardStop80 pool` always preserves at least 20% safety buffer (`5 * stop <= 4 * pool`). -/
theorem hard_stop_80pct_leaves_20pct_buffer (pool : Nat) :
    hardStop80 pool ≤ pool ∧ 5 * hardStop80 pool ≤ 4 * pool := by
  unfold hardStop80
  have hd := Nat.div_add_mod (pool * 4) 5
  generalize (pool * 4) / 5 = q at *
  generalize (pool * 4) % 5 = r at *
  omega

-- ============================================================================
-- Section 3: Exact Integer Half-Up VAD & TLBV Receipt Guard Soundness (T11..T15)
-- ============================================================================

/-- T11: Exact integer half-up VAD active duration lies strictly in `[1, rawSec]` for all `1 <= vadPct <= 100`. -/
theorem vad_half_up_positive_and_bounded (rawSec vadPct : Nat)
    (hRaw : 1 ≤ rawSec) (hVadLo : 1 ≤ vadPct) (hVadHi : vadPct ≤ 100) :
    1 ≤ exactVadActiveSec rawSec vadPct ∧ exactVadActiveSec rawSec vadPct ≤ rawSec := by
  unfold exactVadActiveSec
  have hMul : rawSec * vadPct ≤ rawSec * 100 := Nat.mul_le_mul_left rawSec hVadHi
  have _ : 1 ≤ vadPct := hVadLo
  have hd := Nat.div_add_mod (2 * (rawSec * vadPct) + 100) 200
  generalize (2 * (rawSec * vadPct) + 100) / 200 = q at *
  generalize (2 * (rawSec * vadPct) + 100) % 200 = r at *
  generalize rawSec * vadPct = p at *
  have hlt : 200 * q < 200 * (rawSec + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hq : q < rawSec + 1 := Nat.lt_of_mul_lt_mul_left hlt
  exact ⟨Nat.le_max_left 1 q, Nat.max_le.2 ⟨hRaw, Nat.le_of_lt_succ hq⟩⟩

/-- T12: Hold-capture-refund exact micro-USD conservation identity. -/
theorem hold_capture_refund_conservation (holdUcr captureUcr : Nat) (h : captureUcr ≤ holdUcr) :
    captureUcr + (holdUcr - captureUcr) = holdUcr := by
  omega

/-- T13: Any accepted `TLBV-*` receipt strictly satisfies tier-cap binding and zero hard-stop overage. -/
theorem tlbv_guard_sound_tier_cap (r : TlbvReceiptModel)
    (hOk : verifyTlbvModel r = true) :
    r.hardStopUcr = tierStopUcr r.tier ∧ r.spentUcr ≤ r.hardStopUcr := by
  unfold verifyTlbvModel at hOk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOk
  rcases hOk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hCap⟩, hSpent⟩, _⟩
  rw [← hCap] at hSpent
  exact ⟨hCap, hSpent⟩

/-- T14: Any receipt containing a forbidden raw transcript, audio, or API token field is fail-closed rejected. -/
theorem tlbv_guard_rejects_raw_voice_or_token (r : TlbvReceiptModel)
    (hLeak : r.hasForbiddenRawField = true) :
    verifyTlbvModel r = false := by
  unfold verifyTlbvModel
  simp only [hLeak, Bool.not_true, Bool.and_false, Bool.false_and]

/-- T15: Any receipt with Python bool/NaN type spoofing or non-zero server cost is fail-closed rejected. -/
theorem tlbv_guard_rejects_type_spoof_or_server_cost (r : TlbvReceiptModel)
    (hBad : r.strictTypesOk = false ∨ r.zeroServerCost = false) :
    verifyTlbvModel r = false := by
  unfold verifyTlbvModel
  rcases hBad with hType | hCost
  · simp only [hType, Bool.false_and]
  · simp only [hCost, Bool.and_false, Bool.false_and]

#print axioms ceil_pcm16_chunk_zero
#print axioms ceil_pcm16_chunk_lower_bound
#print axioms ceil_pcm16_chunk_tight_upper_bound
#print axioms ceil_pcm16_chunk_monotone_bytes
#print axioms ceil_pcm16_chunk_subadditive
#print axioms reserve_step_never_exceeds_hard_stop
#print axioms reserve_step_spent_monotone
#print axioms locked_ledger_absorbing
#print axioms reserve_trace_zero_overage
#print axioms hard_stop_80pct_leaves_20pct_buffer
#print axioms vad_half_up_positive_and_bounded
#print axioms hold_capture_refund_conservation
#print axioms tlbv_guard_sound_tier_cap
#print axioms tlbv_guard_rejects_raw_voice_or_token
#print axioms tlbv_guard_rejects_type_spoof_or_server_cost

end DriftWatch.VoiceEscrowSoundness
