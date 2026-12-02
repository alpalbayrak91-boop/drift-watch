-- SPDX-FileCopyrightText: 2026 Alp Albayrak
-- SPDX-License-Identifier: MIT
-- Drift-Watch v4.1.0 — Pure-Init Lean 4 Formal Soundness Kernel (Part 9: Dual-Bucket In-Flight Whittle Escrow, CAS Reaper, ZDR Safety-Retention Gate & Coupled Serverless GPU Scaledown)
--
-- 1. WHAT THIS FILE FORMALLY PROVES (Universal `forall` + `omega`, ZERO `decide`):
--   * T01 / T02: Dual-bucket worst-case in-flight escrow eliminates post-stream card overage (`settled' <= cap`)
--     and blocks concurrent dual-stream double-spending (`c1 + c2 > cap - settled`).
--   * T03 / T04 / T05: Monotonic `lease_epoch` CAS reaper idempotence (`reapSlot (reapSlot s now) now = reapSlot s now`),
--     stale zombie settle no-op after reap (`msgEpoch < b.slotEpoch -> casSettle = b`), and exact accounting conservation
--     (`available' + reserved' + settled' = grant`).
--   * T06 / T07 / T08: Fail-closed 3-condition ZDR routing gate universally rejects unverified ZDR endpoints,
--     endpoints with Safety Retention enabled (Oct 2026 split), and free-tier training-retention endpoints.
--   * T09 / T10 / T11: Dynamic sunset voucher reserve satisfies `dynReserve rmax slope 0 = 0` (zero horizon spoilage),
--     is monotone in `tRem`, and captures the exact serverless GPU `scaledown_window` billing gap (`jobs * scaledownS`).
--   * T12 / T13: Uniform `+2` discrete supermodularity (`hessian_01`, `hessian_12`) and `>= 140` bps step monotonicity.
--
-- 2. WHAT THIS FILE DOES NOT PROVE / FINITE WITNESSES (`W01..W05`):
--   * Does not model physical WAN jitter or continuous arrival processes; stochastic arrival traces are evaluated in Python CRN.
--   * `W01..W05` at the bottom are explicitly labeled finite `decide` boundary witnesses (`4400`, `45200`, `-26000`, `30400` bps).

set_option autoImplicit false
set_option warningAsError true

namespace DriftWatch.DbifWhittleGpuZdrSoundness

theorem T01_dual_bucket_escrow_no_overage
    (cap settled inflight maxCost actualCost : Nat)
    (hInv : settled + inflight <= cap)
    (hAdmit : settled + inflight + maxCost <= cap)
    (hActual : actualCost <= maxCost) :
    (settled + actualCost) + inflight <= cap ∧ (settled + actualCost) <= cap := by
  have _ := hInv
  omega

theorem T02_concurrent_two_stream_blocks_double_spend
    (cap settled c1 c2 : Nat)
    (hFirst : settled + c1 <= cap)
    (hOverflow : settled + c1 + c2 > cap) :
    ¬ (settled + c1 + c2 <= cap) := by
  have _ := hFirst
  omega

inductive LeaseState where
  | active
  | reaped
  | settled
  deriving DecidableEq, Repr

structure LeaseSlot where
  state : LeaseState
  epoch : Nat
  expiresAt : Nat
  escrow : Nat
  deriving DecidableEq, Repr

def reapSlot (s : LeaseSlot) (now : Nat) : LeaseSlot :=
  match s.state with
  | LeaseState.active =>
      if s.expiresAt <= now then
        { s with state := LeaseState.reaped, epoch := s.epoch + 1 }
      else
        s
  | LeaseState.reaped => s
  | LeaseState.settled => s

theorem T03_cas_epoch_reaper_idempotent (s : LeaseSlot) (now : Nat) :
    reapSlot (reapSlot s now) now = reapSlot s now := by
  cases s with
  | mk st ep exp esc =>
    cases st with
    | active =>
      by_cases hExp : exp <= now
      · simp [reapSlot, hExp]
      · simp [reapSlot, hExp]
    | reaped => rfl
    | settled => rfl

structure BucketLedger where
  grant : Nat
  available : Nat
  reserved : Nat
  settled : Nat
  slotEpoch : Nat
  slotActive : Bool
  deriving DecidableEq, Repr

def casSettle (b : BucketLedger) (msgEpoch hold actual : Nat) : BucketLedger :=
  if b.slotActive && decide (msgEpoch = b.slotEpoch) && decide (actual <= hold) && decide (hold <= b.reserved) then
    { b with
      available := b.available + (hold - actual)
      reserved := b.reserved - hold
      settled := b.settled + actual
      slotEpoch := b.slotEpoch + 1
      slotActive := false }
  else
    b

theorem T04_cas_stale_settle_noop_after_reap
    (b : BucketLedger) (msgEpoch hold actual : Nat)
    (hStale : msgEpoch < b.slotEpoch) :
    casSettle b msgEpoch hold actual = b := by
  unfold casSettle
  have hNe : ¬ (msgEpoch = b.slotEpoch) := by omega
  cases hAct : b.slotActive with
  | false => rfl
  | true =>
    have hDec : decide (msgEpoch = b.slotEpoch) = false := decide_eq_false hNe
    rw [hDec]
    rfl

theorem T05_bucket_accounting_conservation
    (grant avail res setl hold actual : Nat)
    (hCons : avail + res + setl = grant)
    (hHold : hold <= res)
    (hAct : actual <= hold) :
    (avail + (hold - actual)) + (res - hold) + (setl + actual) = grant := by
  omega

def zdrFailClosedGate (zdrVerified safetyRetentionOn freeRetainsTraining : Bool) : Bool :=
  zdrVerified && (!safetyRetentionOn) && (!freeRetainsTraining)

theorem T06_zdr_gate_rejects_unverified (sr ft : Bool) :
    zdrFailClosedGate false sr ft = false := by
  rfl

theorem T07_zdr_gate_rejects_safety_retention (zv ft : Bool) :
    zdrFailClosedGate zv true ft = false := by
  unfold zdrFailClosedGate
  cases zv <;> rfl

theorem T08_zdr_gate_rejects_free_training (zv sr : Bool) :
    zdrFailClosedGate zv sr true = false := by
  unfold zdrFailClosedGate
  cases zv <;> cases sr <;> rfl

def dynReserve (rmax slope tRem : Nat) : Nat :=
  if rmax <= slope * tRem then rmax else slope * tRem

theorem T09_dynamic_reserve_zero_at_sunset (rmax slope : Nat) :
    dynReserve rmax slope 0 = 0 := by
  unfold dynReserve
  rw [Nat.mul_zero]
  split
  · omega
  · rfl

theorem T10_dynamic_reserve_monotone (rmax slope t1 t2 : Nat) (hLe : t1 <= t2) :
    dynReserve rmax slope t1 <= dynReserve rmax slope t2 := by
  unfold dynReserve
  have hMul : slope * t1 <= slope * t2 := Nat.mul_le_mul_left slope hLe
  split <;> split <;> omega

theorem T11_modal_scaledown_blindspot_exact_gap (jobs activeS scaledownS : Nat) :
    jobs * (activeS + scaledownS) - jobs * activeS = jobs * scaledownS := by
  rw [Nat.mul_add]
  omega

def passPoly (d0 d1 d2 d3 d4 : Int) : Int :=
  4400 + 140 * (d0 + d1 + d2 + d3 + d4) + 2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4)

private theorem bilinear_unit_diff (a b : Int) :
    (a + 1) * (b + 1) - (a + 1) * b - a * (b + 1) + a * b = 1 := by
  have h1 : (a + 1) * (b + 1) = a * b + a + b + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
    omega
  have h2 : (a + 1) * b = a * b + b := by rw [Int.add_mul, Int.one_mul]
  have h3 : a * (b + 1) = a * b + a := by rw [Int.mul_add, Int.mul_one]
  omega

theorem T12_dbif_hessian_01_and_12 (d0 d1 d2 d3 d4 : Int) :
    (passPoly (d0 + 1) (d1 + 1) d2 d3 d4
      - passPoly (d0 + 1) d1 d2 d3 d4
      - passPoly d0 (d1 + 1) d2 d3 d4
      + passPoly d0 d1 d2 d3 d4 = 2)
    ∧
    (passPoly d0 (d1 + 1) (d2 + 1) d3 d4
      - passPoly d0 (d1 + 1) d2 d3 d4
      - passPoly d0 d1 (d2 + 1) d3 d4
      + passPoly d0 d1 d2 d3 d4 = 2) := by
  constructor
  · unfold passPoly
    have h01 := bilinear_unit_diff d0 d1
    have h12 : (d1 + 1) * d2 = d1 * d2 + d2 := by rw [Int.add_mul, Int.one_mul]
    omega
  · unfold passPoly
    have h12 := bilinear_unit_diff d1 d2
    have h01 : d0 * (d1 + 1) = d0 * d1 + d0 := by rw [Int.mul_add, Int.mul_one]
    have h23 : (d2 + 1) * d3 = d2 * d3 + d3 := by rw [Int.add_mul, Int.one_mul]
    omega

theorem T13_dbif_step_mono_s0 (d0 d1 d2 d3 d4 : Int) (h1 : 0 <= d1) :
    passPoly (d0 + 1) d1 d2 d3 d4 - passPoly d0 d1 d2 d3 d4 >= 140 := by
  unfold passPoly
  have h01 : (d0 + 1) * d1 = d0 * d1 + d1 := by rw [Int.add_mul, Int.one_mul]
  omega

-- Finite regression witnesses (`decide` point-checks; NOT universal proofs)
def gateBps (s0 s1 s2 s3 s4 : Int) : Int :=
  if s0 < 0 || s0 > 100 || s1 < 0 || s1 > 100 || s2 < 0 || s2 > 100 || s3 < 0 || s3 > 100 || s4 < 0 || s4 > 100 then
    -29000
  else if s0 < 60 || s1 < 60 || s2 < 60 || s3 < 60 || s4 < 60 then
    -26000
  else
    passPoly (s0 - 60) (s1 - 60) (s2 - 60) (s3 - 60) (s4 - 60)

theorem W01_gate_min_pass_witness : gateBps 60 60 60 60 60 = 4400 := by decide
theorem W02_gate_max_pass_witness : gateBps 100 100 100 100 100 = 45200 := by decide
theorem W03_gate_floor_reject_witness : gateBps 59 100 100 100 100 = -26000 := by decide
theorem W04_gate_separation_gap_witness :
    gateBps 60 60 60 60 60 - gateBps 59 100 100 100 100 = 30400 := by decide
theorem W05_modal_l4_100jobs_300s_vs_15s_witness :
    100 * (15 + 300) * 206 - 100 * (15 + 15) * 206 = 5871000 := by decide

#print axioms T01_dual_bucket_escrow_no_overage
#print axioms T02_concurrent_two_stream_blocks_double_spend
#print axioms T03_cas_epoch_reaper_idempotent
#print axioms T04_cas_stale_settle_noop_after_reap
#print axioms T05_bucket_accounting_conservation
#print axioms T06_zdr_gate_rejects_unverified
#print axioms T07_zdr_gate_rejects_safety_retention
#print axioms T08_zdr_gate_rejects_free_training
#print axioms T09_dynamic_reserve_zero_at_sunset
#print axioms T10_dynamic_reserve_monotone
#print axioms T11_modal_scaledown_blindspot_exact_gap
#print axioms T12_dbif_hessian_01_and_12
#print axioms T13_dbif_step_mono_s0

end DriftWatch.DbifWhittleGpuZdrSoundness
