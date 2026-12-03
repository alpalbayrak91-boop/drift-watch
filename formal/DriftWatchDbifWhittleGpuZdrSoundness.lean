/-
SPDX-FileCopyrightText: 2026 Alp Albayrak
SPDX-License-Identifier: MIT OR Apache-2.0

File: formal/DriftWatchDbifWhittleGpuZdrSoundness.lean

WHAT THIS FILE PROVES (NE KANITLAR):
1. `escrow_admit_conserves_voucher` & `escrow_admit_blocks_when_circuit_tripped`:
   Phase-1 escrow admission preserves total backed voucher balance
   (`available + escrowed + settled`), enforces `reserveFloor <= available'`, and
   fails closed (`none`) whenever `circuitTripped = true`.
2. `escrow_settle_conserves_total_voucher` & `escrow_overrun_trips_circuit_and_accounts_excess`:
   Phase-2 settlement strictly conserves backed voucher accounting across both bounded
   settlement (`actualCost <= escrowAmt`) and upstream cold-boot/token overruns
   (`escrowAmt < actualCost`), tripping `circuitTripped = true` and recording exact
   `settled + unbackedOverrun` without silent clamping.
3. `causal_gpu_worst_case_bounds_realized_billed_sec` & `scaledown_reduction_monotone`:
   For all `execSec <= maxExecSec`, `coldBootSec <= maxColdBootSec`, and any future
   `interArrivalSec`, realized Modal serverless GPU billed seconds never exceed the
   lookahead-free causal bound `maxExecSec + scaledownSec + maxColdBootSec`; with zero
   cold-boot penalty, reducing `scaledownSec` monotonically reduces billed seconds.
4. `dynamic_reserve_zero_horizon_spoilage_free` & `dynamic_reserve_bounded_by_remaining_voucher`:
   At `remHorizon = 0`, dynamic voucher cliff reserve is identically `0` (zero terminal
   spoilage), and at every horizon `t >= 0` it never exceeds `remVoucher`.
5. `zdr_gate_confidential_rejects_non_zdr` & `zdr_gate_zero_headroom_or_reserve_rejects`:
   Confidential workloads on non-ZDR endpoints and exhausted token/voucher windows
   strictly receive `0` basis points (fail-closed rejection).

WHAT THIS FILE DOES NOT PROVE (NE KANITLAMAZ):
1. It does not prove live cloud provider uptime, empirical inter-arrival distributions,
   or external legal enforceability of provider terms.
2. No `sorry`, `native_decide`, `decide` finite point-checks, or `Classical.choice`
   axioms are used; all 10 theorems are universal symbolic proofs over `Nat` and `Bool`.
-/

namespace DriftWatch.DbifWhittleGpuZdr

structure EscrowState where
  available : Nat
  escrowed : Nat
  settled : Nat
  unbackedOverrun : Nat
  circuitTripped : Bool
  deriving DecidableEq, Repr

def admitEscrow (s : EscrowState) (worstCost reserveFloor : Nat) : Option EscrowState :=
  if (!s.circuitTripped) && decide (reserveFloor + worstCost ≤ s.available) then
    some
      { available := s.available - worstCost
      , escrowed := s.escrowed + worstCost
      , settled := s.settled
      , unbackedOverrun := s.unbackedOverrun
      , circuitTripped := s.circuitTripped }
  else
    none

def settleEscrow (s : EscrowState) (escrowAmt actualCost : Nat) : EscrowState :=
  if actualCost ≤ escrowAmt then
    { available := s.available + (escrowAmt - actualCost)
    , escrowed := s.escrowed - escrowAmt
    , settled := s.settled + actualCost
    , unbackedOverrun := s.unbackedOverrun
    , circuitTripped := s.circuitTripped }
  else
    let overrun := actualCost - escrowAmt
    if overrun ≤ s.available then
      { available := s.available - overrun
      , escrowed := s.escrowed - escrowAmt
      , settled := s.settled + actualCost
      , unbackedOverrun := s.unbackedOverrun
      , circuitTripped := true }
    else
      { available := 0
      , escrowed := s.escrowed - escrowAmt
      , settled := s.settled + escrowAmt + s.available
      , unbackedOverrun := s.unbackedOverrun + (overrun - s.available)
      , circuitTripped := true }

theorem escrow_admit_conserves_voucher
    (s s' : EscrowState) (worstCost reserveFloor : Nat)
    (hAdm : admitEscrow s worstCost reserveFloor = some s') :
    s'.available + s'.escrowed + s'.settled = s.available + s.escrowed + s.settled ∧
    reserveFloor ≤ s'.available ∧
    s'.circuitTripped = false := by
  unfold admitEscrow at hAdm
  split at hAdm
  · injection hAdm with hEq
    subst hEq
    rename_i hCond
    simp at hCond
    rcases hCond with ⟨hTrip, hCap⟩
    dsimp
    refine ⟨by omega, by omega, hTrip⟩
  · contradiction

theorem escrow_admit_blocks_when_circuit_tripped
    (s : EscrowState) (worstCost reserveFloor : Nat)
    (hTrip : s.circuitTripped = true) :
    admitEscrow s worstCost reserveFloor = none := by
  simp [admitEscrow, hTrip]

theorem escrow_settle_conserves_total_voucher
    (s : EscrowState) (escrowAmt actualCost : Nat)
    (hEsc : escrowAmt ≤ s.escrowed) :
    (settleEscrow s escrowAmt actualCost).available +
    (settleEscrow s escrowAmt actualCost).escrowed +
    (settleEscrow s escrowAmt actualCost).settled =
    s.available + s.escrowed + s.settled := by
  unfold settleEscrow
  split
  · simp
    omega
  · simp only []
    split
    · simp
      omega
    · simp
      omega

theorem escrow_overrun_trips_circuit_and_accounts_excess
    (s : EscrowState) (escrowAmt actualCost : Nat)
    (hOver : escrowAmt < actualCost) :
    (settleEscrow s escrowAmt actualCost).circuitTripped = true ∧
    (settleEscrow s escrowAmt actualCost).settled +
    (settleEscrow s escrowAmt actualCost).unbackedOverrun =
    s.settled + s.unbackedOverrun + actualCost := by
  unfold settleEscrow
  have hNotLe : ¬ (actualCost ≤ escrowAmt) := by omega
  simp [hNotLe]
  split
  · simp
    omega
  · simp
    omega

def realizedBilledSec (execSec interArrivalSec scaledownSec coldBootSec : Nat) : Nat :=
  execSec + (if interArrivalSec ≤ scaledownSec then interArrivalSec else scaledownSec) +
    (if scaledownSec < interArrivalSec then coldBootSec else 0)

def causalWorstBilledSec (maxExecSec scaledownSec maxColdBootSec : Nat) : Nat :=
  maxExecSec + scaledownSec + maxColdBootSec

theorem causal_gpu_worst_case_bounds_realized_billed_sec
    (execSec maxExecSec interArrivalSec scaledownSec coldBootSec maxColdBootSec : Nat)
    (hExec : execSec ≤ maxExecSec)
    (hBoot : coldBootSec ≤ maxColdBootSec) :
    realizedBilledSec execSec interArrivalSec scaledownSec coldBootSec ≤
    causalWorstBilledSec maxExecSec scaledownSec maxColdBootSec := by
  unfold realizedBilledSec causalWorstBilledSec
  split <;> split <;> omega

theorem scaledown_reduction_monotone
    (execSec interArrivalSec wSmall wLarge : Nat)
    (hWin : wSmall ≤ wLarge) :
    realizedBilledSec execSec interArrivalSec wSmall 0 ≤
    realizedBilledSec execSec interArrivalSec wLarge 0 := by
  unfold realizedBilledSec
  split <;> split <;> split <;> split <;> omega

def dynamicVoucherReserve (remVoucher remHorizon rateProds : Nat) : Nat :=
  if remVoucher = 0 || remHorizon = 0 || rateProds = 0 then
    0
  else
    let raw := (remHorizon * rateProds + 35999999999) / 36000000000
    if remVoucher ≤ raw then remVoucher else raw

theorem dynamic_reserve_zero_horizon_spoilage_free
    (remVoucher rateProds : Nat) :
    dynamicVoucherReserve remVoucher 0 rateProds = 0 := by
  simp [dynamicVoucherReserve]

theorem dynamic_reserve_bounded_by_remaining_voucher
    (remVoucher remHorizon rateProds : Nat) :
    dynamicVoucherReserve remVoucher remHorizon rateProds ≤ remVoucher := by
  unfold dynamicVoucherReserve
  split
  · omega
  · dsimp
    split <;> omega

def dbifWhittleGateBps
    (remVoucher reserveFloor grossTokens grossTpmCap : Nat)
    (strictZdr confidential : Bool) : Nat :=
  if confidential && (!strictZdr) then
    0
  else if decide (grossTpmCap ≤ grossTokens) || decide (remVoucher ≤ reserveFloor) then
    0
  else
    let headroomBps := ((grossTpmCap - grossTokens) * 10000) / grossTpmCap
    let usableVoucher := remVoucher - reserveFloor
    let rawVoucherBps := (usableVoucher * 10000) / remVoucher
    let voucherBps := if 10000 ≤ rawVoucherBps then 10000 else rawVoucherBps
    (headroomBps * 6 + voucherBps * 4) / 10

theorem zdr_gate_confidential_rejects_non_zdr
    (remVoucher reserveFloor grossTokens grossTpmCap : Nat) :
    dbifWhittleGateBps remVoucher reserveFloor grossTokens grossTpmCap false true = 0 := by
  simp [dbifWhittleGateBps]

theorem zdr_gate_zero_headroom_or_reserve_rejects
    (remVoucher reserveFloor grossTokens grossTpmCap : Nat)
    (strictZdr confidential : Bool)
    (hExh : grossTpmCap ≤ grossTokens ∨ remVoucher ≤ reserveFloor) :
    dbifWhittleGateBps remVoucher reserveFloor grossTokens grossTpmCap strictZdr confidential = 0 := by
  unfold dbifWhittleGateBps
  split
  · rfl
  · have hOr : (decide (grossTpmCap ≤ grossTokens) || decide (remVoucher ≤ reserveFloor)) = true := by
      rcases hExh with h1 | h2
      · simp [h1]
      · simp [h2]
    simp [hOr]

#print axioms escrow_admit_conserves_voucher
#print axioms escrow_admit_blocks_when_circuit_tripped
#print axioms escrow_settle_conserves_total_voucher
#print axioms escrow_overrun_trips_circuit_and_accounts_excess
#print axioms causal_gpu_worst_case_bounds_realized_billed_sec
#print axioms scaledown_reduction_monotone
#print axioms dynamic_reserve_zero_horizon_spoilage_free
#print axioms dynamic_reserve_bounded_by_remaining_voucher
#print axioms zdr_gate_confidential_rejects_non_zdr
#print axioms zdr_gate_zero_headroom_or_reserve_rejects

end DriftWatch.DbifWhittleGpuZdr
