-- SPDX-FileCopyrightText: 2026 Alp Albayrak
-- SPDX-License-Identifier: MIT
/-!
# DriftWatch POMDP In-Flight Lease, Auto-Expire Settlement, RFC 9110 304 & Sovereign GPU Guard
File: `formal/DriftWatchPomdpInflightLeaseSoundness.lean`
Contract: Pure-Init Lean 4 (`--trust=0 -DwarningAsError=true`, zero `import`, zero `sorryAx`,
zero ASCII-36 currency symbols; all monetary units in USD / micro_usd).

## WHAT IS PROVED (NE KANITLAR)
This file proves 14 universal (`forall` over `Int` / `Bool`) symbolic invariants via `omega`
and `Decidable.byCases` (kernel-checked with zero `sorryAx`):
1. `t01_effective_remaining_nonneg_and_bounded`: For all `rObs >= 0`, `reservedInflight >= 0`,
   `safetyFloor >= 0`, `effectiveRemaining rObs reservedInflight safetyFloor` satisfies
   `0 <= r_eff <= rObs` and clamps to `0` whenever `rObs <= reservedInflight + safetyFloor`.
2. `t02_admitted_lease_prevents_concurrent_429_overshoot`: Whenever `1 <= costUnits`,
   `0 <= safetyFloor`, and `costUnits <= effectiveRemaining rObs reservedInflight safetyFloor`,
   total committed load satisfies `reservedInflight + costUnits + safetyFloor <= rObs` and
   `reservedInflight + costUnits <= rObs`.
3. `t03_stale_header_illusion_blocked_at_saturation`: Even when a stale HTTP header reports
   `costUnits <= rObs`, if active in-flight leases plus `safetyFloor` saturate `rObs`
   (`rObs <= reservedInflight + safetyFloor`) and `1 <= costUnits`, `admitInflightLease` is `false`.
4. `t04_sequential_async_burst_preserves_ceiling`: Two consecutive async worker admissions
   (`1 <= c1`, `1 <= c2`) against stale `rObs` with local `reservedInflight` accumulation satisfy
   `inflight0 + c1 + c2 + safetyFloor <= rObs`, inductively ruling out concurrent HTTP 429 bursts.
5. `t05_monotonic_header_epoch_blocks_stale_packet_overwrite`: Out-of-order HTTP responses with
   `pktEpoch < curEpoch` preserve `(curObs, curEpoch)` unchanged, preventing stale upward quota jumps.
6. `t06_expire_stale_lease_restores_effective_headroom`: When `expiresAtMs <= nowMs` and
   `0 <= expiredUnits <= reservedInflight`, reclaiming the timed-out lease yields non-negative
   `reservedInflight - expiredUnits` and monotonically increases or preserves `effectiveRemaining`.
7. `t07_active_lease_before_deadline_never_evicted`: Strictly before deadline (`nowMs < expiresAtMs`),
   `reclaimExpiredInflight` leaves `reservedInflight` unchanged.
8. `t08_rfc9110_304_settlement_recredits_full_escrow`: Under `httpStatus = 304` conditional ETag hit
   with `0 <= leaseUnits` and `reservedInflight + safetyFloor <= rObs`, billed units are `0`,
   re-credited units equal `leaseUnits`, `rObs` is undeducted, and `effectiveRemaining` increases by
   exact `leaseUnits`.
9. `t09_http_200_settlement_belief_invariance`: Under `httpStatus = 200`, deducting `leaseUnits`
   simultaneously from `rObs` and `reservedInflight` leaves `effectiveRemaining` invariant (`0` jump).
10. `t10_soft_alert_without_killswitch_fails_closed`: For any `SOFT_ALERT_ONLY` cloud GPU provider
    (`isHardStop = false`) without an armed local teardown kill-switch (`killSwitchArmed = false`),
    `sovereignGpuAdmissible` returns `false` across all spend and resource states.
11. `t11_orphan_ip_disk_or_poweroff_leak_fails_closed`: Any positive orphan primary IP count
    (`1 <= orphanIps`), positive orphan block/snapshot storage (`1 <= orphanDiskGb`), or powered-off
    instance that continues accruing compute charges (`poweredOffBilled = true`) forces
    `sovereignGpuAdmissible = false`.
12. `t12_armed_soft_alert_lock80_and_gate6_supermodularity`: Admissible `SOFT_ALERT_ONLY` execution
    with armed kill-switch enforces `5 * (accrued + inflight + jobCost) <= 4 * voucherCap` (`Lock-80`
    ceiling, `0 USD` card overage), and the 6-slot K6 supermodular gate `gate6ScoreBps` separates
    sub-threshold inputs (`-27000` bps) from admissible `[60, 100]^6` inputs (`>= 65000` bps) by at
    least `92000` bps with exact mixed second difference `+2` bps.
13. `t13_settle_auto_expires_stale_sibling_and_restores_headroom`: Auto-expiring a timed-out sibling
    lease (`siblingExpiresAtMs <= nowMs`) inside `settle_lease` simultaneously reclaims `uActive + uStale`
    from `reservedInflight`, maintaining non-negativity and dominating un-reaped settlement headroom.
14. `t14_late_settle_after_expiry_idempotent_inflight`: Two-stage auto-expire + settlement deducts
    `leaseUnits` from `reservedInflight` at most once across both on-time (`nowMs < expiresAtMs`) and
    late post-TTL (`expiresAtMs <= nowMs`) settlements, eliminating double-reclaim underflow.

## WHAT IS NOT PROVED (NE KANITLAMAZ)
- Network packet loss probabilities, empirical WAN RTT distributions, TLS handshake latency, and
  closed-source upstream API gateway clock skew beyond reported header epochs are runtime observations
  outside this discrete arithmetic state-machine specification.
- Cloud provider tariff amendments enacted after December 2026 require updating the runtime provider
  specification table rather than this symbolic soundness proof.
-/

namespace DriftWatch.PomdpInflightLease

def effectiveRemaining (rObs reservedInflight safetyFloor : Int) : Int :=
  if rObs - reservedInflight - safetyFloor <= 0 then
    0
  else
    rObs - reservedInflight - safetyFloor

def admitInflightLease (rObs reservedInflight safetyFloor costUnits : Int) : Bool :=
  if costUnits < 1 then
    false
  else
    decide (costUnits <= effectiveRemaining rObs reservedInflight safetyFloor)

def syncHeaderObservation (curObs curEpoch pktObs pktEpoch : Int) : Int × Int :=
  if curEpoch <= pktEpoch then (pktObs, pktEpoch) else (curObs, curEpoch)

def reclaimExpiredInflight (reservedInflight expiredUnits nowMs expiresAtMs : Int) : Int :=
  if expiresAtMs <= nowMs then reservedInflight - expiredUnits else reservedInflight

def settleWithAutoExpireSibling
    (reservedInflight uActive uStale nowMs siblingExpiresAtMs : Int) : Int :=
  let afterExpire := reclaimExpiredInflight reservedInflight uStale nowMs siblingExpiresAtMs
  afterExpire - uActive

def settleSingleLeaseAfterAutoExpire
    (reservedInflight leaseUnits nowMs expiresAtMs : Int) : Int :=
  let afterExpire := reclaimExpiredInflight reservedInflight leaseUnits nowMs expiresAtMs
  if expiresAtMs <= nowMs then
    afterExpire
  else
    afterExpire - leaseUnits

def settleRfc9110Status (rObs leaseUnits httpStatus : Int) (conditionalHit : Bool) : Int × Int × Int :=
  match conditionalHit with
  | true =>
    if httpStatus = 304 then
      (rObs, 0, leaseUnits)
    else
      (rObs - leaseUnits, leaseUnits, 0)
  | false =>
    (rObs - leaseUnits, leaseUnits, 0)

def sovereignGpuAdmissible
    (isHardStop killSwitchArmed poweredOffBilled : Bool)
    (orphanIps orphanDiskGb accruedMicroUsd inflightMicroUsd jobWorstMicroUsd voucherCapMicroUsd : Int) : Bool :=
  if poweredOffBilled then
    false
  else if 1 <= orphanIps then
    false
  else if 1 <= orphanDiskGb then
    false
  else if isHardStop then
    decide (accruedMicroUsd + inflightMicroUsd + jobWorstMicroUsd <= voucherCapMicroUsd)
  else if killSwitchArmed then
    decide (5 * (accruedMicroUsd + inflightMicroUsd + jobWorstMicroUsd) <= 4 * voucherCapMicroUsd)
  else
    false

def gate6ScoreBps (b1 b2 b3 b4 b5 b6 : Int) : Int :=
  if b1 < 0 ∨ b1 > 100 ∨ b2 < 0 ∨ b2 > 100 ∨ b3 < 0 ∨ b3 > 100 ∨
     b4 < 0 ∨ b4 > 100 ∨ b5 < 0 ∨ b5 > 100 ∨ b6 < 0 ∨ b6 > 100 then
    -31000
  else if b1 < 60 ∨ b2 < 60 ∨ b3 < 60 ∨ b4 < 60 ∨ b5 < 60 ∨ b6 < 60 then
    -27000
  else
    let u1 := b1 - 60
    let u2 := b2 - 60
    let u3 := b3 - 60
    let u4 := b4 - 60
    let u5 := b5 - 60
    let u6 := b6 - 60
    65000
      + (24 * u1 + 20 * u2 + 22 * u3 + 21 * u4 + 18 * u5 + 15 * u6)
      + 2 * (u1 * u2 + u1 * u3 + u1 * u4 + u1 * u5 + u1 * u6
           + u2 * u3 + u2 * u4 + u2 * u5 + u2 * u6
           + u3 * u4 + u3 * u5 + u3 * u6
           + u4 * u5 + u4 * u6
           + u5 * u6)

theorem t01_effective_remaining_nonneg_and_bounded
    (rObs reservedInflight safetyFloor : Int)
    (hObs : 0 <= rObs)
    (hInf : 0 <= reservedInflight)
    (hFlr : 0 <= safetyFloor) :
    0 <= effectiveRemaining rObs reservedInflight safetyFloor ∧
    effectiveRemaining rObs reservedInflight safetyFloor <= rObs ∧
    (rObs <= reservedInflight + safetyFloor →
      effectiveRemaining rObs reservedInflight safetyFloor = 0) := by
  unfold effectiveRemaining
  exact Decidable.byCases
    (fun hLe : rObs - reservedInflight - safetyFloor <= 0 => by
      simp only [hLe, ite_true]
      have _ := hInf
      have _ := hFlr
      exact ⟨by omega, hObs, fun _ => trivial⟩)
    (fun hGt : ¬(rObs - reservedInflight - safetyFloor <= 0) => by
      simp only [hGt, ite_false]
      refine ⟨by omega, by omega, fun _ => ?_⟩
      omega)

theorem t02_admitted_lease_prevents_concurrent_429_overshoot
    (rObs reservedInflight safetyFloor costUnits : Int)
    (hFlr : 0 <= safetyFloor)
    (hPos : 1 <= costUnits)
    (hAdmit : costUnits <= effectiveRemaining rObs reservedInflight safetyFloor) :
    reservedInflight + costUnits + safetyFloor <= rObs ∧
    reservedInflight + costUnits <= rObs := by
  unfold effectiveRemaining at hAdmit
  exact Decidable.byCases
    (fun hLe : rObs - reservedInflight - safetyFloor <= 0 => by
      simp only [hLe, ite_true] at hAdmit
      exact False.elim (by omega))
    (fun hGt : ¬(rObs - reservedInflight - safetyFloor <= 0) => by
      simp only [hGt, ite_false] at hAdmit
      refine ⟨by omega, by omega⟩)

theorem t03_stale_header_illusion_blocked_at_saturation
    (rObs reservedInflight safetyFloor costUnits : Int)
    (hPos : 1 <= costUnits)
    (hSat : rObs <= reservedInflight + safetyFloor) :
    costUnits <= rObs →
    admitInflightLease rObs reservedInflight safetyFloor costUnits = false := by
  intro _hStale
  unfold admitInflightLease effectiveRemaining
  have hNotLt1 : ¬(costUnits < 1) := by omega
  have hClamp : rObs - reservedInflight - safetyFloor <= 0 := by omega
  simp only [hNotLt1, hClamp, ite_false, ite_true, decide_eq_false_iff_not]
  omega

theorem t04_sequential_async_burst_preserves_ceiling
    (rObs inflight0 safetyFloor c1 c2 : Int)
    (_hc1 : 1 <= c1)
    (hc2 : 1 <= c2)
    (_ha1 : c1 <= effectiveRemaining rObs inflight0 safetyFloor)
    (ha2 : c2 <= effectiveRemaining rObs (inflight0 + c1) safetyFloor) :
    inflight0 + c1 + c2 + safetyFloor <= rObs := by
  unfold effectiveRemaining at ha2
  exact Decidable.byCases
    (fun hLe : rObs - (inflight0 + c1) - safetyFloor <= 0 => by
      simp only [hLe, ite_true] at ha2
      omega)
    (fun hGt : ¬(rObs - (inflight0 + c1) - safetyFloor <= 0) => by
      simp only [hGt, ite_false] at ha2
      omega)

theorem t05_monotonic_header_epoch_blocks_stale_packet_overwrite
    (curObs curEpoch pktObs pktEpoch : Int)
    (hStale : pktEpoch < curEpoch) :
    syncHeaderObservation curObs curEpoch pktObs pktEpoch = (curObs, curEpoch) := by
  unfold syncHeaderObservation
  have hNotLe : ¬(curEpoch <= pktEpoch) := by omega
  simp only [hNotLe, ite_false]

theorem t06_expire_stale_lease_restores_effective_headroom
    (rObs reservedInflight safetyFloor expiredUnits nowMs expiresAtMs : Int)
    (hNonNeg : 0 <= expiredUnits)
    (hLe : expiredUnits <= reservedInflight)
    (hExp : expiresAtMs <= nowMs) :
    0 <= reclaimExpiredInflight reservedInflight expiredUnits nowMs expiresAtMs ∧
    effectiveRemaining rObs reservedInflight safetyFloor <=
      effectiveRemaining rObs
        (reclaimExpiredInflight reservedInflight expiredUnits nowMs expiresAtMs)
        safetyFloor := by
  unfold reclaimExpiredInflight
  simp only [hExp, ite_true]
  refine ⟨by omega, ?_⟩
  unfold effectiveRemaining
  exact Decidable.byCases
    (fun h1 : rObs - reservedInflight - safetyFloor <= 0 =>
      Decidable.byCases
        (fun h2 : rObs - (reservedInflight - expiredUnits) - safetyFloor <= 0 => by
          simp only [h1, h2, ite_true]
          omega)
        (fun h2 : ¬(rObs - (reservedInflight - expiredUnits) - safetyFloor <= 0) => by
          simp only [h1, h2, ite_true, ite_false]
          omega))
    (fun h1 : ¬(rObs - reservedInflight - safetyFloor <= 0) => by
      have h2 : ¬(rObs - (reservedInflight - expiredUnits) - safetyFloor <= 0) := by omega
      simp only [h1, h2, ite_false]
      omega)

theorem t07_active_lease_before_deadline_never_evicted
    (reservedInflight expiredUnits nowMs expiresAtMs : Int)
    (hActive : nowMs < expiresAtMs) :
    reclaimExpiredInflight reservedInflight expiredUnits nowMs expiresAtMs = reservedInflight := by
  unfold reclaimExpiredInflight
  have hNotExp : ¬(expiresAtMs <= nowMs) := by omega
  simp only [hNotExp, ite_false]

theorem t08_rfc9110_304_settlement_recredits_full_escrow
    (rObs reservedInflight safetyFloor leaseUnits : Int)
    (hPos : 0 <= leaseUnits)
    (hSafe : reservedInflight + safetyFloor <= rObs) :
    settleRfc9110Status rObs leaseUnits 304 true = (rObs, 0, leaseUnits) ∧
    effectiveRemaining rObs (reservedInflight - leaseUnits) safetyFloor =
      effectiveRemaining rObs reservedInflight safetyFloor + leaseUnits := by
  have hSettle : settleRfc9110Status rObs leaseUnits 304 true = (rObs, 0, leaseUnits) := by
    unfold settleRfc9110Status
    simp only [ite_true]
  refine ⟨hSettle, ?_⟩
  unfold effectiveRemaining
  exact Decidable.byCases
    (fun h1 : rObs - reservedInflight - safetyFloor <= 0 =>
      Decidable.byCases
        (fun h2 : rObs - (reservedInflight - leaseUnits) - safetyFloor <= 0 => by
          simp only [h1, h2, ite_true]
          omega)
        (fun h2 : ¬(rObs - (reservedInflight - leaseUnits) - safetyFloor <= 0) => by
          simp only [h1, h2, ite_true, ite_false]
          omega))
    (fun h1 : ¬(rObs - reservedInflight - safetyFloor <= 0) => by
      have h2 : ¬(rObs - (reservedInflight - leaseUnits) - safetyFloor <= 0) := by omega
      simp only [h1, h2, ite_false]
      omega)

theorem t09_http_200_settlement_belief_invariance
    (rObs reservedInflight safetyFloor leaseUnits : Int) :
    settleRfc9110Status rObs leaseUnits 200 true = (rObs - leaseUnits, leaseUnits, 0) ∧
    effectiveRemaining (rObs - leaseUnits) (reservedInflight - leaseUnits) safetyFloor =
      effectiveRemaining rObs reservedInflight safetyFloor := by
  have hSettle : settleRfc9110Status rObs leaseUnits 200 true = (rObs - leaseUnits, leaseUnits, 0) := by
    unfold settleRfc9110Status
    have hNe : ¬((200 : Int) = 304) := by omega
    simp only [hNe, ite_false]
  refine ⟨hSettle, ?_⟩
  unfold effectiveRemaining
  have hEq : rObs - leaseUnits - (reservedInflight - leaseUnits) - safetyFloor =
      rObs - reservedInflight - safetyFloor := by omega
  rw [hEq]

theorem t10_soft_alert_without_killswitch_fails_closed
    (poweredOffBilled : Bool)
    (orphanIps orphanDiskGb accrued inflight jobCost voucherCap : Int) :
    sovereignGpuAdmissible false false poweredOffBilled
      orphanIps orphanDiskGb accrued inflight jobCost voucherCap = false := by
  unfold sovereignGpuAdmissible
  cases poweredOffBilled with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact Decidable.byCases
      (fun hip : 1 <= orphanIps => by simp only [hip, ite_true])
      (fun hip : ¬(1 <= orphanIps) =>
        Decidable.byCases
          (fun hd : 1 <= orphanDiskGb => by simp only [hip, hd, ite_false, ite_true])
          (fun hd : ¬(1 <= orphanDiskGb) => by simp only [hip, hd, ite_false]))

theorem t11_orphan_ip_disk_or_poweroff_leak_fails_closed
    (isHardStop killSwitchArmed poweredOffBilled : Bool)
    (orphanIps orphanDiskGb accrued inflight jobCost voucherCap : Int)
    (hLeak : poweredOffBilled = true ∨ 1 <= orphanIps ∨ 1 <= orphanDiskGb) :
    sovereignGpuAdmissible isHardStop killSwitchArmed poweredOffBilled
      orphanIps orphanDiskGb accrued inflight jobCost voucherCap = false := by
  unfold sovereignGpuAdmissible
  rcases hLeak with hp | hip | hdisk
  · rw [hp]; rfl
  · cases poweredOffBilled with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false, hip, ite_true]
  · cases poweredOffBilled with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact Decidable.byCases
        (fun hip2 : 1 <= orphanIps => by simp only [hip2, ite_true])
        (fun hip2 : ¬(1 <= orphanIps) => by simp only [hip2, hdisk, ite_false, ite_true])

theorem t12_armed_soft_alert_lock80_and_gate6_supermodularity
    (accrued inflight jobCost voucherCap : Int)
    (b1 b2 b3 b4 b5 b6 : Int)
    (hCapNonNeg : 0 <= voucherCap)
    (hAdmit : sovereignGpuAdmissible false true false 0 0 accrued inflight jobCost voucherCap = true)
    (hPass : 60 <= b1 ∧ b1 <= 99 ∧ 60 <= b2 ∧ b2 <= 99 ∧ 60 <= b3 ∧ b3 <= 100 ∧
             60 <= b4 ∧ b4 <= 100 ∧ 60 <= b5 ∧ b5 <= 100 ∧ 60 <= b6 ∧ b6 <= 100) :
    5 * (accrued + inflight + jobCost) <= 4 * voucherCap ∧
    4 * voucherCap <= 5 * voucherCap ∧
    gate6ScoreBps 59 b2 b3 b4 b5 b6 = -27000 ∧
    65000 <= gate6ScoreBps b1 b2 b3 b4 b5 b6 ∧
    gate6ScoreBps (b1 + 1) (b2 + 1) b3 b4 b5 b6
      - gate6ScoreBps (b1 + 1) b2 b3 b4 b5 b6
      - gate6ScoreBps b1 (b2 + 1) b3 b4 b5 b6
      + gate6ScoreBps b1 b2 b3 b4 b5 b6 = 2 := by
  have hZeroNotOne : ¬((1 : Int) <= 0) := by omega
  unfold sovereignGpuAdmissible at hAdmit
  simp only [Bool.false_eq_true, hZeroNotOne, ite_false, ite_true, decide_eq_true_eq] at hAdmit
  have h59Range : ¬((59 : Int) < 0 ∨ (59 : Int) > 100 ∨ b2 < 0 ∨ b2 > 100 ∨ b3 < 0 ∨ b3 > 100 ∨
                    b4 < 0 ∨ b4 > 100 ∨ b5 < 0 ∨ b5 > 100 ∨ b6 < 0 ∨ b6 > 100) := by omega
  have h59Sub : ((59 : Int) < 60 ∨ b2 < 60 ∨ b3 < 60 ∨ b4 < 60 ∨ b5 < 60 ∨ b6 < 60) :=
    Or.inl (by omega)
  have ha : ¬(b1 < 0 ∨ b1 > 100 ∨ b2 < 0 ∨ b2 > 100 ∨ b3 < 0 ∨ b3 > 100 ∨
              b4 < 0 ∨ b4 > 100 ∨ b5 < 0 ∨ b5 > 100 ∨ b6 < 0 ∨ b6 > 100) := by omega
  have hb : ¬(b1 < 60 ∨ b2 < 60 ∨ b3 < 60 ∨ b4 < 60 ∨ b5 < 60 ∨ b6 < 60) := by omega
  have hc : ¬(b1 + 1 < 0 ∨ b1 + 1 > 100 ∨ b2 + 1 < 0 ∨ b2 + 1 > 100 ∨ b3 < 0 ∨ b3 > 100 ∨
              b4 < 0 ∨ b4 > 100 ∨ b5 < 0 ∨ b5 > 100 ∨ b6 < 0 ∨ b6 > 100) := by omega
  have hd : ¬(b1 + 1 < 60 ∨ b2 + 1 < 60 ∨ b3 < 60 ∨ b4 < 60 ∨ b5 < 60 ∨ b6 < 60) := by omega
  have he : ¬(b1 + 1 < 0 ∨ b1 + 1 > 100 ∨ b2 < 0 ∨ b2 > 100 ∨ b3 < 0 ∨ b3 > 100 ∨
              b4 < 0 ∨ b4 > 100 ∨ b5 < 0 ∨ b5 > 100 ∨ b6 < 0 ∨ b6 > 100) := by omega
  have hf : ¬(b1 + 1 < 60 ∨ b2 < 60 ∨ b3 < 60 ∨ b4 < 60 ∨ b5 < 60 ∨ b6 < 60) := by omega
  have hg : ¬(b1 < 0 ∨ b1 > 100 ∨ b2 + 1 < 0 ∨ b2 + 1 > 100 ∨ b3 < 0 ∨ b3 > 100 ∨
              b4 < 0 ∨ b4 > 100 ∨ b5 < 0 ∨ b5 > 100 ∨ b6 < 0 ∨ b6 > 100) := by omega
  have hh : ¬(b1 < 60 ∨ b2 + 1 < 60 ∨ b3 < 60 ∨ b4 < 60 ∨ b5 < 60 ∨ b6 < 60) := by omega
  refine ⟨hAdmit, by omega, ?_, ?_, ?_⟩
  · unfold gate6ScoreBps
    simp only [h59Range, h59Sub, ite_false, ite_true]
  · unfold gate6ScoreBps
    simp [ha, hb]
    have p12 : 0 <= (b1 - 60) * (b2 - 60) := Int.mul_nonneg (by omega) (by omega)
    have p13 : 0 <= (b1 - 60) * (b3 - 60) := Int.mul_nonneg (by omega) (by omega)
    have p14 : 0 <= (b1 - 60) * (b4 - 60) := Int.mul_nonneg (by omega) (by omega)
    have p15 : 0 <= (b1 - 60) * (b5 - 60) := Int.mul_nonneg (by omega) (by omega)
    have p16 : 0 <= (b1 - 60) * (b6 - 60) := Int.mul_nonneg (by omega) (by omega)
    have p23 : 0 <= (b2 - 60) * (b3 - 60) := Int.mul_nonneg (by omega) (by omega)
    have p24 : 0 <= (b2 - 60) * (b4 - 60) := Int.mul_nonneg (by omega) (by omega)
    have p25 : 0 <= (b2 - 60) * (b5 - 60) := Int.mul_nonneg (by omega) (by omega)
    have p26 : 0 <= (b2 - 60) * (b6 - 60) := Int.mul_nonneg (by omega) (by omega)
    have p34 : 0 <= (b3 - 60) * (b4 - 60) := Int.mul_nonneg (by omega) (by omega)
    have p35 : 0 <= (b3 - 60) * (b5 - 60) := Int.mul_nonneg (by omega) (by omega)
    have p36 : 0 <= (b3 - 60) * (b6 - 60) := Int.mul_nonneg (by omega) (by omega)
    have p45 : 0 <= (b4 - 60) * (b5 - 60) := Int.mul_nonneg (by omega) (by omega)
    have p46 : 0 <= (b4 - 60) * (b6 - 60) := Int.mul_nonneg (by omega) (by omega)
    have p56 : 0 <= (b5 - 60) * (b6 - 60) := Int.mul_nonneg (by omega) (by omega)
    omega
  · unfold gate6ScoreBps
    simp [ha, hb, hc, hd, he, hf, hg, hh]
    have x1 : b1 + 1 - 60 = (b1 - 60) + 1 := by omega
    have x2 : b2 + 1 - 60 = (b2 - 60) + 1 := by omega
    rw [x1, x2]
    have e12pp : ((b1 - 60) + 1) * ((b2 - 60) + 1) = (b1 - 60) * (b2 - 60) + (b1 - 60) + (b2 - 60) + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have e12p0 : ((b1 - 60) + 1) * (b2 - 60) = (b1 - 60) * (b2 - 60) + (b2 - 60) := by
      rw [Int.add_mul]; omega
    have e120p : (b1 - 60) * ((b2 - 60) + 1) = (b1 - 60) * (b2 - 60) + (b1 - 60) := by
      rw [Int.mul_add]; omega
    have e13 : ((b1 - 60) + 1) * (b3 - 60) = (b1 - 60) * (b3 - 60) + (b3 - 60) := by
      rw [Int.add_mul]; omega
    have e14 : ((b1 - 60) + 1) * (b4 - 60) = (b1 - 60) * (b4 - 60) + (b4 - 60) := by
      rw [Int.add_mul]; omega
    have e15 : ((b1 - 60) + 1) * (b5 - 60) = (b1 - 60) * (b5 - 60) + (b5 - 60) := by
      rw [Int.add_mul]; omega
    have e16 : ((b1 - 60) + 1) * (b6 - 60) = (b1 - 60) * (b6 - 60) + (b6 - 60) := by
      rw [Int.add_mul]; omega
    have e23 : ((b2 - 60) + 1) * (b3 - 60) = (b2 - 60) * (b3 - 60) + (b3 - 60) := by
      rw [Int.add_mul]; omega
    have e24 : ((b2 - 60) + 1) * (b4 - 60) = (b2 - 60) * (b4 - 60) + (b4 - 60) := by
      rw [Int.add_mul]; omega
    have e25 : ((b2 - 60) + 1) * (b5 - 60) = (b2 - 60) * (b5 - 60) + (b5 - 60) := by
      rw [Int.add_mul]; omega
    have e26 : ((b2 - 60) + 1) * (b6 - 60) = (b2 - 60) * (b6 - 60) + (b6 - 60) := by
      rw [Int.add_mul]; omega
    rw [e12pp, e12p0, e120p, e13, e14, e15, e16, e23, e24, e25, e26]
    omega

theorem t13_settle_auto_expires_stale_sibling_and_restores_headroom
    (rObs reservedInflight safetyFloor uActive uStale nowMs siblingExpiresAtMs : Int)
    (_hAct : 0 <= uActive)
    (hStale : 0 <= uStale)
    (hCap : uActive + uStale <= reservedInflight)
    (hExp : siblingExpiresAtMs <= nowMs) :
    settleWithAutoExpireSibling reservedInflight uActive uStale nowMs siblingExpiresAtMs =
      reservedInflight - uStale - uActive ∧
    0 <= settleWithAutoExpireSibling reservedInflight uActive uStale nowMs siblingExpiresAtMs ∧
    effectiveRemaining rObs (reservedInflight - uActive) safetyFloor <=
      effectiveRemaining rObs
        (settleWithAutoExpireSibling reservedInflight uActive uStale nowMs siblingExpiresAtMs)
        safetyFloor := by
  unfold settleWithAutoExpireSibling reclaimExpiredInflight
  simp only [hExp, ite_true]
  refine ⟨trivial, by omega, ?_⟩
  unfold effectiveRemaining
  exact Decidable.byCases
    (fun h1 : rObs - (reservedInflight - uActive) - safetyFloor <= 0 =>
      Decidable.byCases
        (fun h2 : rObs - (reservedInflight - uStale - uActive) - safetyFloor <= 0 => by
          simp only [h1, h2, ite_true]
          omega)
        (fun h2 : ¬(rObs - (reservedInflight - uStale - uActive) - safetyFloor <= 0) => by
          simp only [h1, h2, ite_true, ite_false]
          omega))
    (fun h1 : ¬(rObs - (reservedInflight - uActive) - safetyFloor <= 0) => by
      have h2 : ¬(rObs - (reservedInflight - uActive) - safetyFloor <= 0) := h1
      have h3 : ¬(rObs - (reservedInflight - uStale - uActive) - safetyFloor <= 0) := by omega
      simp only [h2, h3, ite_false]
      omega)

theorem t14_late_settle_after_expiry_idempotent_inflight
    (reservedInflight leaseUnits nowMs expiresAtMs : Int)
    (hUnits : 0 <= leaseUnits)
    (hBound : leaseUnits <= reservedInflight) :
    settleSingleLeaseAfterAutoExpire reservedInflight leaseUnits nowMs expiresAtMs =
      reservedInflight - leaseUnits ∧
    0 <= settleSingleLeaseAfterAutoExpire reservedInflight leaseUnits nowMs expiresAtMs := by
  unfold settleSingleLeaseAfterAutoExpire reclaimExpiredInflight
  exact Decidable.byCases
    (fun hExp : expiresAtMs <= nowMs => by
      simp only [hExp, ite_true]
      have _ := hUnits
      exact ⟨trivial, by omega⟩)
    (fun hNotExp : ¬(expiresAtMs <= nowMs) => by
      simp only [hNotExp, ite_false]
      have _ := hUnits
      exact ⟨trivial, by omega⟩)

#print axioms t01_effective_remaining_nonneg_and_bounded
#print axioms t02_admitted_lease_prevents_concurrent_429_overshoot
#print axioms t03_stale_header_illusion_blocked_at_saturation
#print axioms t04_sequential_async_burst_preserves_ceiling
#print axioms t05_monotonic_header_epoch_blocks_stale_packet_overwrite
#print axioms t06_expire_stale_lease_restores_effective_headroom
#print axioms t07_active_lease_before_deadline_never_evicted
#print axioms t08_rfc9110_304_settlement_recredits_full_escrow
#print axioms t09_http_200_settlement_belief_invariance
#print axioms t10_soft_alert_without_killswitch_fails_closed
#print axioms t11_orphan_ip_disk_or_poweroff_leak_fails_closed
#print axioms t12_armed_soft_alert_lock80_and_gate6_supermodularity
#print axioms t13_settle_auto_expires_stale_sibling_and_restores_headroom
#print axioms t14_late_settle_after_expiry_idempotent_inflight

end DriftWatch.PomdpInflightLease
