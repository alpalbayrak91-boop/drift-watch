/-
SPDX-FileCopyrightText: 2026 Alp Albayrak
SPDX-License-Identifier: MIT OR Apache-2.0

File: formal/DriftWatchQuotaResetAndPayloadCliffSoundness.lean

WHAT THIS FILE PROVES (NE KANITLAR):
1. `quota_event_preserves_infra_counter` and `quota_burst_never_triggers_dead_letter`:
   By structural induction over arbitrary event lists (`List WorkerEvent`), any sequence
   consisting solely of `quotaFull` events preserves `infraFailures` and never triggers
   a false `deadLetter = true` transition whenever initially `infraFailures < maxInfra`.
2. `infra_failure_at_threshold_triggers_dead_letter`:
   A genuine `infraFailure` event with `maxInfra <= infraFailures + 1` triggers `deadLetter = true`.
3. `lock80_tpm_implies_hard_cap_safe` and `lock80_headroom_margin`:
   For all `used, req, cap : Nat`, `used + req <= (80 * cap) / 100` implies both
   `used + req <= cap` and `5 * (used + req) <= 4 * cap`.
4. `route_admissible_excludes_traps` and `route_admissible_zdr_guard`:
   Cardless zero-overage commercial admissibility strictly excludes card-gated, PAYG-overage,
   non-commercial, and active-sunset endpoints, while ZDR admissibility enforces `zdrCompliant = true`
   and `payloadBytes <= maxPayloadBytes`.
5. `reset_wait_strictly_covers_reset`:
   For all `nowSec <= resetSec` and `1 <= bufSec`, `resetSec < nowSec + ((resetSec - nowSec) + bufSec)`.

WHAT THIS FILE DOES NOT PROVE (NE KANITLAMAZ):
1. It does not prove live external HTTP availability, network latency distributions, or legal
   enforceability of third-party terms of service.
2. No `decide` finite point-checks or `sorry` axioms are used; all 8 theorems are universal
   proofs over `Nat`, `Bool`, structures, and `List WorkerEvent`.
-/

namespace DriftWatch.QuotaResetAndPayloadCliff

inductive WorkerEvent where
  | quotaFull : WorkerEvent
  | infraFailure : WorkerEvent
  deriving DecidableEq, Repr

structure WorkerCounterState where
  infraFailures : Nat
  quotaDeferrals : Nat
  deadLetter : Bool
  deriving DecidableEq, Repr

def stepWorkerState (s : WorkerCounterState) (ev : WorkerEvent) (maxInfra : Nat) : WorkerCounterState :=
  match ev with
  | WorkerEvent.quotaFull =>
      { infraFailures := s.infraFailures
      , quotaDeferrals := s.quotaDeferrals + 1
      , deadLetter := decide (maxInfra ≤ s.infraFailures) }
  | WorkerEvent.infraFailure =>
      let nextInfra := s.infraFailures + 1
      { infraFailures := nextInfra
      , quotaDeferrals := s.quotaDeferrals
      , deadLetter := decide (maxInfra ≤ nextInfra) }

def runWorkerEvents (s : WorkerCounterState) (evs : List WorkerEvent) (maxInfra : Nat) : WorkerCounterState :=
  match evs with
  | [] => s
  | ev :: rest => runWorkerEvents (stepWorkerState s ev maxInfra) rest maxInfra

def allQuotaFull : List WorkerEvent → Prop
  | [] => True
  | ev :: rest => ev = WorkerEvent.quotaFull ∧ allQuotaFull rest

theorem quota_event_preserves_infra_counter
    (s : WorkerCounterState) (maxInfra : Nat) (hLt : s.infraFailures < maxInfra) :
    (stepWorkerState s WorkerEvent.quotaFull maxInfra).infraFailures = s.infraFailures ∧
    (stepWorkerState s WorkerEvent.quotaFull maxInfra).quotaDeferrals = s.quotaDeferrals + 1 ∧
    (stepWorkerState s WorkerEvent.quotaFull maxInfra).deadLetter = false := by
  simp [stepWorkerState]
  omega

theorem quota_burst_never_triggers_dead_letter
    (evs : List WorkerEvent) (s : WorkerCounterState) (maxInfra : Nat)
    (hAll : allQuotaFull evs)
    (hInit : s.infraFailures < maxInfra)
    (hRev : s.deadLetter = false) :
    (runWorkerEvents s evs maxInfra).infraFailures = s.infraFailures ∧
    (runWorkerEvents s evs maxInfra).deadLetter = false := by
  induction evs generalizing s with
  | nil =>
      exact ⟨rfl, hRev⟩
  | cons ev rest ih =>
      rcases hAll with ⟨hEv, hRest⟩
      subst hEv
      have hStep := quota_event_preserves_infra_counter s maxInfra hInit
      rcases hStep with ⟨hInf, _, hDead⟩
      have hNextLt : (stepWorkerState s WorkerEvent.quotaFull maxInfra).infraFailures < maxInfra := by
        rw [hInf]
        exact hInit
      have hRec := ih (stepWorkerState s WorkerEvent.quotaFull maxInfra) hRest hNextLt hDead
      rcases hRec with ⟨hEndInf, hEndDead⟩
      simp [runWorkerEvents]
      exact ⟨by rw [hEndInf, hInf], hEndDead⟩

theorem infra_failure_at_threshold_triggers_dead_letter
    (s : WorkerCounterState) (maxInfra : Nat) (hGe : maxInfra ≤ s.infraFailures + 1) :
    (stepWorkerState s WorkerEvent.infraFailure maxInfra).deadLetter = true := by
  simp [stepWorkerState]
  exact hGe

theorem lock80_tpm_implies_hard_cap_safe
    (used req cap : Nat) (hLock80 : used + req ≤ (80 * cap) / 100) :
    used + req ≤ cap := by
  omega

theorem lock80_headroom_margin
    (used req cap : Nat) (hLock80 : used + req ≤ (80 * cap) / 100) :
    5 * (used + req) ≤ 4 * cap := by
  omega

structure ProviderSpec where
  cardRequired : Bool
  hardCapZeroOverage : Bool
  commercialAllowed : Bool
  hasActiveSunsetBeforeHorizon : Bool
  zdrCompliant : Bool
  maxPayloadBytes : Nat
  deriving DecidableEq, Repr

def isZeroCardCommercialAdmissible (p : ProviderSpec) : Bool :=
  (!p.cardRequired) && p.hardCapZeroOverage && p.commercialAllowed && (!p.hasActiveSunsetBeforeHorizon)

def isZdrRouteAdmissible (p : ProviderSpec) (payloadBytes : Nat) : Bool :=
  isZeroCardCommercialAdmissible p && p.zdrCompliant && decide (payloadBytes ≤ p.maxPayloadBytes)

theorem route_admissible_excludes_traps
    (p : ProviderSpec) (hAdm : isZeroCardCommercialAdmissible p = true) :
    p.cardRequired = false ∧
    p.hardCapZeroOverage = true ∧
    p.commercialAllowed = true ∧
    p.hasActiveSunsetBeforeHorizon = false := by
  simp [isZeroCardCommercialAdmissible] at hAdm
  rcases hAdm with ⟨⟨⟨hCard, hCap⟩, hComm⟩, hSun⟩
  exact ⟨hCard, hCap, hComm, hSun⟩

theorem route_admissible_zdr_guard
    (p : ProviderSpec) (payloadBytes : Nat)
    (hZdr : isZdrRouteAdmissible p payloadBytes = true) :
    isZeroCardCommercialAdmissible p = true ∧
    p.zdrCompliant = true ∧
    payloadBytes ≤ p.maxPayloadBytes := by
  simp [isZdrRouteAdmissible] at hZdr
  rcases hZdr with ⟨⟨hBase, hZ⟩, hPay⟩
  exact ⟨hBase, hZ, hPay⟩

theorem reset_wait_strictly_covers_reset
    (nowSec resetSec bufSec : Nat)
    (hFuture : nowSec ≤ resetSec)
    (hBuf : 1 ≤ bufSec) :
    resetSec < nowSec + ((resetSec - nowSec) + bufSec) := by
  omega

#print axioms quota_event_preserves_infra_counter
#print axioms quota_burst_never_triggers_dead_letter
#print axioms infra_failure_at_threshold_triggers_dead_letter
#print axioms lock80_tpm_implies_hard_cap_safe
#print axioms lock80_headroom_margin
#print axioms route_admissible_excludes_traps
#print axioms route_admissible_zdr_guard
#print axioms reset_wait_strictly_covers_reset

end DriftWatch.QuotaResetAndPayloadCliff
