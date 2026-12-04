/- 
SPDX-FileCopyrightText: 2026 Alp Albayrak
SPDX-License-Identifier: MIT

DriftWatchHazardWhittleRolloverReaperSoundness.lean

NE KANITLAR / WHAT THIS FILE PROVES (15 Evrensel Nat/Bool Teoremi + 1 Sonlu Tanik, 0 sorryAx, 0 Classical.choice):
1..10: Dual-horizon 60,000 ms / 86,400,000 ms rollover, inflight lease reaper, late-settle idempotency,
       Lock-80 4-axis admission, clamped header reconciliation, and Beta(1,1) cross-monotonicity.
11..15: PG17 `to_regclass` missing-table fallback (`missing_kota_durum_table_uses_ledger_fallback`,
        `present_kota_durum_table_uses_primary`), 24-hour `> 30%` quota-failure cliff down-rank
        (`reweightedScore_strictly_drops_above_30pct`), strict `openrouter` dominance over degraded
        `groq` (`openrouter_strictly_dominates_degraded_groq`), and zero-success arm quarantine
        (`zero_success_arm_quarantined`), plus explicit `decide` check on measured 2026-12-04 PG17
        counts (`live_dec04_groq_triggers_and_openrouter_exempt`: groq 25/14, openrouter 40/0).

NE KANITLAMAZ / WHAT THIS FILE DOES NOT PROVE:
- Ag gecikmesi dagilimini, TLS kopmalarini veya saglayicinin sunucu tarafindaki gizli alt-kota degisikliklerini
  modellemez; canli PG17 `alplab_runtime.quota_ledger` tekrari Python test paketinde ayrica dogrulanir.
-/

namespace DriftWatch.HazardWhittleRolloverReaper

structure FourAxisState where
  rpmUsed  : Nat
  rpdUsed  : Nat
  tpmUsed  : Nat
  tpdUsed  : Nat
  minEpoch : Nat
  dayEpoch : Nat
  deriving DecidableEq, Repr

def legacyAdvanceState (st : FourAxisState) (_nowMs : Nat) : FourAxisState := st

def rolloverFourAxis (st : FourAxisState) (nowMs : Nat) : FourAxisState :=
  if decide (st.dayEpoch < nowMs / 86400000) then
    { rpmUsed := 0, rpdUsed := 0, tpmUsed := 0, tpdUsed := 0, minEpoch := nowMs / 60000, dayEpoch := nowMs / 86400000 }
  else if decide (st.minEpoch < nowMs / 60000) then
    { st with rpmUsed := 0, tpmUsed := 0, minEpoch := nowMs / 60000 }
  else
    st

def admitMinuteRpm (rpmUsed inflightReq rpmLimit : Nat) : Bool :=
  decide (rpmUsed + inflightReq + 1 <= rpmLimit)

def admitFourAxisLock80
    (rpmLimit rpdLimit tpmLimit tpdLimit rpmUsed rpdUsed tpmUsed tpdUsed inflightReq inflightTok billable : Nat) : Bool :=
  decide (rpmUsed + inflightReq + 1 <= rpmLimit) &&
  decide (5 * (rpdUsed + inflightReq + 1) <= 4 * rpdLimit) &&
  decide (5 * (tpmUsed + inflightTok + billable) <= 4 * tpmLimit) &&
  decide (5 * (tpdUsed + inflightTok + billable) <= 4 * tpdLimit)

def reapSingleLease
    (inflightReq inflightTok reservedTok createdMs ttlMs nowMs : Nat) : Nat × Nat × Bool :=
  if decide (createdMs + ttlMs <= nowMs) then
    (inflightReq - 1, inflightTok - reservedTok, true)
  else
    (inflightReq, inflightTok, false)

def settleInflightRelease
    (inflightReq inflightTok reservedTok : Nat) (alreadySettledOrReaped : Bool) : Nat × Nat :=
  if alreadySettledOrReaped then
    (inflightReq, inflightTok)
  else
    (inflightReq - 1, inflightTok - reservedTok)

def reconcileHeaderUsed (limitHdr remHdr : Nat) : Nat :=
  limitHdr - min limitHdr remHdr

inductive QuotaSourceMode where
  | kotaDurumTable
  | quotaLedger24hFallback
  deriving DecidableEq, Repr

def resolvePg17QuotaSource (kotaDurumTableExists : Bool) : QuotaSourceMode :=
  if kotaDurumTableExists then .kotaDurumTable else .quotaLedger24hFallback

def exceeds30Pct24h (s24 f24 : Nat) : Bool :=
  (10 <= s24 + f24) && (3 * (s24 + f24) < 10 * f24)

def betaPosteriorHealthy (s7d f7d : Nat) : Bool :=
  (2 + s7d + f7d) <= 5 * (1 + s7d)

def baseWhittleScoreBps (qualityBps rel7dBps headroomBps : Nat) : Nat :=
  (3 * qualityBps + 3 * rel7dBps + 4 * headroomBps) / 10

def reweightedScore (baseScore penalty s24 f24 : Nat) : Nat :=
  if exceeds30Pct24h s24 f24 then baseScore - penalty else baseScore

def providerScoreWith24hGuard (qualityBps rel7dBps headroomBps s24 f24 : Nat) : Nat :=
  reweightedScore (baseWhittleScoreBps qualityBps rel7dBps headroomBps) 4500 s24 f24

theorem legacy_no_rollover_permanent_brick_vs_v2_recovery
    (st : FourAxisState) (rpmLimit nowMs : Nat)
    (hsat : rpmLimit <= st.rpmUsed) (hlim : 1 <= rpmLimit)
    (hmin : st.minEpoch < nowMs / 60000) :
    admitMinuteRpm (legacyAdvanceState st nowMs).rpmUsed 0 rpmLimit = false ∧
    admitMinuteRpm (rolloverFourAxis st nowMs).rpmUsed 0 rpmLimit = true := by
  constructor
  · unfold legacyAdvanceState admitMinuteRpm
    rw [decide_eq_false_iff_not]
    intro hle
    exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self st.rpmUsed) (Nat.le_trans hle hsat)) (Nat.le_refl st.rpmUsed)
  · unfold rolloverFourAxis admitMinuteRpm
    cases hday : decide (st.dayEpoch < nowMs / 86400000)
    · have hm : decide (st.minEpoch < nowMs / 60000) = true := decide_eq_true hmin
      simp [hm, decide_eq_true hlim]
    · simp [decide_eq_true hlim]

theorem minute_rollover_preserves_daily_counters
    (st : FourAxisState) (nowMs : Nat)
    (hday : nowMs / 86400000 <= st.dayEpoch)
    (hmin : st.minEpoch < nowMs / 60000) :
    let st' := rolloverFourAxis st nowMs
    st'.rpmUsed = 0 ∧ st'.tpmUsed = 0 ∧
    st'.rpdUsed = st.rpdUsed ∧ st'.tpdUsed = st.tpdUsed ∧
    st'.minEpoch = nowMs / 60000 ∧ st'.dayEpoch = st.dayEpoch := by
  unfold rolloverFourAxis
  have hd : decide (st.dayEpoch < nowMs / 86400000) = false := decide_eq_false (Nat.not_lt_of_ge hday)
  have hm : decide (st.minEpoch < nowMs / 60000) = true := decide_eq_true hmin
  simp [hd, hm]

theorem utc_day_rollover_resets_all_four_axes
    (st : FourAxisState) (nowMs : Nat)
    (hday : st.dayEpoch < nowMs / 86400000) :
    rolloverFourAxis st nowMs =
      { rpmUsed := 0, rpdUsed := 0, tpmUsed := 0, tpdUsed := 0,
        minEpoch := nowMs / 60000, dayEpoch := nowMs / 86400000 } := by
  unfold rolloverFourAxis
  have hd : decide (st.dayEpoch < nowMs / 86400000) = true := decide_eq_true hday
  simp [hd]

theorem rollover_idempotent_same_timestamp
    (st : FourAxisState) (nowMs : Nat) :
    rolloverFourAxis (rolloverFourAxis st nowMs) nowMs = rolloverFourAxis st nowMs := by
  unfold rolloverFourAxis
  cases hd : decide (st.dayEpoch < nowMs / 86400000)
  · cases hm : decide (st.minEpoch < nowMs / 60000)
    · simp [hd, hm]
    · simp [hd]
  · simp

theorem reap_expired_lease_restores_exact_inflight
    (baseReq baseTok tok createdMs ttlMs nowMs : Nat)
    (hexp : createdMs + ttlMs <= nowMs) :
    reapSingleLease (baseReq + 1) (baseTok + tok) tok createdMs ttlMs nowMs =
      (baseReq, baseTok, true) := by
  unfold reapSingleLease
  have ht : decide (createdMs + ttlMs <= nowMs) = true := decide_eq_true hexp
  simp [ht]

theorem reap_active_lease_preserves_reservation
    (baseReq baseTok tok createdMs ttlMs nowMs : Nat)
    (hact : nowMs < createdMs + ttlMs) :
    reapSingleLease (baseReq + 1) (baseTok + tok) tok createdMs ttlMs nowMs =
      (baseReq + 1, baseTok + tok, false) := by
  unfold reapSingleLease
  have hf : decide (createdMs + ttlMs <= nowMs) = false := decide_eq_false (Nat.not_le_of_gt hact)
  simp [hf]

theorem late_settle_after_reap_no_underflow
    (inflightReq inflightTok reservedTok : Nat) :
    settleInflightRelease inflightReq inflightTok reservedTok true =
      (inflightReq, inflightTok) := by
  rfl

theorem four_axis_lock80_with_inflight_soundness
    (rpmLimit rpdLimit tpmLimit tpdLimit rpmUsed rpdUsed tpmUsed tpdUsed inflightReq inflightTok billable : Nat)
    (hadm : admitFourAxisLock80 rpmLimit rpdLimit tpmLimit tpdLimit rpmUsed rpdUsed tpmUsed tpdUsed inflightReq inflightTok billable = true) :
    rpmUsed + inflightReq + 1 <= rpmLimit ∧
    5 * (rpdUsed + inflightReq + 1) <= 4 * rpdLimit ∧
    5 * (tpmUsed + inflightTok + billable) <= 4 * tpmLimit ∧
    5 * (tpdUsed + inflightTok + billable) <= 4 * tpdLimit := by
  unfold admitFourAxisLock80 at hadm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hadm
  exact ⟨hadm.1.1.1, hadm.1.1.2, hadm.1.2, hadm.2⟩

theorem header_reconcile_clamped_bounded (limitHdr remHdr : Nat) :
    reconcileHeaderUsed limitHdr remHdr <= limitHdr ∧
    (limitHdr <= remHdr → reconcileHeaderUsed limitHdr remHdr = 0) ∧
    (remHdr <= limitHdr → reconcileHeaderUsed limitHdr remHdr = limitHdr - remHdr) := by
  unfold reconcileHeaderUsed
  refine ⟨Nat.sub_le _ _, ?_, ?_⟩
  · intro hge; rw [Nat.min_eq_left hge, Nat.sub_self]
  · intro hle; rw [Nat.min_eq_right hle]

theorem laplace_posterior_cross_monotone (s f : Nat) :
    (1 + s) * (2 + (s + 1) + f) < (1 + (s + 1)) * (2 + s + f) ∧
    (1 + s) * (2 + s + f) < (1 + s) * (2 + s + (f + 1)) := by
  constructor
  · have heq1 : 2 + (s + 1) + f = (2 + s + f) + 1 := by ac_rfl
    have heq2 : 1 + (s + 1) = (1 + s) + 1 := by ac_rfl
    rw [heq1, Nat.mul_add (1 + s) (2 + s + f) 1, Nat.mul_one]
    rw [heq2, Nat.add_mul (1 + s) 1 (2 + s + f), Nat.one_mul]
    apply Nat.add_lt_add_left
    have hlt : 1 + s < (1 + s) + 1 + f := by
      apply Nat.lt_of_lt_of_le (Nat.lt_succ_self (1 + s))
      exact Nat.le_add_right ((1 + s) + 1) f
    have heq3 : (1 + s) + 1 + f = 2 + s + f := by ac_rfl
    rwa [heq3] at hlt
  · have heq : 2 + s + (f + 1) = (2 + s + f) + 1 := by ac_rfl
    rw [heq, Nat.mul_add (1 + s) (2 + s + f) 1, Nat.mul_one]
    have hpos : 0 < 1 + s := Nat.add_pos_left (Nat.succ_pos 0) s
    exact Nat.lt_add_of_pos_right hpos

theorem missing_kota_durum_table_uses_ledger_fallback :
    resolvePg17QuotaSource false = .quotaLedger24hFallback := by
  rfl

theorem present_kota_durum_table_uses_primary :
    resolvePg17QuotaSource true = .kotaDurumTable := by
  rfl

theorem reweightedScore_strictly_drops_above_30pct
    (baseScore penalty s24 f24 : Nat)
    (hSample : 10 <= s24 + f24)
    (hCliff : 3 * (s24 + f24) < 10 * f24)
    (hPos : 0 < penalty)
    (hLe : penalty <= baseScore) :
    reweightedScore baseScore penalty s24 f24 < baseScore := by
  have hExc : exceeds30Pct24h s24 f24 = true := by
    simp [exceeds30Pct24h, hSample, hCliff]
  simp [reweightedScore, hExc]
  omega

theorem openrouter_strictly_dominates_degraded_groq
    (qGroq qOr relGroq relOr hrGroq hrOr sGroq24 fGroq24 sOr24 : Nat)
    (hSample : 10 <= sGroq24 + fGroq24)
    (hCliff : 3 * (sGroq24 + fGroq24) < 10 * fGroq24)
    (hQual : qGroq <= qOr + 1000)
    (hGroqRelCap : relGroq <= 10000)
    (hGroqHrCap : hrGroq <= 10000)
    (hOrRel : 8000 <= relOr)
    (hOrHr : 8000 <= hrOr) :
    providerScoreWith24hGuard qGroq relGroq hrGroq sGroq24 fGroq24 <
      providerScoreWith24hGuard qOr relOr hrOr sOr24 0 := by
  have hGroqExc : exceeds30Pct24h sGroq24 fGroq24 = true := by
    simp [exceeds30Pct24h, hSample, hCliff]
  have hOrHealthy : exceeds30Pct24h sOr24 0 = false := by
    simp [exceeds30Pct24h]
  simp [providerScoreWith24hGuard, reweightedScore, baseWhittleScoreBps, hGroqExc, hOrHealthy]
  omega

theorem zero_success_arm_quarantined (f7d : Nat) (hFail : 4 <= f7d) :
    betaPosteriorHealthy 0 f7d = false := by
  simp [betaPosteriorHealthy]
  omega

-- Uses `decide` strictly to check concrete 2026-12-04 PG17 `quota_ledger` counts.
theorem live_dec04_groq_triggers_and_openrouter_exempt :
    exceeds30Pct24h 25 14 = true ∧ exceeds30Pct24h 40 0 = false := by
  decide

#print axioms DriftWatch.HazardWhittleRolloverReaper.legacy_no_rollover_permanent_brick_vs_v2_recovery
#print axioms DriftWatch.HazardWhittleRolloverReaper.minute_rollover_preserves_daily_counters
#print axioms DriftWatch.HazardWhittleRolloverReaper.utc_day_rollover_resets_all_four_axes
#print axioms DriftWatch.HazardWhittleRolloverReaper.rollover_idempotent_same_timestamp
#print axioms DriftWatch.HazardWhittleRolloverReaper.reap_expired_lease_restores_exact_inflight
#print axioms DriftWatch.HazardWhittleRolloverReaper.reap_active_lease_preserves_reservation
#print axioms DriftWatch.HazardWhittleRolloverReaper.late_settle_after_reap_no_underflow
#print axioms DriftWatch.HazardWhittleRolloverReaper.four_axis_lock80_with_inflight_soundness
#print axioms DriftWatch.HazardWhittleRolloverReaper.header_reconcile_clamped_bounded
#print axioms DriftWatch.HazardWhittleRolloverReaper.laplace_posterior_cross_monotone
#print axioms DriftWatch.HazardWhittleRolloverReaper.missing_kota_durum_table_uses_ledger_fallback
#print axioms DriftWatch.HazardWhittleRolloverReaper.present_kota_durum_table_uses_primary
#print axioms DriftWatch.HazardWhittleRolloverReaper.reweightedScore_strictly_drops_above_30pct
#print axioms DriftWatch.HazardWhittleRolloverReaper.openrouter_strictly_dominates_degraded_groq
#print axioms DriftWatch.HazardWhittleRolloverReaper.zero_success_arm_quarantined
#print axioms DriftWatch.HazardWhittleRolloverReaper.live_dec04_groq_triggers_and_openrouter_exempt

end DriftWatch.HazardWhittleRolloverReaper
