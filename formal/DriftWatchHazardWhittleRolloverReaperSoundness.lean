/- 
SPDX-FileCopyrightText: 2026 Alp Albayrak
SPDX-License-Identifier: MIT

DriftWatchHazardWhittleRolloverReaperSoundness.lean

NE KANITLAR / WHAT THIS FILE PROVES (10 Evrensel Nat/Bool Teoremi, 0 sorryAx, 0 Classical.choice):
1. `legacy_no_rollover_permanent_brick_vs_v2_recovery`: Evrensel olarak `rpmLimit <= st.rpmUsed` ve `1 <= rpmLimit`
   iken pencere sifirlamasi olmayan v1 yonlendirici tum gelecek `nowMs` anlarinda `false` donerek saglayiciyi kalici
   olarak kilitler; v2 `rolloverFourAxis` ise `st.minEpoch < nowMs / 60000` oldugunda `inflightReq = 0` altinda
   dakikalik ekseni sifirlayip kabul yetenegini geri kazandirir.
2. `minute_rollover_preserves_daily_counters`: Gun degismeden (`nowMs / 86400000 <= st.dayEpoch`) yeni dakikaya
   (`st.minEpoch < nowMs / 60000`) gecildiginde `rpmUsed` ve `tpmUsed` sifirlanirken gunluk `rpdUsed` ve `tpdUsed`
   sayaclari tam korunur (gun ortasi kota hafiza kaybi onlenir).
3. `utc_day_rollover_resets_all_four_axes`: Yeni UTC gunune (`st.dayEpoch < nowMs / 86400000`) gecildiginde dort
   eksenin tamami `(0, 0, 0, 0)` olarak sifirlanir ve hem `minEpoch` hem `dayEpoch` guncellenir.
4. `rollover_idempotent_same_timestamp`: Her `st : FourAxisState` ve `nowMs : Nat` icin ayni zaman damgasinda
   ardisik iki `rolloverFourAxis` cagrisi tam idempotenttir (`f (f st t) t = f st t`).
5. `reap_expired_lease_restores_exact_inflight`: `createdMs + ttlMs <= nowMs` kosulunda suresi dolan ucus-ici
   (inflight) kiranin temizlenmesi `inflightReq` ve `inflightTok` degerlerini tam olarak rezervasyon oncesi
   seviyesine dondurur.
6. `reap_active_lease_preserves_reservation`: Kira suresi dolmamisken (`nowMs < createdMs + ttlMs`)
   temizleyici aktif rezervasyonu `(baseReq + 1, baseTok + tok)` degistirmeden korur.
7. `late_settle_after_reap_no_underflow`: Temizlenmis (`alreadySettledOrReaped = true`) bir kira icin gec gelen
   `settle` cagrisi baska bir iscinin aktif `inflightReq` veya `inflightTok` bakiyesini dusmez (cifte dusum engeli).
8. `four_axis_lock80_with_inflight_soundness`: `admitFourAxisLock80` `true` dondugunde ucus-ici yuk dahil
   `rpm <= rpmLimit`, `5 * rpd <= 4 * rpdLimit`, `5 * tpm <= 4 * tpmLimit`, `5 * tpd <= 4 * tpdLimit` saglanir.
9. `header_reconcile_clamped_bounded`: Baslik mutabakati `limitHdr - min limitHdr remHdr` sirasiz yanitlarda
   (`limitHdr <= remHdr`) alt-tasmayi onleyerek `0` verir ve her zaman `<= limitHdr` sinirini korur.
10. `laplace_posterior_cross_monotone`: Her `s f : Nat` icin Beta(1,1) sonsal ortalamasinin capraz carpimda
    basarida kesin artan (`(1 + s) * (2 + (s + 1) + f) < (1 + (s + 1)) * (2 + s + f)`) ve hatada kesin azalan
    (`(1 + s) * (2 + s + f) < (1 + s) * (2 + s + (f + 1))`) oldugu kanitlanir.

NE KANITLAMAZ / WHAT THIS FILE DOES NOT PROVE:
- Ag gecikmesi dagilimini, TLS kopmalarini veya saglayicinin sunucu tarafindaki gizli alt-kota degisikliklerini
  modellemez; canli PG17 `alplab_runtime.quota_ledger` tekrari ve uctan uca `ai_router.py` kaskadi Python test
  paketinde ayrica dogrulanir. Bu dosyada sonlu nokta kontrolu (decide ile sayi denemesi) genel kanit yerine kullanilmamistir.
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

/-- Legacy v1 advance: never resets rpmUsed/tpmUsed/rpdUsed/tpdUsed across minute or day boundaries. -/
def legacyAdvanceState (st : FourAxisState) (_nowMs : Nat) : FourAxisState := st

/-- v2 dual-horizon rollover: 60,000 ms minute window + 86,400,000 ms UTC day window. -/
def rolloverFourAxis (st : FourAxisState) (nowMs : Nat) : FourAxisState :=
  if decide (st.dayEpoch < nowMs / 86400000) then
    { rpmUsed := 0, rpdUsed := 0, tpmUsed := 0, tpdUsed := 0, minEpoch := nowMs / 60000, dayEpoch := nowMs / 86400000 }
  else if decide (st.minEpoch < nowMs / 60000) then
    { st with rpmUsed := 0, tpmUsed := 0, minEpoch := nowMs / 60000 }
  else
    st

/-- Minute-axis admission check including active inflight requests. -/
def admitMinuteRpm (rpmUsed inflightReq rpmLimit : Nat) : Bool :=
  decide (rpmUsed + inflightReq + 1 <= rpmLimit)

/-- Full 4-axis Lock-80 admission check with active inflight requests and tokens. -/
def admitFourAxisLock80
    (rpmLimit rpdLimit tpmLimit tpdLimit rpmUsed rpdUsed tpmUsed tpdUsed inflightReq inflightTok billable : Nat) : Bool :=
  decide (rpmUsed + inflightReq + 1 <= rpmLimit) &&
  decide (5 * (rpdUsed + inflightReq + 1) <= 4 * rpdLimit) &&
  decide (5 * (tpmUsed + inflightTok + billable) <= 4 * tpmLimit) &&
  decide (5 * (tpdUsed + inflightTok + billable) <= 4 * tpdLimit)

/-- Reap a single inflight lease if `createdMs + ttlMs <= nowMs`, returning `(newInflightReq, newInflightTok, reaped)`. -/
def reapSingleLease
    (inflightReq inflightTok reservedTok createdMs ttlMs nowMs : Nat) : Nat × Nat × Bool :=
  if decide (createdMs + ttlMs <= nowMs) then
    (inflightReq - 1, inflightTok - reservedTok, true)
  else
    (inflightReq, inflightTok, false)

/-- Safe settle inflight release guarded by `alreadySettledOrReaped`. -/
def settleInflightRelease
    (inflightReq inflightTok reservedTok : Nat) (alreadySettledOrReaped : Bool) : Nat × Nat :=
  if alreadySettledOrReaped then
    (inflightReq, inflightTok)
  else
    (inflightReq - 1, inflightTok - reservedTok)

/-- Clamped header usage reconciliation `limit - min(limit, remaining)`. -/
def reconcileHeaderUsed (limitHdr remHdr : Nat) : Nat :=
  limitHdr - min limitHdr remHdr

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

end DriftWatch.HazardWhittleRolloverReaper
