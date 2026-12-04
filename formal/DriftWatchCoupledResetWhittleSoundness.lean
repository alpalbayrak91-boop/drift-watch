/-!
# IS-AMAHMUT-C22B7E (Bolum B): DriftWatch CoupledResetWhittle Hiyerarsik Kota Motoru Saglamlik Ispati
Dosya: `DriftWatchCoupledResetWhittleSoundness.lean`
Dayanak: BLG-AA095F8D, BLG-E01FE8CE, BLG-3A96A107 ve drift-watch PR #15 denetimi.
Derleme Kontrati: Pure-Init Lean 4 (`import` yok, `--trust=0 -DwarningAsError=true`, `0 sorry`,
sifir ozel aksiyom, sifir `Classical.choice`).
KURAL-3 ZORUNLU: Sifir ASCII-36 karakteri; tum parasal referanslar yalniz USD / micro_usd.

## NE KANITLAR
Bu dosya sonlu nokta `decide` ornekleri yerine evrensel (`forall` `Nat` / `Int` / `Bool` / `List Nat`)
yapisal degismezleri kanitlar:
1. `t01_parent_pool_capacity_conservation`: Ust havuz (`ParentPool`) kabul kosulu saglandiginda
   `sharedUsed + inflightSiblings + reqWeight <= sharedCap` kapasite korunumu evrensel olarak korunur.
2. `t02_parent_settle_restores_inflight_conservation`: Rezervasyon sonrasi uzlasmada (`actual <= reqWeight`)
   ucustaki yuk cikarildiginda ust ve alt havuz kapasite ust siniri hicbir alt-tasma olmadan korunur.
3. `t03_marginal_spillover_strictly_monotone_in_siblings`: Ucustaki kardes sayisi `s1 < s2` arttiginda
   ust havuz marjinal bulasma cezasi (`marginalSpilloverNum`) kesin olarak artar.
4. `t04_coupled_whittle_decreases_with_sibling_load`: Pozitif ust-havuz carpani (`1 <= lambdaParent`)
   ve pozitif istek agirligi altinda `s1 < s2` icin `coupledWhittleScore` kesin olarak duser;
   boylece kardes-kilit bulasmasi (BLG-AA095F8D) tesvikten dusurulur.
5. `t05_coupled_whittle_supermodular_quad_potential`: Ayrik marjinal bulasma terimi `2 * load + 1`,
   ust havuz karesel tikaniklik potansiyeli `(load + 1)^2 - load^2` farkina birebir esittir.
6. `t06_hard_spend_cap_circuit_fail_closed`: `netSpend + reserved + req > hardCap` oldugunda
   `gatedCoupledDecision` her zaman `hardCapCircuitOpenFloor` (`-1000000`) doner ve `isDispatchAllowed = false` olur.
7. `t07_zero_card_overage_invariant_preserved`: `isSpendAdmissible = true` ve `actual <= req` altinda
   hem rezervasyon aninda hem de uzlasma sonrasinda toplam harcama `hardCap` ust sinirini asla asmaz (`0 USD` kart asimi).
8. `t08_advance_ms_zero_idempotent`: `advanceQuotaWindowsMs st 0 = st` (0 ms ilerleme tam idempotenttir).
9. `t09_advance_ms_minute_rollover_prevents_starvation`: PR #15 onarimi — `60000 <= deltaMs` oldugunda
   dakika sayaclari (`rpmUsed`, `tpmUsed`) her zaman `0` degerine sifirlanir (pencere acligi imkansizdir).
10. `t10_advance_ms_day_rollover_resets_both_clocks`: PR #15 onarimi — `86400000 <= deltaMs` oldugunda
    hem dakika (`rpmUsed`, `tpmUsed`) hem gun (`rpdUsed`, `tpdUsed`) sayaclari `0` degerine sifirlanir.
11. `t11_minute_rollover_preserves_same_day_counters`: Dakika siniri gecilip gun siniri gecilmediginde
    dakika sayaclari sifirlanirken gunluk (`rpdUsed`, `tpdUsed`) birikim kayipsiz korunur.
12. `t12_sync_storm_penalty_nonneg_and_monotone_decay`: Senkron sifirlanma firtinasi cezasi her zaman
    negatif degildir (`0 <=`), sifirlanma sinirindan uzaklastikca (`d1 <= d2`) monoton azalir ve
    `syncGuardMs <= d2` bolgesinde tam `0` olur.
13. `t13_weyl_phase_separation_zero_collision`: `[0, windowMs)` icinde birbirinden farkli (`offsetA != offsetB`)
    faz ofsetine sahip iki kardes yuvanin faz-kaydirmali saat modlari `(nowMs + offset) % windowMs`
    hicbir `nowMs` aninda esit olamaz.
14. `t14_simultaneous_reset_collision_upper_bound_one`: Farkli faz ofsetli iki kardes yuva icin ayni
    milisaniyede sifirlanma carpismasi toplami her zaman `<= 1` ile ustten sinirlidir.
15. `t15_arbitrary_k_family_reset_collision_le_one`: Keyfi uzunluktaki (`K` kardesli `List Nat`)
    ciftler-arasi farkli faz ofsetli bir alt yuva ailesinde herhangi bir `nowMs` aninda eszamanli
    pencere sifirlanmasi yasayan kardes sayisi evrensel olarak en fazla `1` (`<= 1`) olur.

## NE KANITLAMAZ
- Surekli gercek sayili (`Real`) ustel/Weibull/Gamma dagilim integrallerini (`exp(-x)`, `tanh(x)`)
  Lean cekirdeginde modellemez; bu olasiliksal katman 480 saatlik (`N=200` CRN tohum) Python Monte Carlo
  simulasyonunda sayisal olarak dogrulanmistir.
- Dis API saglayicilarinin kapali kaynakli sunucu ici kuyruk zamanlayicilarini veya fiziksel ag
  gecikme dagilimlarini kanitlamaz; yalniz yerel yonlendiricinin deterministik durum gecislerini ve
  guvenlik/kapasite/harcama degismezlerini kanitlar.
-/

namespace DriftWatch.CoupledResetWhittle

def minuteWindowMs : Nat := 60000
def dayWindowMs : Nat := 86400000
def hardCapCircuitOpenFloor : Int := -1000000

/-- Ust havuz kapasite kabul kosulu -/
def admitParentPool (sharedUsed inflightSiblings reqWeight sharedCap : Nat) : Bool :=
  decide (sharedUsed + inflightSiblings + reqWeight ≤ sharedCap)

/-- Ust havuz marjinal kardes-bulasma payi: reqWeight * (sharedUsed + 2 * inflightSiblings + 1) -/
def marginalSpilloverNum (reqWeight sharedUsed inflightSiblings : Int) : Int :=
  reqWeight * (sharedUsed + 2 * inflightSiblings + 1)

/-- Senkron sifirlanma firtinasi cezasi -/
def syncStormPenalty (resetDeltaMs syncGuardMs : Int) : Int :=
  if resetDeltaMs < 0 then
    if 0 < syncGuardMs then syncGuardMs else 0
  else if resetDeltaMs < syncGuardMs then
    syncGuardMs - resetDeltaMs
  else
    0

/-- Eslesmis Whittle skoru: W_indiv - lambdaParent * spillover - muSync * syncPenalty -/
def coupledWhittleScore
    (wIndiv lambdaParent muSync reqWeight sharedUsed inflightSiblings resetDeltaMs syncGuardMs : Int) : Int :=
  wIndiv
    - lambdaParent * marginalSpilloverNum reqWeight sharedUsed inflightSiblings
    - muSync * syncStormPenalty resetDeltaMs syncGuardMs

/-- Hard-spend-cap (micro-USD) kabul kosulu -/
def isSpendAdmissible (netSpendMicroUsd reservedMicroUsd reqMicroUsd hardCapMicroUsd : Nat) : Bool :=
  decide (netSpendMicroUsd + reservedMicroUsd + reqMicroUsd ≤ hardCapMicroUsd)

/-- Hard-spend-cap sigortali karar skoru (HARD_CAP_CIRCUIT_OPEN = -1000000) -/
def gatedCoupledDecision
    (netSpendMicroUsd reservedMicroUsd reqMicroUsd hardCapMicroUsd rawCoupledScore : Int) : Int :=
  if hardCapMicroUsd < netSpendMicroUsd + reservedMicroUsd + reqMicroUsd then
    hardCapCircuitOpenFloor
  else
    rawCoupledScore

def isDispatchAllowed
    (netSpendMicroUsd reservedMicroUsd reqMicroUsd hardCapMicroUsd rawCoupledScore : Int) : Bool :=
  if hardCapMicroUsd < netSpendMicroUsd + reservedMicroUsd + reqMicroUsd then
    false
  else
    decide (0 < rawCoupledScore)

/-- PR #15 advance_ms onarimi icin cift pencereli kota durumu -/
structure DualWindowQuotaState where
  nowMs : Nat
  rpmUsed : Nat
  tpmUsed : Nat
  rpdUsed : Nat
  tpdUsed : Nat
  deriving DecidableEq, Repr

/-- Dakika (60,000 ms) ve gun (86,400,000 ms) sinirlarini denetleyen advance_ms gecisi -/
def advanceQuotaWindowsMs (st : DualWindowQuotaState) (deltaMs : Nat) : DualWindowQuotaState :=
  let nextMs := st.nowMs + deltaMs
  let minRolled := decide (st.nowMs / minuteWindowMs < nextMs / minuteWindowMs)
  let dayRolled := decide (st.nowMs / dayWindowMs < nextMs / dayWindowMs)
  { nowMs := nextMs
  , rpmUsed := if dayRolled || minRolled then 0 else st.rpmUsed
  , tpmUsed := if dayRolled || minRolled then 0 else st.tpmUsed
  , rpdUsed := if dayRolled then 0 else st.rpdUsed
  , tpdUsed := if dayRolled then 0 else st.tpdUsed }

/-- Faz-kaydirmali sifirlanma vurusu gostergesi (1 = tam sifirlanma milisaniyesi, 0 = degil) -/
def resetHitIndicator (nowMs offsetMs windowMs : Nat) : Nat :=
  match decide ((nowMs + offsetMs) % windowMs = 0) with
  | true => 1
  | false => 0

def AllNotEq (x : Nat) : List Nat → Prop
  | [] => True
  | y :: ys => x ≠ y ∧ AllNotEq x ys

def PairwiseDistinctBounded (windowMs : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => x < windowMs ∧ AllNotEq x xs ∧ PairwiseDistinctBounded windowMs xs

def countResetCollisions (nowMs windowMs : Nat) : List Nat → Nat
  | [] => 0
  | off :: rest => resetHitIndicator nowMs off windowMs + countResetCollisions nowMs windowMs rest

/-- Teorem 1: Ust havuz kapasite korunumu -/
theorem t01_parent_pool_capacity_conservation
    (sharedUsed inflightSiblings reqWeight sharedCap : Nat)
    (hAdmit : admitParentPool sharedUsed inflightSiblings reqWeight sharedCap = true) :
    sharedUsed + inflightSiblings + reqWeight ≤ sharedCap := by
  unfold admitParentPool at hAdmit
  exact of_decide_eq_true hAdmit

/-- Teorem 2: Rezervasyon sonrasi uzlasmada kapasite ust siniri korunumu -/
theorem t02_parent_settle_restores_inflight_conservation
    (used inflight reqWeight actualWeight cap : Nat)
    (hAdmit : admitParentPool used inflight reqWeight cap = true)
    (hSettleLe : actualWeight ≤ reqWeight) :
    (used + actualWeight) + ((inflight + reqWeight) - reqWeight) ≤ cap := by
  have hCap : used + inflight + reqWeight ≤ cap :=
    t01_parent_pool_capacity_conservation used inflight reqWeight cap hAdmit
  rw [Nat.add_sub_cancel inflight reqWeight]
  have hStep : used + actualWeight + inflight ≤ used + reqWeight + inflight :=
    Nat.add_le_add_right (Nat.add_le_add_left hSettleLe used) inflight
  have hComm : used + reqWeight + inflight = used + inflight + reqWeight := by
    rw [Nat.add_assoc, Nat.add_comm reqWeight inflight, ← Nat.add_assoc]
  rw [hComm] at hStep
  exact Nat.le_trans hStep hCap

/-- Teorem 3: Marjinal kardes-bulasma cezasinin ucustaki kardes sayisina gore kesin monotonlugu -/
theorem t03_marginal_spillover_strictly_monotone_in_siblings
    (reqWeight sharedUsed s1 s2 : Int)
    (hReq : 1 ≤ reqWeight)
    (hSib : s1 < s2) :
    marginalSpilloverNum reqWeight sharedUsed s1 <
      marginalSpilloverNum reqWeight sharedUsed s2 := by
  unfold marginalSpilloverNum
  have hReqPos : 0 < reqWeight := Int.lt_of_lt_of_le (by decide : (0 : Int) < 1) hReq
  have hTwoSib : 2 * s1 < 2 * s2 :=
    Int.mul_lt_mul_of_pos_left hSib (by decide : (0 : Int) < 2)
  have hInner : sharedUsed + 2 * s1 + 1 < sharedUsed + 2 * s2 + 1 :=
    Int.add_lt_add_right (Int.add_lt_add_left hTwoSib sharedUsed) 1
  exact Int.mul_lt_mul_of_pos_left hInner hReqPos

private theorem sub_lt_sub_right_int {a b : Int} (h : a < b) (c : Int) :
    a - c < b - c := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  exact Int.add_lt_add_right h (-c)

/-- Teorem 4: Ucustaki kardes yuku arttiginda eslesmis Whittle indeksinin kesin dususu -/
theorem t04_coupled_whittle_decreases_with_sibling_load
    (wIndiv lambdaParent muSync reqWeight sharedUsed s1 s2 resetDeltaMs syncGuardMs : Int)
    (hLam : 1 ≤ lambdaParent)
    (hReq : 1 ≤ reqWeight)
    (hSib : s1 < s2) :
    coupledWhittleScore wIndiv lambdaParent muSync reqWeight sharedUsed s2 resetDeltaMs syncGuardMs <
      coupledWhittleScore wIndiv lambdaParent muSync reqWeight sharedUsed s1 resetDeltaMs syncGuardMs := by
  unfold coupledWhittleScore
  have hLamPos : 0 < lambdaParent := Int.lt_of_lt_of_le (by decide : (0 : Int) < 1) hLam
  have hSpill :
      marginalSpilloverNum reqWeight sharedUsed s1 <
        marginalSpilloverNum reqWeight sharedUsed s2 :=
    t03_marginal_spillover_strictly_monotone_in_siblings reqWeight sharedUsed s1 s2 hReq hSib
  have hMul :
      lambdaParent * marginalSpilloverNum reqWeight sharedUsed s1 <
        lambdaParent * marginalSpilloverNum reqWeight sharedUsed s2 :=
    Int.mul_lt_mul_of_pos_left hSpill hLamPos
  have hNeg :
      -(lambdaParent * marginalSpilloverNum reqWeight sharedUsed s2) <
        -(lambdaParent * marginalSpilloverNum reqWeight sharedUsed s1) :=
    Int.neg_lt_neg hMul
  have hFirst :
      wIndiv - lambdaParent * marginalSpilloverNum reqWeight sharedUsed s2 <
        wIndiv - lambdaParent * marginalSpilloverNum reqWeight sharedUsed s1 := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    exact Int.add_lt_add_left hNeg wIndiv
  exact sub_lt_sub_right_int hFirst (muSync * syncStormPenalty resetDeltaMs syncGuardMs)

/-- Teorem 5: Karesel tikaniklik potansiyeli ayrik turev ozdesligi -/
theorem t05_coupled_whittle_supermodular_quad_potential (load : Int) :
    (load + 1) * (load + 1) - load * load = 2 * load + 1 := by
  have hExpand : (load + 1) * (load + 1) = (2 * load + 1) + load * load := by
    have hTwo : (2 : Int) * load = load + load := by
      have hc : (2 : Int) = 1 + 1 := by decide
      rw [hc, Int.add_mul, Int.one_mul]
    rw [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul, hTwo]
    simp only [Int.add_assoc, Int.add_left_comm, Int.add_comm]
  rw [hExpand]
  exact Int.add_sub_cancel (2 * load + 1) (load * load)

/-- Teorem 6: Hard-spend-cap asiminda fail-closed HARD_CAP_CIRCUIT_OPEN devre kesici -/
theorem t06_hard_spend_cap_circuit_fail_closed
    (netSpendMicroUsd reservedMicroUsd reqMicroUsd hardCapMicroUsd rawScore : Int)
    (hOver : hardCapMicroUsd < netSpendMicroUsd + reservedMicroUsd + reqMicroUsd) :
    gatedCoupledDecision netSpendMicroUsd reservedMicroUsd reqMicroUsd hardCapMicroUsd rawScore =
      hardCapCircuitOpenFloor ∧
    isDispatchAllowed netSpendMicroUsd reservedMicroUsd reqMicroUsd hardCapMicroUsd rawScore = false := by
  unfold gatedCoupledDecision isDispatchAllowed
  exact Decidable.byCases
    (fun h : hardCapMicroUsd < netSpendMicroUsd + reservedMicroUsd + reqMicroUsd => by
      simp only [h]
      exact ⟨rfl, rfl⟩)
    (fun hNot => absurd hOver hNot)

/-- Teorem 7: Rezervasyon ve uzlasma boyunca sifir kart asimi (0 USD overage) degismezi -/
theorem t07_zero_card_overage_invariant_preserved
    (netSpend reserved req actual hardCap : Nat)
    (hAdm : isSpendAdmissible netSpend reserved req hardCap = true)
    (hActualLe : actual ≤ req) :
    netSpend + (reserved + req) ≤ hardCap ∧
    (netSpend + actual) + reserved ≤ hardCap := by
  unfold isSpendAdmissible at hAdm
  have hBound : netSpend + reserved + req ≤ hardCap := of_decide_eq_true hAdm
  constructor
  · rw [← Nat.add_assoc]
    exact hBound
  · have hLe : netSpend + actual + reserved ≤ netSpend + req + reserved :=
      Nat.add_le_add_right (Nat.add_le_add_left hActualLe netSpend) reserved
    have hComm : netSpend + req + reserved = netSpend + reserved + req := by
      rw [Nat.add_assoc, Nat.add_comm req reserved, ← Nat.add_assoc]
    rw [hComm] at hLe
    exact Nat.le_trans hLe hBound

/-- Teorem 8: advance_ms(0) idempotentligi -/
theorem t08_advance_ms_zero_idempotent (st : DualWindowQuotaState) :
    advanceQuotaWindowsMs st 0 = st := by
  unfold advanceQuotaWindowsMs
  dsimp only
  rw [Nat.add_zero]
  have hMinFalse : decide (st.nowMs / minuteWindowMs < st.nowMs / minuteWindowMs) = false :=
    decide_eq_false (Nat.lt_irrefl (st.nowMs / minuteWindowMs))
  have hDayFalse : decide (st.nowMs / dayWindowMs < st.nowMs / dayWindowMs) = false :=
    decide_eq_false (Nat.lt_irrefl (st.nowMs / dayWindowMs))
  rw [hMinFalse, hDayFalse]
  cases st
  rfl

/-- Teorem 9: PR #15 onarimi — 60,000 ms ve uzeri ilerlemede dakika penceresi sifirlanir (aclik onleme) -/
theorem t09_advance_ms_minute_rollover_prevents_starvation
    (st : DualWindowQuotaState) (deltaMs : Nat)
    (hMinDelta : minuteWindowMs ≤ deltaMs) :
    (advanceQuotaWindowsMs st deltaMs).rpmUsed = 0 ∧
    (advanceQuotaWindowsMs st deltaMs).tpmUsed = 0 := by
  unfold advanceQuotaWindowsMs
  dsimp only
  have hAddLe : st.nowMs + minuteWindowMs ≤ st.nowMs + deltaMs :=
    Nat.add_le_add_left hMinDelta st.nowMs
  have hDivStep : (st.nowMs + minuteWindowMs) / minuteWindowMs = st.nowMs / minuteWindowMs + 1 :=
    Nat.add_div_right st.nowMs (by decide : 0 < minuteWindowMs)
  have hDivMono : (st.nowMs + minuteWindowMs) / minuteWindowMs ≤ (st.nowMs + deltaMs) / minuteWindowMs :=
    Nat.div_le_div_right hAddLe
  rw [hDivStep] at hDivMono
  have hMinTrue : decide (st.nowMs / minuteWindowMs < (st.nowMs + deltaMs) / minuteWindowMs) = true :=
    decide_eq_true hDivMono
  rw [hMinTrue, Bool.or_true]
  exact ⟨rfl, rfl⟩

/-- Teorem 10: PR #15 onarimi — 86,400,000 ms ve uzeri ilerlemede hem dakika hem gun penceresi sifirlanir -/
theorem t10_advance_ms_day_rollover_resets_both_clocks
    (st : DualWindowQuotaState) (deltaMs : Nat)
    (hDayDelta : dayWindowMs ≤ deltaMs) :
    (advanceQuotaWindowsMs st deltaMs).rpmUsed = 0 ∧
    (advanceQuotaWindowsMs st deltaMs).tpmUsed = 0 ∧
    (advanceQuotaWindowsMs st deltaMs).rpdUsed = 0 ∧
    (advanceQuotaWindowsMs st deltaMs).tpdUsed = 0 := by
  unfold advanceQuotaWindowsMs
  dsimp only
  have hAddLe : st.nowMs + dayWindowMs ≤ st.nowMs + deltaMs :=
    Nat.add_le_add_left hDayDelta st.nowMs
  have hDivStep : (st.nowMs + dayWindowMs) / dayWindowMs = st.nowMs / dayWindowMs + 1 :=
    Nat.add_div_right st.nowMs (by decide : 0 < dayWindowMs)
  have hDivMono : (st.nowMs + dayWindowMs) / dayWindowMs ≤ (st.nowMs + deltaMs) / dayWindowMs :=
    Nat.div_le_div_right hAddLe
  rw [hDivStep] at hDivMono
  have hDayTrue : decide (st.nowMs / dayWindowMs < (st.nowMs + deltaMs) / dayWindowMs) = true :=
    decide_eq_true hDivMono
  rw [hDayTrue, Bool.true_or]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Teorem 11: Ayni gun icindeki dakika gecisi gunluk sayaclari bozmaz -/
theorem t11_minute_rollover_preserves_same_day_counters
    (st : DualWindowQuotaState) (deltaMs : Nat)
    (hMinCross : st.nowMs / minuteWindowMs < (st.nowMs + deltaMs) / minuteWindowMs)
    (hSameDay : (st.nowMs + deltaMs) / dayWindowMs ≤ st.nowMs / dayWindowMs) :
    (advanceQuotaWindowsMs st deltaMs).rpmUsed = 0 ∧
    (advanceQuotaWindowsMs st deltaMs).tpmUsed = 0 ∧
    (advanceQuotaWindowsMs st deltaMs).rpdUsed = st.rpdUsed ∧
    (advanceQuotaWindowsMs st deltaMs).tpdUsed = st.tpdUsed := by
  unfold advanceQuotaWindowsMs
  dsimp only
  have hMinTrue : decide (st.nowMs / minuteWindowMs < (st.nowMs + deltaMs) / minuteWindowMs) = true :=
    decide_eq_true hMinCross
  have hDayFalse : decide (st.nowMs / dayWindowMs < (st.nowMs + deltaMs) / dayWindowMs) = false :=
    decide_eq_false (Nat.not_lt.mpr hSameDay)
  rw [hMinTrue, hDayFalse]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Teorem 12: Senkron sifirlanma firtinasi cezasinin negatif-olmamasi, monoton azalmasi ve sonumlenmesi -/
theorem t12_sync_storm_penalty_nonneg_and_monotone_decay
    (d1 d2 syncGuardMs : Int)
    (hd1 : 0 ≤ d1)
    (h12 : d1 ≤ d2) :
    0 ≤ syncStormPenalty d2 syncGuardMs ∧
    syncStormPenalty d2 syncGuardMs ≤ syncStormPenalty d1 syncGuardMs ∧
    (syncGuardMs ≤ d2 → syncStormPenalty d2 syncGuardMs = 0) := by
  have hd2 : 0 ≤ d2 := Int.le_trans hd1 h12
  have hNotNeg1 : ¬ (d1 < 0) := Int.not_lt.mpr hd1
  have hNotNeg2 : ¬ (d2 < 0) := Int.not_lt.mpr hd2
  unfold syncStormPenalty
  simp only [hNotNeg1, hNotNeg2]
  constructor
  · exact Decidable.byCases
      (fun hlt2G : d2 < syncGuardMs => by
        simp only [hlt2G]
        exact Int.sub_nonneg_of_le (Int.le_of_lt hlt2G))
      (fun hNot2G => by
        simp only [hNot2G]
        exact Int.le_refl 0)
  · constructor
    · exact Decidable.byCases
        (fun hlt2G : d2 < syncGuardMs => by
          have hlt1G : d1 < syncGuardMs := Int.lt_of_le_of_lt h12 hlt2G
          simp only [hlt2G, hlt1G]
          exact Int.sub_le_sub_left h12 syncGuardMs)
        (fun hNot2G => by
          simp only [hNot2G]
          exact Decidable.byCases
            (fun hlt1G : d1 < syncGuardMs => by
              simp only [hlt1G]
              exact Int.sub_nonneg_of_le (Int.le_of_lt hlt1G))
            (fun hNot1G => by
              simp only [hNot1G]
              exact Int.le_refl 0))
    · intro hGeGuard
      have hNot2G : ¬ (d2 < syncGuardMs) := Int.not_lt.mpr hGeGuard
      simp only [hNot2G]
      rfl

private theorem sub_window_mod_of_ge
    (r a w : Nat) (hr : r < w) (ha : a < w) (hGe : w ≤ r + a) :
    (r + a) % w = (r + a) - w := by
  rw [Nat.mod_eq_sub_mod hGe]
  have hSumLt : r + a < w + w := Nat.add_lt_add hr ha
  have hSubLt : (r + a) - w < w := Nat.sub_lt_left_of_lt_add hGe hSumLt
  exact Nat.mod_eq_of_lt hSubLt

private theorem shifted_clock_mod_reduce
    (nowMs a w : Nat) (ha : a < w) :
    (nowMs + a) % w = ((nowMs % w) + a) % w := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt ha]

/-- Teorem 13: Farkli faz ofsetli iki kardes yuvanin faz-kaydirmali mod saatleri hicbir anda cakisamaz -/
theorem t13_weyl_phase_separation_zero_collision
    (nowMs windowMs offsetA offsetB : Nat)
    (hWinPos : 0 < windowMs)
    (hA : offsetA < windowMs)
    (hB : offsetB < windowMs)
    (hNeq : offsetA ≠ offsetB) :
    (nowMs + offsetA) % windowMs ≠ (nowMs + offsetB) % windowMs := by
  intro hEq
  rw [shifted_clock_mod_reduce nowMs offsetA windowMs hA,
      shifted_clock_mod_reduce nowMs offsetB windowMs hB] at hEq
  have hr : nowMs % windowMs < windowMs := Nat.mod_lt nowMs hWinPos
  exact Decidable.byCases
    (fun hLtA : nowMs % windowMs + offsetA < windowMs =>
      Decidable.byCases
        (fun hLtB : nowMs % windowMs + offsetB < windowMs => by
          rw [Nat.mod_eq_of_lt hLtA, Nat.mod_eq_of_lt hLtB] at hEq
          exact hNeq (Nat.add_left_cancel hEq))
        (fun hNotLtB => by
          have hGeB : windowMs ≤ nowMs % windowMs + offsetB := Nat.le_of_not_lt hNotLtB
          rw [Nat.mod_eq_of_lt hLtA, sub_window_mod_of_ge (nowMs % windowMs) offsetB windowMs hr hB hGeB] at hEq
          have hRestore : (nowMs % windowMs + offsetA) + windowMs = nowMs % windowMs + offsetB := by
            rw [hEq]
            exact Nat.sub_add_cancel hGeB
          have hAssoc : nowMs % windowMs + (offsetA + windowMs) = nowMs % windowMs + offsetB := by
            rw [← Nat.add_assoc]
            exact hRestore
          have hOffEq : offsetA + windowMs = offsetB := Nat.add_left_cancel hAssoc
          have hGeWin : windowMs ≤ offsetB := by
            rw [← hOffEq]
            exact Nat.le_add_left windowMs offsetA
          exact Nat.not_lt.mpr hGeWin hB))
    (fun hNotLtA =>
      have hGeA : windowMs ≤ nowMs % windowMs + offsetA := Nat.le_of_not_lt hNotLtA
      Decidable.byCases
        (fun hLtB : nowMs % windowMs + offsetB < windowMs => by
          rw [sub_window_mod_of_ge (nowMs % windowMs) offsetA windowMs hr hA hGeA, Nat.mod_eq_of_lt hLtB] at hEq
          have hRestore : nowMs % windowMs + offsetA = (nowMs % windowMs + offsetB) + windowMs := by
            rw [← hEq]
            exact (Nat.sub_add_cancel hGeA).symm
          have hAssoc : nowMs % windowMs + offsetA = nowMs % windowMs + (offsetB + windowMs) := by
            rw [← Nat.add_assoc]
            exact hRestore
          have hOffEq : offsetA = offsetB + windowMs := Nat.add_left_cancel hAssoc
          have hGeWin : windowMs ≤ offsetA := by
            rw [hOffEq]
            exact Nat.le_add_left windowMs offsetB
          exact Nat.not_lt.mpr hGeWin hA)
        (fun hNotLtB => by
          have hGeB : windowMs ≤ nowMs % windowMs + offsetB := Nat.le_of_not_lt hNotLtB
          rw [sub_window_mod_of_ge (nowMs % windowMs) offsetA windowMs hr hA hGeA,
              sub_window_mod_of_ge (nowMs % windowMs) offsetB windowMs hr hB hGeB] at hEq
          have hSumEq : nowMs % windowMs + offsetA = nowMs % windowMs + offsetB := by
            calc
              nowMs % windowMs + offsetA = ((nowMs % windowMs + offsetA) - windowMs) + windowMs :=
                (Nat.sub_add_cancel hGeA).symm
              _ = ((nowMs % windowMs + offsetB) - windowMs) + windowMs := by rw [hEq]
              _ = nowMs % windowMs + offsetB := Nat.sub_add_cancel hGeB
          exact hNeq (Nat.add_left_cancel hSumEq)))

private theorem hit_indicator_zero_of_ne
    {nowMs off windowMs : Nat} (hne : (nowMs + off) % windowMs ≠ 0) :
    resetHitIndicator nowMs off windowMs = 0 := by
  unfold resetHitIndicator
  rw [decide_eq_false hne]

private theorem hit_indicator_one_of_eq
    {nowMs off windowMs : Nat} (heq : (nowMs + off) % windowMs = 0) :
    resetHitIndicator nowMs off windowMs = 1 := by
  unfold resetHitIndicator
  rw [decide_eq_true heq]

private theorem hit_indicator_le_one (nowMs off windowMs : Nat) :
    resetHitIndicator nowMs off windowMs ≤ 1 := by
  exact Decidable.byCases
    (fun heq : (nowMs + off) % windowMs = 0 => by
      rw [hit_indicator_one_of_eq heq]
      exact Nat.le_refl 1)
    (fun hne => by
      rw [hit_indicator_zero_of_ne hne]
      decide)

/-- Teorem 14: Iki kardes yuva icin anlik sifirlanma carpismasi ust siniri <= 1 -/
theorem t14_simultaneous_reset_collision_upper_bound_one
    (nowMs windowMs offsetA offsetB : Nat)
    (hWinPos : 0 < windowMs)
    (hA : offsetA < windowMs)
    (hB : offsetB < windowMs)
    (hNeq : offsetA ≠ offsetB) :
    resetHitIndicator nowMs offsetA windowMs + resetHitIndicator nowMs offsetB windowMs ≤ 1 := by
  exact Decidable.byCases
    (fun hZeroA : (nowMs + offsetA) % windowMs = 0 => by
      have hNeB : (nowMs + offsetB) % windowMs ≠ 0 := by
        intro hZeroB
        have hSame : (nowMs + offsetA) % windowMs = (nowMs + offsetB) % windowMs := by
          rw [hZeroA, hZeroB]
        exact t13_weyl_phase_separation_zero_collision nowMs windowMs offsetA offsetB hWinPos hA hB hNeq hSame
      rw [hit_indicator_one_of_eq hZeroA, hit_indicator_zero_of_ne hNeB]
      decide)
    (fun hNeA => by
      rw [hit_indicator_zero_of_ne hNeA, Nat.zero_add]
      exact hit_indicator_le_one nowMs offsetB windowMs)

private theorem count_zero_when_head_hits
    (nowMs windowMs x : Nat) (xs : List Nat)
    (hWinPos : 0 < windowMs)
    (hx : x < windowMs)
    (hHitX : (nowMs + x) % windowMs = 0)
    (hAllNeq : AllNotEq x xs)
    (hPair : PairwiseDistinctBounded windowMs xs) :
    countResetCollisions nowMs windowMs xs = 0 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rcases hAllNeq with ⟨hxy, hAllRest⟩
    rcases hPair with ⟨hy, _, hPairRest⟩
    unfold countResetCollisions
    have hModNeq : (nowMs + x) % windowMs ≠ (nowMs + y) % windowMs :=
      t13_weyl_phase_separation_zero_collision nowMs windowMs x y hWinPos hx hy hxy
    have hNeY : (nowMs + y) % windowMs ≠ 0 := by
      intro hZeroY
      exact hModNeq (by rw [hHitX, hZeroY])
    rw [hit_indicator_zero_of_ne hNeY, Nat.zero_add]
    exact ih hAllRest hPairRest

/-- Teorem 15: Keyfi K kardesli faz-kaydirmali alt yuva ailesinde anlik sifirlanma carpismasi <= 1 -/
theorem t15_arbitrary_k_family_reset_collision_le_one
    (nowMs windowMs : Nat) (offsets : List Nat)
    (hWinPos : 0 < windowMs)
    (hDistinct : PairwiseDistinctBounded windowMs offsets) :
    countResetCollisions nowMs windowMs offsets ≤ 1 := by
  induction offsets with
  | nil =>
    unfold countResetCollisions
    decide
  | cons x xs ih =>
    rcases hDistinct with ⟨hx, hAllNeq, hPairRest⟩
    unfold countResetCollisions
    exact Decidable.byCases
      (fun hHitX : (nowMs + x) % windowMs = 0 => by
        have hRestZero : countResetCollisions nowMs windowMs xs = 0 :=
          count_zero_when_head_hits nowMs windowMs x xs hWinPos hx hHitX hAllNeq hPairRest
        rw [hit_indicator_one_of_eq hHitX, hRestZero]
        decide)
      (fun hNeX => by
        rw [hit_indicator_zero_of_ne hNeX, Nat.zero_add]
        exact ih hPairRest)

#print axioms t01_parent_pool_capacity_conservation
#print axioms t02_parent_settle_restores_inflight_conservation
#print axioms t03_marginal_spillover_strictly_monotone_in_siblings
#print axioms t04_coupled_whittle_decreases_with_sibling_load
#print axioms t05_coupled_whittle_supermodular_quad_potential
#print axioms t06_hard_spend_cap_circuit_fail_closed
#print axioms t07_zero_card_overage_invariant_preserved
#print axioms t08_advance_ms_zero_idempotent
#print axioms t09_advance_ms_minute_rollover_prevents_starvation
#print axioms t10_advance_ms_day_rollover_resets_both_clocks
#print axioms t11_minute_rollover_preserves_same_day_counters
#print axioms t12_sync_storm_penalty_nonneg_and_monotone_decay
#print axioms t13_weyl_phase_separation_zero_collision
#print axioms t14_simultaneous_reset_collision_upper_bound_one
#print axioms t15_arbitrary_k_family_reset_collision_le_one

end DriftWatch.CoupledResetWhittle
