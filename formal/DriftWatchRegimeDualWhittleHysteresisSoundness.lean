-- SPDX-FileCopyrightText: 2026 Alp Albayrak
-- SPDX-License-Identifier: MIT
/-
  DriftWatchRegimeDualWhittleHysteresisSoundness.lean
  Tarih: 2026-12-04
  Proje: AlpLab KONU-5-FIRSAT-KOTA-RADARI (IS-AMAHMUT-2C0748)
  Derleme: lean --trust=0 -DwarningAsError=true formal/DriftWatchRegimeDualWhittleHysteresisSoundness.lean
  KURAL-3: Tum parasal referanslar yalniz USD cinsindendir (sifir ASCII-36 bayt).

  KANIT KURALI (b) — ACIK KAPSAM VE SINIR BEYANI:
  (i) BU DOSYA NEYI KANITLAR:
      1. Geometrik HTTP 429 kilitlenmeli (olasilik h/S, kilit suresi L adim, ceza c429)
         Rejim-Uyarli Ikili Whittle (RADW) indeks payinin h = 0 altinda BLG-AA095F8D
         kesikli Whittle indeksine tam indirgendigini (T1).
      2. RADW indeksinin m -> m + 1 birinci farkinin tam cebirsel carpanlara ayrisimini:
         radw(m+1) - radw(m) = ((S - h)*(m + 1) + h*L) * (2*Vt(m+1) - Vt(m) - Vt(m+2)) (T2),
         ve her kesikli-icbukey (discrete-concave) yenileme potansiyeli Vt icin m'de
         evrensel azalmayan monotonlugunu / Whittle-indekslenebilirligini (T3).
      3. Sifir yasta (m = 0) Vt(0) = 0 iken h >= 1, L >= 1, Vt(1) >= 1, c429 >= 0 altinda
         RADW indeksinin kesin negatif (radw(0) < 0) oldugunu, boylece BLG-AA095F8D
         Rejim-4'teki erken/bos kota yakimini deterministik olarak engelledigini (T4),
         ve c429 cezasinda kesin azalan monotonlugunu (T5).
      4. Schmitt-tetikleyicili (thetaLow < thetaHigh) rejim histerezisinin olu-bant
         (thetaLow < h < thetaHigh) icinde durumu tam korudugunu (T6) ve olu-bant icindeki
         keyfi uzunluklu titresim dizilerinde 0 rejim sicramasi (sifir chattering) urettigini (T7).
      5. 2026 sunucusuz veri/gozlemlenebilirlik ve acik kaynak guvenlik yama sinirlarini:
         Neon Kasim 2026 20 GiB hesap-geneli depolama tavaninin n >= 21 projede proje-basi
         toplamdan kesin kucuk oldugunu (T8), Langfuse 1 + obs + scores gozlem carpani
         amplifikasyonunu (T9), 5-yuvali supermoduler kapi karisik ikinci farklarini
         (+14, +12, +10 bps, T10), fail-closed kapi sinirlarini (T11) ve >= 30 gun
         birlesme suresi + 2x/3x tavan sinirlarini (T12).
         Hicbir teoremde decide, sorry veya sorryAx kullanilmamistir.
  (ii) BU DOSYA NEYI KANITLAMAZ:
      1. Gercek ag uzerindeki dis API HTTP 429 varislarinin bagimsiz ve ayni dagilimli
         (i.i.d. Geometrik) oldugunu veya Weibull yasam suresi dagilimini kanitlamaz.
      2. Dis degerlendirme panellerinin oznel sonuclarini veya gelecekteki
         saglayici fiyat degisikliklerini kanitlamaz.
-/

namespace DriftWatch.RegimeDualWhittleHysteresis

def blgDiscreteWhittleNum (Vm Vm1 : Int) (m : Nat) : Int :=
  Vm - (m : Int) * (Vm1 - Vm)

def radwWhittleNum (S h L : Nat) (Vt_m Vt_m1 c429 : Int) (m : Nat) : Int :=
  let a : Int := (S : Int) - (h : Int)
  let effDenom : Int := a * (m : Int) + (h : Int) * (L : Int)
  a * Vt_m - (h : Int) * c429 - effDenom * (Vt_m1 - Vt_m)

theorem t1_radw_zero_hazard_reduces_to_blg_aa095f8d
    (S L : Nat) (Vt_m Vt_m1 c429 : Int) (m : Nat) :
    radwWhittleNum S 0 L Vt_m Vt_m1 c429 m =
      (S : Int) * blgDiscreteWhittleNum Vt_m Vt_m1 m := by
  unfold radwWhittleNum blgDiscreteWhittleNum
  dsimp
  simp only [Int.sub_zero, Int.zero_mul, Int.add_zero, Int.mul_sub, Int.mul_assoc]

theorem t2_radw_first_difference_factorization
    (S h L : Nat) (Vt_m Vt_m1 Vt_m2 c429 : Int) (m : Nat) :
    radwWhittleNum S h L Vt_m1 Vt_m2 c429 (m + 1) -
      radwWhittleNum S h L Vt_m Vt_m1 c429 m =
      (((S : Int) - (h : Int)) * ((m : Int) + 1) + (h : Int) * (L : Int)) *
        ((Vt_m1 - Vt_m) - (Vt_m2 - Vt_m1)) := by
  unfold radwWhittleNum
  dsimp
  generalize ((S : Int) - (h : Int)) = a
  generalize (h : Int) * (L : Int) = b
  generalize (h : Int) * c429 = hc
  have h_am1 : a * ((m : Int) + 1) = a * (m : Int) + a := by
    rw [Int.mul_add, Int.mul_one]
  rw [h_am1]
  generalize a * (m : Int) = am
  have h_vdiff : a * Vt_m1 - a * Vt_m = a * (Vt_m1 - Vt_m) := by
    rw [Int.mul_sub]
  generalize (Vt_m1 - Vt_m) = d0 at h_vdiff ⊢
  generalize (Vt_m2 - Vt_m1) = d1
  simp only [Int.add_mul, Int.mul_sub]
  omega

theorem t3_radw_whittle_indexability_monotone
    (S h L : Nat) (Vt_m Vt_m1 Vt_m2 c429 : Int) (m : Nat)
    (hh : h ≤ S)
    (hconc : Vt_m2 - Vt_m1 ≤ Vt_m1 - Vt_m) :
    radwWhittleNum S h L Vt_m Vt_m1 c429 m ≤
      radwWhittleNum S h L Vt_m1 Vt_m2 c429 (m + 1) := by
  have hdiff := t2_radw_first_difference_factorization S h L Vt_m Vt_m1 Vt_m2 c429 m
  have ha : (0 : Int) ≤ (S : Int) - (h : Int) := by omega
  have hm : (0 : Int) ≤ (m : Int) + 1 := by omega
  have hhl : (0 : Int) ≤ (h : Int) * (L : Int) := by
    exact Int.mul_nonneg (Int.natCast_nonneg h) (Int.natCast_nonneg L)
  have ham : (0 : Int) ≤ ((S : Int) - (h : Int)) * ((m : Int) + 1) :=
    Int.mul_nonneg ha hm
  have hleft : (0 : Int) ≤ ((S : Int) - (h : Int)) * ((m : Int) + 1) + (h : Int) * (L : Int) := by
    omega
  have hright : (0 : Int) ≤ (Vt_m1 - Vt_m) - (Vt_m2 - Vt_m1) := by omega
  have hprod : (0 : Int) ≤
      (((S : Int) - (h : Int)) * ((m : Int) + 1) + (h : Int) * (L : Int)) *
        ((Vt_m1 - Vt_m) - (Vt_m2 - Vt_m1)) :=
    Int.mul_nonneg hleft hright
  omega

theorem t4_radw_zero_age_strictly_negative_under_429
    (S h L : Nat) (Vt_1 c429 : Int)
    (hh : 1 ≤ h)
    (hL : 1 ≤ L)
    (hv1 : 1 ≤ Vt_1)
    (hc : 0 ≤ c429) :
    radwWhittleNum S h L 0 Vt_1 c429 0 < 0 := by
  unfold radwWhittleNum
  dsimp
  simp only [Int.mul_zero, Int.zero_add, Int.sub_zero]
  have hhc : (0 : Int) ≤ (h : Int) * c429 :=
    Int.mul_nonneg (Int.natCast_nonneg h) hc
  have _hh1 : (1 : Int) ≤ (h : Int) := by omega
  have _hL1 : (1 : Int) ≤ (L : Int) := by omega
  have _hhl : (1 : Int) ≤ (h : Int) * (L : Int) := by
    have h0 : (0 : Int) ≤ ((h : Int) - 1) * ((L : Int) - 1) :=
      Int.mul_nonneg (by omega) (by omega)
    simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one] at h0
    omega
  have _hprod : (1 : Int) ≤ ((h : Int) * (L : Int)) * Vt_1 := by
    have h0 : (0 : Int) ≤ (((h : Int) * (L : Int)) - 1) * (Vt_1 - 1) :=
      Int.mul_nonneg (by omega) (by omega)
    simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one] at h0
    omega
  omega

theorem t5_radw_monotone_decreasing_in_c429
    (S h L : Nat) (Vt_m Vt_m1 c1 c2 : Int) (m : Nat)
    (hh : 1 ≤ h)
    (hc : c1 < c2) :
    radwWhittleNum S h L Vt_m Vt_m1 c2 m <
      radwWhittleNum S h L Vt_m Vt_m1 c1 m := by
  unfold radwWhittleNum
  dsimp
  have hpos : (1 : Int) ≤ (h : Int) * c2 - (h : Int) * c1 := by
    have h0 : (0 : Int) ≤ ((h : Int) - 1) * ((c2 - c1) - 1) :=
      Int.mul_nonneg (by omega) (by omega)
    simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one] at h0
    omega
  omega

def schmittStep (thetaLow thetaHigh : Nat) (guarded : Bool) (hBps : Nat) : Bool :=
  if guarded then
    if hBps ≤ thetaLow then false else true
  else
    if thetaHigh ≤ hBps then true else false

theorem t6_schmitt_deadband_state_preservation
    (thetaLow thetaHigh hBps : Nat) (guarded : Bool)
    (hlo : thetaLow < hBps)
    (hhi : hBps < thetaHigh) :
    schmittStep thetaLow thetaHigh guarded hBps = guarded := by
  unfold schmittStep
  cases guarded <;> simp <;> omega

def schmittFlips (thetaLow thetaHigh : Nat) : Bool → List Nat → Nat
  | _, [] => 0
  | g, x :: xs =>
    let g' := schmittStep thetaLow thetaHigh g x
    (if g' == g then 0 else 1) + schmittFlips thetaLow thetaHigh g' xs

def InDeadband (thetaLow thetaHigh : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => (thetaLow < x ∧ x < thetaHigh) ∧ InDeadband thetaLow thetaHigh xs

theorem t7_schmitt_anti_chatter_n_steps
    (thetaLow thetaHigh : Nat) (g : Bool) (xs : List Nat)
    (hdb : InDeadband thetaLow thetaHigh xs) :
    schmittFlips thetaLow thetaHigh g xs = 0 := by
  induction xs generalizing g with
  | nil => rfl
  | cons x rest ih =>
    unfold InDeadband at hdb
    have hpres : schmittStep thetaLow thetaHigh g x = g :=
      t6_schmitt_deadband_state_preservation thetaLow thetaHigh x g hdb.1.1 hdb.1.2
    unfold schmittFlips
    dsimp
    rw [hpres]
    have hbeq : (g == g) = true := by cases g <;> rfl
    rw [hbeq]
    simp [ih g hdb.2]

def neonAccountCapMib (nProjects : Nat) : Nat :=
  if nProjects * 1024 ≤ 20480 then nProjects * 1024 else 20480

theorem t8_neon_nov2026_account_cap_trap
    (nProjects : Nat) (hn : 21 ≤ nProjects) :
    neonAccountCapMib nProjects = 20480 ∧
    neonAccountCapMib nProjects < nProjects * 1024 := by
  unfold neonAccountCapMib
  have hgt : ¬ (nProjects * 1024 ≤ 20480) := by omega
  simp [hgt]
  omega

def langfuseBillableUnits (traces obsPerTrace scoresPerTrace : Nat) : Nat :=
  traces * (1 + obsPerTrace + scoresPerTrace)

theorem t9_langfuse_observation_fanout_amplification
    (traces obsPerTrace scoresPerTrace : Nat)
    (ht : 1 ≤ traces)
    (hfan : 1 ≤ obsPerTrace + scoresPerTrace) :
    traces < langfuseBillableUnits traces obsPerTrace scoresPerTrace ∧
    langfuseBillableUnits traces 10 2 = 13 * traces := by
  unfold langfuseBillableUnits
  apply And.intro
  · rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have hpos : 1 ≤ traces * obsPerTrace + traces * scoresPerTrace := by
      have hmul : 1 * 1 ≤ traces * (obsPerTrace + scoresPerTrace) :=
        Nat.mul_le_mul ht hfan
      rw [Nat.mul_add] at hmul
      omega
    omega
  · omega

def serverlessObsGatePoly (b0 b1 b2 s : Int) : Int :=
  600 + 200 * b0 + 210 * b1 + 220 * b2
    + 14 * (b0 * b1) + 12 * (b1 * b2) + 10 * (b0 * b2) - 290 * s

theorem t10_supermodular_gate_mixed_differences
    (b0 b1 b2 s : Int) :
    serverlessObsGatePoly (b0 + 1) (b1 + 1) b2 s - serverlessObsGatePoly (b0 + 1) b1 b2 s
      - serverlessObsGatePoly b0 (b1 + 1) b2 s + serverlessObsGatePoly b0 b1 b2 s = 14 ∧
    serverlessObsGatePoly b0 (b1 + 1) (b2 + 1) s - serverlessObsGatePoly b0 (b1 + 1) b2 s
      - serverlessObsGatePoly b0 b1 (b2 + 1) s + serverlessObsGatePoly b0 b1 b2 s = 12 ∧
    serverlessObsGatePoly (b0 + 1) b1 (b2 + 1) s - serverlessObsGatePoly (b0 + 1) b1 b2 s
      - serverlessObsGatePoly b0 b1 (b2 + 1) s + serverlessObsGatePoly b0 b1 b2 s = 10 := by
  unfold serverlessObsGatePoly
  simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
  omega

def serverlessObsGateBps (b0 b1 b2 cardOk s : Nat) : Int :=
  if cardOk ≠ 1 then -29000
  else if b2 < 2 then -28000
  else if s ≥ 3 then -27000
  else serverlessObsGatePoly (b0 : Int) (b1 : Int) (b2 : Int) (s : Int)

theorem t11_gate_fail_closed_boundaries
    (b0 b1 b2 cardOk s : Nat) :
    (cardOk ≠ 1 → serverlessObsGateBps b0 b1 b2 cardOk s = -29000) ∧
    (cardOk = 1 ∧ b2 < 2 → serverlessObsGateBps b0 b1 b2 cardOk s = -28000) ∧
    (cardOk = 1 ∧ 2 ≤ b2 ∧ 3 ≤ s → serverlessObsGateBps b0 b1 b2 cardOk s = -27000) ∧
    (cardOk = 1 ∧ 2 ≤ b2 ∧ b2 ≤ 10 ∧ b0 ≤ 10 ∧ b1 ≤ 10 ∧ s ≤ 2 →
      460 ≤ serverlessObsGateBps b0 b1 b2 cardOk s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hc; unfold serverlessObsGateBps; simp [hc]
  · intro ⟨hc, hb2⟩; subst hc; unfold serverlessObsGateBps; simp [hb2]
  · intro ⟨hc, hb2, hs⟩
    subst hc
    unfold serverlessObsGateBps
    have hnb2 : ¬ (b2 < 2) := by omega
    simp [hnb2, hs]
  · intro ⟨hc, hb2, hb2u, hb0u, hb1u, hs⟩
    subst hc
    unfold serverlessObsGateBps serverlessObsGatePoly
    have hnb2 : ¬ (b2 < 2) := by omega
    have hns : ¬ (s ≥ 3) := by omega
    simp [hnb2, hns]
    have hb0_nn : (0 : Int) ≤ (b0 : Int) := Int.natCast_nonneg b0
    have hb1_nn : (0 : Int) ≤ (b1 : Int) := Int.natCast_nonneg b1
    have hb2_nn : (0 : Int) ≤ (b2 : Int) := Int.natCast_nonneg b2
    have _hm01 : (0 : Int) ≤ (b0 : Int) * (b1 : Int) := Int.mul_nonneg hb0_nn hb1_nn
    have _hm12 : (0 : Int) ≤ (b1 : Int) * (b2 : Int) := Int.mul_nonneg hb1_nn hb2_nn
    have _hm02 : (0 : Int) ≤ (b0 : Int) * (b2 : Int) := Int.mul_nonneg hb0_nn hb2_nn
    have _ := hb0u; have _ := hb1u; have _ := hb2u
    omega

def patchRewardCapUsd (baseTier1Usd daysSinceMerge multKind : Nat) : Nat :=
  if daysSinceMerge < 30 then 0
  else if baseTier1Usd > 15000 then 0
  else if multKind = 3 then 3 * baseTier1Usd
  else if multKind = 2 then 2 * baseTier1Usd
  else baseTier1Usd

theorem t12_patch_reward_multiplier_bounds
    (baseUsd days mult : Nat)
    (hbase : baseUsd ≤ 15000) :
    (days < 30 → patchRewardCapUsd baseUsd days mult = 0) ∧
    patchRewardCapUsd baseUsd days 2 ≤ 30000 ∧
    patchRewardCapUsd baseUsd days 3 ≤ 45000 := by
  unfold patchRewardCapUsd
  refine ⟨?_, ?_, ?_⟩
  · intro hd; simp [hd]
  · have h2ne3 : ¬ ((2 : Nat) = 3) := by omega
    simp [h2ne3]
    split
    · omega
    · split <;> omega
  · simp
    split
    · omega
    · split <;> omega

#print axioms t1_radw_zero_hazard_reduces_to_blg_aa095f8d
#print axioms t2_radw_first_difference_factorization
#print axioms t3_radw_whittle_indexability_monotone
#print axioms t4_radw_zero_age_strictly_negative_under_429
#print axioms t5_radw_monotone_decreasing_in_c429
#print axioms t6_schmitt_deadband_state_preservation
#print axioms t7_schmitt_anti_chatter_n_steps
#print axioms t8_neon_nov2026_account_cap_trap
#print axioms t9_langfuse_observation_fanout_amplification
#print axioms t10_supermodular_gate_mixed_differences
#print axioms t11_gate_fail_closed_boundaries
#print axioms t12_patch_reward_multiplier_bounds

end DriftWatch.RegimeDualWhittleHysteresis
