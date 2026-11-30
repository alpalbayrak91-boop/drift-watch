-- SPDX-FileCopyrightText: 2026 Alp Albayrak
-- SPDX-License-Identifier: MIT
-- Drift-Watch v4.0.0 — Pure-Init Lean 4 Formal Soundness Kernel (Part 3: Gregorian Calendar & Quota Cooldown Windows)
-- Zero external dependencies (Init only); verified with `lean --trust=0 -DwarningAsError=true`.

set_option autoImplicit false
set_option warningAsError true

namespace DriftWatch.CalendarWindowSoundness

def isGregorianLeap (y : Int) : Bool :=
  (y % 4 == 0) && ((y % 100 != 0) || (y % 400 == 0))

def daysInMonth (y m : Int) : Int :=
  if m == 1 || m == 3 || m == 5 || m == 7 || m == 8 || m == 10 || m == 12 then 31
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30
  else if m == 2 then (if isGregorianLeap y then 29 else 28)
  else 0

def validGregorianDateB (y m d : Int) : Bool :=
  (1 <= y) && (1 <= m) && (m <= 12) && (1 <= d) && (d <= daysInMonth y m)

def validGregorianDate (y m d : Int) : Prop :=
  1 <= y ∧ 1 <= m ∧ m <= 12 ∧ 1 <= d ∧ d <= daysInMonth y m

def daysFromCivil (y m d : Int) : Int :=
  let yAdj := if m <= 2 then y - 1 else y
  let era := yAdj / 400
  let yoe := yAdj % 400
  let mp := if m > 2 then m - 3 else m + 9
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

def yoeFromDoe (doe : Int) : Int :=
  (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365

def civilFromDays (z : Int) : Int × Int × Int :=
  let zShift := z + 719468
  let era := zShift / 146097
  let doe := zShift % 146097
  let yoe := yoeFromDoe doe
  let yAdj := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let y := if m <= 2 then yAdj + 1 else yAdj
  (y, m, d)

def maxDoyForYoe (yoe : Int) : Int :=
  if isGregorianLeap (yoe + 1) then 365 else 364

def doeMin (yoe : Int) : Int :=
  yoe * 365 + yoe / 4 - yoe / 100

def doeMax (yoe : Int) : Int :=
  doeMin yoe + maxDoyForYoe yoe

private theorem leap_era_invariant (era yoe : Int) :
    isGregorianLeap (era * 400 + (yoe + 1)) = isGregorianLeap (yoe + 1) := by
  unfold isGregorianLeap
  have m4 : (era * 400 + (yoe + 1)) % 4 = (yoe + 1) % 4 := by omega
  have m100 : (era * 400 + (yoe + 1)) % 100 = (yoe + 1) % 100 := by omega
  have m400 : (era * 400 + (yoe + 1)) % 400 = (yoe + 1) % 400 := by omega
  rw [m4, m100, m400]

private theorem yoeFromDoe_mono (d1 d2 : Int) (h0 : 0 <= d1) (hle : d1 <= d2) (hmax : d2 < 146097) :
    yoeFromDoe d1 <= yoeFromDoe d2 := by
  unfold yoeFromDoe
  omega

private def yoeEndpointPairOk (yoe : Int) : Bool :=
  (yoeFromDoe (doeMin yoe) == yoe) && (yoeFromDoe (doeMax yoe) == yoe)

private def yoeChunk40Ok (base : Nat) : Bool :=
  (List.range 40).all (fun k => yoeEndpointPairOk (Int.ofNat (base + k)))

private theorem c0_ok : yoeChunk40Ok 0 = true := by decide
private theorem c1_ok : yoeChunk40Ok 40 = true := by decide
private theorem c2_ok : yoeChunk40Ok 80 = true := by decide
private theorem c3_ok : yoeChunk40Ok 120 = true := by decide
private theorem c4_ok : yoeChunk40Ok 160 = true := by decide
private theorem c5_ok : yoeChunk40Ok 200 = true := by decide
private theorem c6_ok : yoeChunk40Ok 240 = true := by decide
private theorem c7_ok : yoeChunk40Ok 280 = true := by decide
private theorem c8_ok : yoeChunk40Ok 320 = true := by decide
private theorem c9_ok : yoeChunk40Ok 360 = true := by decide

private theorem yoeEndpointPairOk_all (yoe : Int) (hy0 : 0 <= yoe) (hy1 : yoe < 400) :
    yoeEndpointPairOk yoe = true := by
  have hn : yoe.toNat < 400 := by omega
  have hy_eq : Int.ofNat yoe.toNat = yoe := Int.toNat_of_nonneg hy0
  rw [← hy_eq]
  have hsplit : yoe.toNat < 40 ∨ (40 <= yoe.toNat ∧ yoe.toNat < 80)
      ∨ (80 <= yoe.toNat ∧ yoe.toNat < 120) ∨ (120 <= yoe.toNat ∧ yoe.toNat < 160)
      ∨ (160 <= yoe.toNat ∧ yoe.toNat < 200) ∨ (200 <= yoe.toNat ∧ yoe.toNat < 240)
      ∨ (240 <= yoe.toNat ∧ yoe.toNat < 280) ∨ (280 <= yoe.toNat ∧ yoe.toNat < 320)
      ∨ (320 <= yoe.toNat ∧ yoe.toNat < 360) ∨ (360 <= yoe.toNat ∧ yoe.toNat < 400) := by omega
  rcases hsplit with h | h | h | h | h | h | h | h | h | h
  · have hm : yoe.toNat - 0 ∈ List.range 40 := by rw [List.mem_range]; omega
    have ha := (List.all_eq_true.mp c0_ok) (yoe.toNat - 0) hm
    have he : 0 + (yoe.toNat - 0) = yoe.toNat := by omega
    rwa [he] at ha
  · have hm : yoe.toNat - 40 ∈ List.range 40 := by rw [List.mem_range]; omega
    have ha := (List.all_eq_true.mp c1_ok) (yoe.toNat - 40) hm
    have he : 40 + (yoe.toNat - 40) = yoe.toNat := by omega
    rwa [he] at ha
  · have hm : yoe.toNat - 80 ∈ List.range 40 := by rw [List.mem_range]; omega
    have ha := (List.all_eq_true.mp c2_ok) (yoe.toNat - 80) hm
    have he : 80 + (yoe.toNat - 80) = yoe.toNat := by omega
    rwa [he] at ha
  · have hm : yoe.toNat - 120 ∈ List.range 40 := by rw [List.mem_range]; omega
    have ha := (List.all_eq_true.mp c3_ok) (yoe.toNat - 120) hm
    have he : 120 + (yoe.toNat - 120) = yoe.toNat := by omega
    rwa [he] at ha
  · have hm : yoe.toNat - 160 ∈ List.range 40 := by rw [List.mem_range]; omega
    have ha := (List.all_eq_true.mp c4_ok) (yoe.toNat - 160) hm
    have he : 160 + (yoe.toNat - 160) = yoe.toNat := by omega
    rwa [he] at ha
  · have hm : yoe.toNat - 200 ∈ List.range 40 := by rw [List.mem_range]; omega
    have ha := (List.all_eq_true.mp c5_ok) (yoe.toNat - 200) hm
    have he : 200 + (yoe.toNat - 200) = yoe.toNat := by omega
    rwa [he] at ha
  · have hm : yoe.toNat - 240 ∈ List.range 40 := by rw [List.mem_range]; omega
    have ha := (List.all_eq_true.mp c6_ok) (yoe.toNat - 240) hm
    have he : 240 + (yoe.toNat - 240) = yoe.toNat := by omega
    rwa [he] at ha
  · have hm : yoe.toNat - 280 ∈ List.range 40 := by rw [List.mem_range]; omega
    have ha := (List.all_eq_true.mp c7_ok) (yoe.toNat - 280) hm
    have he : 280 + (yoe.toNat - 280) = yoe.toNat := by omega
    rwa [he] at ha
  · have hm : yoe.toNat - 320 ∈ List.range 40 := by rw [List.mem_range]; omega
    have ha := (List.all_eq_true.mp c8_ok) (yoe.toNat - 320) hm
    have he : 320 + (yoe.toNat - 320) = yoe.toNat := by omega
    rwa [he] at ha
  · have hm : yoe.toNat - 360 ∈ List.range 40 := by rw [List.mem_range]; omega
    have ha := (List.all_eq_true.mp c9_ok) (yoe.toNat - 360) hm
    have he : 360 + (yoe.toNat - 360) = yoe.toNat := by omega
    rwa [he] at ha

private theorem yoeFromDoe_exact (yoe doy : Int)
    (hy0 : 0 <= yoe) (hy1 : yoe < 400)
    (hd0 : 0 <= doy) (hd1 : doy <= maxDoyForYoe yoe) :
    yoeFromDoe (doeMin yoe + doy) = yoe := by
  have h_pair := yoeEndpointPairOk_all yoe hy0 hy1
  unfold yoeEndpointPairOk at h_pair
  simp only [Bool.and_eq_true, beq_iff_eq] at h_pair
  rcases h_pair with ⟨hmin_eq, hmax_eq⟩
  have hm_nonneg : 0 <= doeMin yoe := by unfold doeMin; omega
  have hmax_lt : doeMax yoe < 146097 := by unfold doeMax doeMin maxDoyForYoe; split <;> omega
  have hd_lt : doeMin yoe + doy < 146097 := by unfold doeMax at hmax_lt; omega
  have h_lo_step := yoeFromDoe_mono (doeMin yoe) (doeMin yoe + doy) hm_nonneg (by omega) hd_lt
  have h_hi_step := yoeFromDoe_mono (doeMin yoe + doy) (doeMax yoe) (by omega) (by unfold doeMax; omega) hmax_lt
  omega

private theorem mp_doy_roundtrip (m d : Int)
    (hm1 : 1 <= m) (hm2 : m <= 12) (hd1 : 1 <= d)
    (hd2 : d <= if m == 2 then 29 else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31) :
    let mp := if m > 2 then m - 3 else m + 9
    let doy := (153 * mp + 2) / 5 + d - 1
    (5 * doy + 2) / 153 = mp
    ∧ doy - (153 * ((5 * doy + 2) / 153) + 2) / 5 + 1 = d
    ∧ (if (5 * doy + 2) / 153 < 10 then (5 * doy + 2) / 153 + 3 else (5 * doy + 2) / 153 - 9) = m := by
  have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp at hd2 ⊢ <;> omega

theorem C01_gregorian_civil_days_left_inverse (y m d : Int) (hv : validGregorianDate y m d) :
    civilFromDays (daysFromCivil y m d) = (y, m, d) := by
  rcases hv with ⟨hy, hm1, hm2, hd1, hd2⟩
  let yAdj := if m <= 2 then y - 1 else y
  have hyAdj_def : yAdj = (if m <= 2 then y - 1 else y) := rfl
  have hyAdj_nonneg : 0 <= yAdj := by dsimp [yAdj]; split <;> omega
  let era := yAdj / 400
  let yoe := yAdj % 400
  have hyoe_0 : 0 <= yoe := by omega
  have hyoe_400 : yoe < 400 := by omega
  have hyAdj_decomp : era * 400 + yoe = yAdj := by omega
  let mp := if m > 2 then m - 3 else m + 9
  have hmp_def : mp = (if m > 2 then m - 3 else m + 9) := rfl
  let doy := (153 * mp + 2) / 5 + d - 1
  have hdoy_def : doy = (153 * mp + 2) / 5 + d - 1 := rfl
  have hd_coarse : d <= if m == 2 then 29 else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31 := by
    unfold daysInMonth at hd2
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try simp at hd2 ⊢) <;> (try split at hd2) <;> omega
  have hdoy_0 : 0 <= doy := by
    have hmp0 : 0 <= mp := by dsimp [mp]; split <;> omega
    omega
  have hdoy_max : doy <= maxDoyForYoe yoe := by
    by_cases hm_feb : m = 2
    · subst hm_feb
      have hyAdj_feb : yAdj = y - 1 := by simp [hyAdj_def]
      have hy_decomp : y = era * 400 + (yoe + 1) := by omega
      have hleap_eq : isGregorianLeap y = isGregorianLeap (yoe + 1) := by
        rw [hy_decomp]
        exact leap_era_invariant era yoe
      unfold daysInMonth at hd2
      simp [hleap_eq] at hd2
      have hdoy_feb : doy = 337 + d - 1 := by simp [hdoy_def, hmp_def]
      rw [hdoy_feb]
      unfold maxDoyForYoe
      cases hl : isGregorianLeap (yoe + 1) <;> simp [hl] at hd2 ⊢ <;> omega
    · unfold maxDoyForYoe
      have hm_cases : m = 1 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
      rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hdoy_def, hmp_def] at hd_coarse ⊢ <;> split <;> omega
  let doe := doeMin yoe + doy
  have hdoe_def : doe = doeMin yoe + doy := rfl
  have hdoe_0 : 0 <= doe := by unfold doeMin at hdoe_def; omega
  have hdoe_lt : doe < 146097 := by
    unfold maxDoyForYoe at hdoy_max
    unfold doeMin at hdoe_def
    split at hdoy_max <;> omega
  have hdays_eq : daysFromCivil y m d + 719468 = era * 146097 + doe := by
    unfold daysFromCivil
    dsimp only
    unfold doeMin at hdoe_def
    omega
  have hdiv_era : (daysFromCivil y m d + 719468) / 146097 = era := by
    rw [hdays_eq]; omega
  have hmod_doe : (daysFromCivil y m d + 719468) % 146097 = doe := by
    rw [hdays_eq]; omega
  have hyoe_rec : yoeFromDoe doe = yoe := yoeFromDoe_exact yoe doy hyoe_0 hyoe_400 hdoy_0 hdoy_max
  have hdoy_rec : doe - (365 * yoe + yoe / 4 - yoe / 100) = doy := by unfold doeMin at hdoe_def; omega
  have ⟨hmp_rec, hd_rec, hm_rec⟩ := mp_doy_roundtrip m d hm1 hm2 hd1 hd_coarse
  change (5 * doy + 2) / 153 = mp at hmp_rec
  change doy - (153 * ((5 * doy + 2) / 153) + 2) / 5 + 1 = d at hd_rec
  change (if (5 * doy + 2) / 153 < 10 then (5 * doy + 2) / 153 + 3 else (5 * doy + 2) / 153 - 9) = m at hm_rec
  unfold civilFromDays
  dsimp only
  rw [hdiv_era, hmod_doe, hyoe_rec, hdoy_rec]
  have hyAdj_rec : yoe + era * 400 = yAdj := by omega
  rw [hyAdj_rec, hm_rec, hd_rec]
  have hy_rec : (if m <= 2 then yAdj + 1 else yAdj) = y := by
    by_cases hle2 : m <= 2 <;> simp [hle2, hyAdj_def] <;> omega
  rw [hy_rec]

theorem C02_gregorian_civil_days_injective
    (y1 m1 d1 y2 m2 d2 : Int)
    (hv1 : validGregorianDate y1 m1 d1)
    (hv2 : validGregorianDate y2 m2 d2)
    (heq : daysFromCivil y1 m1 d1 = daysFromCivil y2 m2 d2) :
    (y1, m1, d1) = (y2, m2, d2) := by
  have h1 := C01_gregorian_civil_days_left_inverse y1 m1 d1 hv1
  have h2 := C01_gregorian_civil_days_left_inverse y2 m2 d2 hv2
  rw [← h1, ← h2, heq]

theorem C03_regex_bypass_dates_rejected :
    validGregorianDateB 2026 2 29 = false
    ∧ validGregorianDateB 2026 2 30 = false
    ∧ validGregorianDateB 2026 2 31 = false
    ∧ validGregorianDateB 2026 4 31 = false
    ∧ validGregorianDateB 2026 6 31 = false
    ∧ validGregorianDateB 2026 9 31 = false
    ∧ validGregorianDateB 2026 11 31 = false
    ∧ validGregorianDateB 2100 2 29 = false := by
  decide

theorem C04_quadricentennial_leap_dates_accepted :
    validGregorianDateB 2000 2 29 = true
    ∧ validGregorianDateB 2024 2 29 = true
    ∧ validGregorianDateB 2028 2 29 = true
    ∧ validGregorianDateB 2400 2 29 = true := by
  decide

theorem C05_unix_epoch_and_era_periodicity (y m d : Int) :
    daysFromCivil 1970 1 1 = 0
    ∧ daysFromCivil (y + 400) m d = daysFromCivil y m d + 146097 := by
  refine ⟨by decide, ?_⟩
  unfold daysFromCivil
  by_cases hle2 : m <= 2 <;> simp [hle2] <;> omega

def symmetricCooldownConflict (dayA dayB windowDays : Int) : Bool :=
  decide (dayA - dayB < windowDays ∧ dayB - dayA < windowDays)

theorem C06_symmetric_cooldown_commutes (dayA dayB w : Int) :
    symmetricCooldownConflict dayA dayB w = symmetricCooldownConflict dayB dayA w := by
  unfold symmetricCooldownConflict
  simp only [And.comm]

theorem C07_asymmetric_cooldown_vulnerable_to_backdating :
    let naiveForwardConflict (newDay prevDay w : Int) : Bool := decide (0 <= newDay - prevDay ∧ newDay - prevDay < w)
    naiveForwardConflict 20706 20785 90 = false
    ∧ symmetricCooldownConflict 20706 20785 90 = true := by
  decide

theorem C08_exact_90day_gregorian_boundary :
    symmetricCooldownConflict (daysFromCivil 2026 11 28) (daysFromCivil 2027 2 25) 90 = true
    ∧ symmetricCooldownConflict (daysFromCivil 2026 11 28) (daysFromCivil 2027 2 26) 90 = false := by
  decide

def lock80DailyCapAllowed (usedToday writesPerEvent freeTierDailyCap : Nat) : Bool :=
  decide ((usedToday + writesPerEvent) * 5 <= freeTierDailyCap * 4)

theorem C09_lock80_cap_monotone
    (u1 u2 w cap : Nat) (hle : u1 <= u2)
    (hOk : lock80DailyCapAllowed u2 w cap = true) :
    lock80DailyCapAllowed u1 w cap = true := by
  unfold lock80DailyCapAllowed at hOk ⊢
  simp only [decide_eq_true_eq] at hOk ⊢
  omega

theorem C10_lock80_blocks_20pct_safety_breach :
    lock80DailyCapAllowed 79997 3 100000 = true
    ∧ lock80DailyCapAllowed 79998 3 100000 = false := by
  decide

def idempotentReplayOutcome (existsPrior fieldsMatch : Bool) : Nat :=
  if !existsPrior then 201
  else if fieldsMatch then 200
  else 409

theorem C11_idempotent_replay_zero_write_partition (ex fm : Bool) :
    (idempotentReplayOutcome ex fm = 201 ↔ ex = false)
    ∧ (idempotentReplayOutcome ex fm = 200 ↔ (ex = true ∧ fm = true))
    ∧ (idempotentReplayOutcome ex fm = 409 ↔ (ex = true ∧ fm = false)) := by
  cases ex <;> cases fm <;> decide

theorem C12_epoch_2026_2099_ms_bounds :
    daysFromCivil 2026 1 1 * 86400000 = 1767225600000
    ∧ daysFromCivil 2100 1 1 * 86400000 = 4102444800000 := by
  decide

#print axioms C01_gregorian_civil_days_left_inverse
#print axioms C02_gregorian_civil_days_injective
#print axioms C03_regex_bypass_dates_rejected
#print axioms C04_quadricentennial_leap_dates_accepted
#print axioms C05_unix_epoch_and_era_periodicity
#print axioms C06_symmetric_cooldown_commutes
#print axioms C07_asymmetric_cooldown_vulnerable_to_backdating
#print axioms C08_exact_90day_gregorian_boundary
#print axioms C09_lock80_cap_monotone
#print axioms C10_lock80_blocks_20pct_safety_breach
#print axioms C11_idempotent_replay_zero_write_partition
#print axioms C12_epoch_2026_2099_ms_bounds

end DriftWatch.CalendarWindowSoundness
