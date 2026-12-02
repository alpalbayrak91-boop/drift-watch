-- SPDX-FileCopyrightText: 2026 Alp Albayrak
-- SPDX-License-Identifier: MIT
/-
  DriftWatchSadwObsQuotaSoundness.lean
  Pure-Init Lean 4 formal soundness suite (zero external imports, zero sorry,
  zero axiom, zero decide/native_decide, zero warnings, zero ASCII-36 bytes).
  KURAL-3: Tum parasal referanslar yalniz USD cinsindendir.

  KANIT KURALI (b) — ACIK KAPSAM VE SINIR BEYANI:
  (i) BU DOSYA NEYI KANITLAR:
      1. SADW-v1/v2 5-degiskenli sifir-nakit kapi polinomunun [340, 10000] bps sinirlarini,
         kesin monotonlugunu, (+12, +10, +10) supermodulerligini, yuva geri kazanimini,
         epoch-citli CAS cift-birakma engelini ve Cloudflare 32 GiB persist=false adimlarini
         (thm01..thm20).
      2. SADW-v2 sertlestirmelerini (DriftWatch.SadwV2): Baseten %50 max_scale_down_rate
         geometrik kuyruk toplami (2^(k+1) - 1) * D > 2^k * D (t1a, t1b), HTTP 402 USD
         kredi devre kesicisi (-30000, t2), tek-ucus yoklama suru engeli (-27500, t10),
         cooldown oncesi HTTP 429 kilidi (-27000, t4), half-open toparlanma canliligi
         (>= 760 > 0, t3, t11), duz USD tarifeli kollarda UTC offpeak degismezligi (t5),
         uygun kollarda kesin pozitif kazanc (t12), RunPod gonderim-baslangicli job_ttl_ms
         kesinti esigi (t6), ElevenLabs min(3 * c_sub, 300) 2x konveks burst maliyeti (t7),
         ve saat kaymasi aninda tahliyede active + free = max_slots yuva korunumu (t8, t9).
  (ii) BU DOSYA NEYI KANITLAMAZ:
      1. Gercek ag altinda HTTP 429 / 503 stokastik varis surec dagilimlarini kanitlamaz.
      2. Duragan-olmayan dis fiyat degisimleri altinda Whittle politikasinin asimptotik
         ampirik USD maliyet optimalligini veya dis saglayici SLA garantilerini kanitlamaz.
-/

namespace DriftWatch.SadwObsQuota

def cfMonthlyBudgetMib : Int := 32768
def cfHalfBudgetMib    : Int := 16384
def cfLock80BudgetMib  : Int := 26214
def cfHardStopMib      : Int := 30720

def inDomain (b0 b1 b2 persistOff streak : Int) : Prop :=
  0 ≤ b0 ∧ b0 ≤ 10 ∧
  0 ≤ b1 ∧ b1 ≤ 10 ∧
  0 ≤ b2 ∧ b2 ≤ 10 ∧
  0 ≤ persistOff ∧ persistOff ≤ 1 ∧
  0 ≤ streak ∧ streak ≤ 100

def isAdmitted (b0 b1 b2 persistOff streak : Int) : Prop :=
  0 ≤ b0 ∧ b0 ≤ 10 ∧
  0 ≤ b1 ∧ b1 ≤ 10 ∧
  2 ≤ b2 ∧ b2 ≤ 10 ∧
  persistOff = 1 ∧
  0 ≤ streak ∧ streak ≤ 2

def polyScoreBps (b0 b1 b2 streak : Int) : Int :=
  500 + 210 * b0 + 220 * b1 + 200 * b2 + 12 * (b0 * b1) + 10 * (b1 * b2) + 10 * (b0 * b2) - 280 * streak

def sadwObsBinGateBps (b0 b1 b2 persistOff streak : Int) : Int :=
  if b0 < 0 || b0 > 10 || b1 < 0 || b1 > 10 || b2 < 0 || b2 > 10 ||
     persistOff < 0 || persistOff > 1 || streak < 0 || streak > 100 then
    -31000
  else if persistOff != 1 then
    -29000
  else if b2 < 2 then
    -28000
  else if streak ≥ 3 then
    -27000
  else
    polyScoreBps b0 b1 b2 streak

def cfRecommendedSamplingBps (usedMib persistOff : Int) : Int :=
  if persistOff != 1 then
    0
  else if usedMib ≥ cfHardStopMib then
    0
  else if usedMib ≥ cfLock80BudgetMib then
    100
  else if usedMib ≥ cfHalfBudgetMib then
    250
  else
    1000

def cfPersistedStorageCostMicroUsd (persistedGb rateMicroUsdPerGb persistOff : Int) : Int :=
  if persistOff == 1 then 0 else persistedGb * rateMicroUsdPerGb

theorem thm01_ood_rejects_minus_31000 (b0 b1 b2 persistOff streak : Int)
    (h : b0 < 0 ∨ b0 > 10 ∨ b1 < 0 ∨ b1 > 10 ∨ b2 < 0 ∨ b2 > 10 ∨
         persistOff < 0 ∨ persistOff > 1 ∨ streak < 0 ∨ streak > 100) :
    sadwObsBinGateBps b0 b1 b2 persistOff streak = -31000 := by
  unfold sadwObsBinGateBps
  split
  · rfl
  · next hdom =>
    exfalso
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hdom
    omega

theorem thm02_persist_leak_rejects_minus_29000 (b0 b1 b2 streak : Int)
    (hdom : inDomain b0 b1 b2 0 streak) :
    sadwObsBinGateBps b0 b1 b2 0 streak = -29000 := by
  rcases hdom with ⟨_, _, _, _, _, _, _, _, _, _⟩
  unfold sadwObsBinGateBps
  split
  · next hbad =>
    exfalso
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
    omega
  · rfl

theorem thm03_lock80_violation_rejects_minus_28000 (b0 b1 b2 streak : Int)
    (hdom : inDomain b0 b1 b2 1 streak) (_hb2 : b2 < 2) :
    sadwObsBinGateBps b0 b1 b2 1 streak = -28000 := by
  rcases hdom with ⟨_, _, _, _, _, _, _, _, _, _⟩
  unfold sadwObsBinGateBps
  split
  · next hbad =>
    exfalso
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
    omega
  · split
    · next hp => contradiction
    · rfl

theorem thm04_http429_streak_rejects_minus_27000 (b0 b1 b2 streak : Int)
    (hdom : inDomain b0 b1 b2 1 streak) (hb2 : 2 ≤ b2) (_hs : 3 ≤ streak) :
    sadwObsBinGateBps b0 b1 b2 1 streak = -27000 := by
  rcases hdom with ⟨_, _, _, _, _, _, _, _, _, _⟩
  unfold sadwObsBinGateBps
  split
  · next hbad =>
    exfalso
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
    omega
  · split
    · next hp => contradiction
    · split
      · omega
      · rfl

theorem thm05_admitted_eval_poly (b0 b1 b2 persistOff streak : Int)
    (hadm : isAdmitted b0 b1 b2 persistOff streak) :
    sadwObsBinGateBps b0 b1 b2 persistOff streak = polyScoreBps b0 b1 b2 streak := by
  rcases hadm with ⟨_, _, _, _, _, _, hp, _, _⟩
  subst hp
  unfold sadwObsBinGateBps
  split
  · next hbad =>
    exfalso
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
    omega
  · split
    · next hp1 => contradiction
    · split
      · omega
      · split
        · omega
        · rfl

theorem thm06_admitted_score_ge_340 (b0 b1 b2 persistOff streak : Int)
    (hadm : isAdmitted b0 b1 b2 persistOff streak) :
    340 ≤ sadwObsBinGateBps b0 b1 b2 persistOff streak := by
  rw [thm05_admitted_eval_poly b0 b1 b2 persistOff streak hadm]
  rcases hadm with ⟨hb0l, _, hb1l, _, hb2l, _, _, _, _⟩
  unfold polyScoreBps
  have h01 : 0 ≤ b0 * b1 := Int.mul_nonneg hb0l hb1l
  have h2pos : 0 ≤ b2 := by omega
  have h12 : 0 ≤ b1 * b2 := Int.mul_nonneg hb1l h2pos
  have h02 : 0 ≤ b0 * b2 := Int.mul_nonneg hb0l h2pos
  omega

theorem thm07_admitted_score_le_10000 (b0 b1 b2 persistOff streak : Int)
    (hadm : isAdmitted b0 b1 b2 persistOff streak) :
    sadwObsBinGateBps b0 b1 b2 persistOff streak ≤ 10000 := by
  rw [thm05_admitted_eval_poly b0 b1 b2 persistOff streak hadm]
  rcases hadm with ⟨_, hb0u, hb1l, hb1u, _, hb2u, _, _, _⟩
  unfold polyScoreBps
  have hb2nn : 0 ≤ b2 := by omega
  have h01 : b0 * b1 ≤ 100 := by
    have : b0 * b1 ≤ 10 * b1 := Int.mul_le_mul_of_nonneg_right hb0u hb1l
    omega
  have h12 : b1 * b2 ≤ 100 := by
    have : b1 * b2 ≤ 10 * b2 := Int.mul_le_mul_of_nonneg_right hb1u hb2nn
    omega
  have h02 : b0 * b2 ≤ 100 := by
    have : b0 * b2 ≤ 10 * b2 := Int.mul_le_mul_of_nonneg_right hb0u hb2nn
    omega
  omega

theorem thm08_rejected_upper_bound_and_separation_gap
    (b0 b1 b2 persistOff streak a0 a1 a2 ap as_ : Int)
    (hrej : ¬ isAdmitted b0 b1 b2 persistOff streak)
    (hadm : isAdmitted a0 a1 a2 ap as_) :
    sadwObsBinGateBps a0 a1 a2 ap as_ - sadwObsBinGateBps b0 b1 b2 persistOff streak ≥ 27340 := by
  have ha : 340 ≤ sadwObsBinGateBps a0 a1 a2 ap as_ := thm06_admitted_score_ge_340 a0 a1 a2 ap as_ hadm
  have hr : sadwObsBinGateBps b0 b1 b2 persistOff streak ≤ -27000 := by
    unfold sadwObsBinGateBps
    split
    · omega
    · next hdom =>
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hdom
      split
      · omega
      · next hp =>
        have hp1 : persistOff = 1 := by
          revert hp; cases decEq persistOff 1 <;> simp [bne]
        split
        · omega
        · split
          · omega
          · exfalso
            apply hrej
            unfold isAdmitted
            omega
  omega

theorem thm09_strict_monotone_b0 (b0 b1 b2 streak : Int)
    (hb0l : 0 ≤ b0) (hb0u : b0 ≤ 9) (hb1l : 0 ≤ b1) (hb1u : b1 ≤ 10)
    (hb2l : 2 ≤ b2) (hb2u : b2 ≤ 10) (hsl : 0 ≤ streak) (hsu : streak ≤ 2) :
    sadwObsBinGateBps b0 b1 b2 1 streak + 230 ≤ sadwObsBinGateBps (b0 + 1) b1 b2 1 streak := by
  rw [thm05_admitted_eval_poly b0 b1 b2 1 streak ⟨hb0l, by omega, hb1l, hb1u, hb2l, hb2u, rfl, hsl, hsu⟩]
  rw [thm05_admitted_eval_poly (b0 + 1) b1 b2 1 streak ⟨by omega, by omega, hb1l, hb1u, hb2l, hb2u, rfl, hsl, hsu⟩]
  unfold polyScoreBps
  have h1 : (b0 + 1) * b1 = b0 * b1 + b1 := by rw [Int.add_mul, Int.one_mul]
  have h2 : (b0 + 1) * b2 = b0 * b2 + b2 := by rw [Int.add_mul, Int.one_mul]
  omega

theorem thm10_strict_monotone_b1 (b0 b1 b2 streak : Int)
    (hb0l : 0 ≤ b0) (hb0u : b0 ≤ 10) (hb1l : 0 ≤ b1) (hb1u : b1 ≤ 9)
    (hb2l : 2 ≤ b2) (hb2u : b2 ≤ 10) (hsl : 0 ≤ streak) (hsu : streak ≤ 2) :
    sadwObsBinGateBps b0 b1 b2 1 streak + 240 ≤ sadwObsBinGateBps b0 (b1 + 1) b2 1 streak := by
  rw [thm05_admitted_eval_poly b0 b1 b2 1 streak ⟨hb0l, hb0u, hb1l, by omega, hb2l, hb2u, rfl, hsl, hsu⟩]
  rw [thm05_admitted_eval_poly b0 (b1 + 1) b2 1 streak ⟨hb0l, hb0u, by omega, by omega, hb2l, hb2u, rfl, hsl, hsu⟩]
  unfold polyScoreBps
  have h1 : b0 * (b1 + 1) = b0 * b1 + b0 := by rw [Int.mul_add, Int.mul_one]
  have h2 : (b1 + 1) * b2 = b1 * b2 + b2 := by rw [Int.add_mul, Int.one_mul]
  omega

theorem thm11_strict_monotone_b2 (b0 b1 b2 streak : Int)
    (hb0l : 0 ≤ b0) (hb0u : b0 ≤ 10) (hb1l : 0 ≤ b1) (hb1u : b1 ≤ 10)
    (hb2l : 2 ≤ b2) (hb2u : b2 ≤ 9) (hsl : 0 ≤ streak) (hsu : streak ≤ 2) :
    sadwObsBinGateBps b0 b1 b2 1 streak + 200 ≤ sadwObsBinGateBps b0 b1 (b2 + 1) 1 streak := by
  rw [thm05_admitted_eval_poly b0 b1 b2 1 streak ⟨hb0l, hb0u, hb1l, hb1u, hb2l, by omega, rfl, hsl, hsu⟩]
  rw [thm05_admitted_eval_poly b0 b1 (b2 + 1) 1 streak ⟨hb0l, hb0u, hb1l, hb1u, by omega, by omega, rfl, hsl, hsu⟩]
  unfold polyScoreBps
  have h1 : b1 * (b2 + 1) = b1 * b2 + b1 := by rw [Int.mul_add, Int.mul_one]
  have h2 : b0 * (b2 + 1) = b0 * b2 + b0 := by rw [Int.mul_add, Int.mul_one]
  omega

theorem thm12_strict_antitone_http429_streak (b0 b1 b2 streak : Int)
    (hb0l : 0 ≤ b0) (hb0u : b0 ≤ 10) (hb1l : 0 ≤ b1) (hb1u : b1 ≤ 10)
    (hb2l : 2 ≤ b2) (hb2u : b2 ≤ 10) (hsl : 0 ≤ streak) (hsu : streak ≤ 1) :
    sadwObsBinGateBps b0 b1 b2 1 (streak + 1) = sadwObsBinGateBps b0 b1 b2 1 streak - 280 := by
  rw [thm05_admitted_eval_poly b0 b1 b2 1 (streak + 1) ⟨hb0l, hb0u, hb1l, hb1u, hb2l, hb2u, rfl, by omega, by omega⟩]
  rw [thm05_admitted_eval_poly b0 b1 b2 1 streak ⟨hb0l, hb0u, hb1l, hb1u, hb2l, hb2u, rfl, hsl, by omega⟩]
  unfold polyScoreBps
  omega

theorem thm13_supermodular_b0_b1_exact_12 (b0 b1 b2 streak : Int)
    (hb0l : 0 ≤ b0) (hb0u : b0 ≤ 9) (hb1l : 0 ≤ b1) (hb1u : b1 ≤ 9)
    (hb2l : 2 ≤ b2) (hb2u : b2 ≤ 10) (hsl : 0 ≤ streak) (hsu : streak ≤ 2) :
    sadwObsBinGateBps (b0 + 1) (b1 + 1) b2 1 streak
      - sadwObsBinGateBps (b0 + 1) b1 b2 1 streak
      - sadwObsBinGateBps b0 (b1 + 1) b2 1 streak
      + sadwObsBinGateBps b0 b1 b2 1 streak = 12 := by
  rw [thm05_admitted_eval_poly (b0 + 1) (b1 + 1) b2 1 streak ⟨by omega, by omega, by omega, by omega, hb2l, hb2u, rfl, hsl, hsu⟩]
  rw [thm05_admitted_eval_poly (b0 + 1) b1 b2 1 streak ⟨by omega, by omega, hb1l, by omega, hb2l, hb2u, rfl, hsl, hsu⟩]
  rw [thm05_admitted_eval_poly b0 (b1 + 1) b2 1 streak ⟨hb0l, by omega, by omega, by omega, hb2l, hb2u, rfl, hsl, hsu⟩]
  rw [thm05_admitted_eval_poly b0 b1 b2 1 streak ⟨hb0l, by omega, hb1l, by omega, hb2l, hb2u, rfl, hsl, hsu⟩]
  unfold polyScoreBps
  have h11 : (b0 + 1) * (b1 + 1) = b0 * b1 + b0 + b1 + 1 := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one]; omega
  have h10 : (b0 + 1) * b1 = b0 * b1 + b1 := by rw [Int.add_mul, Int.one_mul]
  have h01 : b0 * (b1 + 1) = b0 * b1 + b0 := by rw [Int.mul_add, Int.mul_one]
  have hb2a : (b1 + 1) * b2 = b1 * b2 + b2 := by rw [Int.add_mul, Int.one_mul]
  have hb2b : (b0 + 1) * b2 = b0 * b2 + b2 := by rw [Int.add_mul, Int.one_mul]
  omega

theorem thm14_supermodular_b1_b2_exact_10 (b0 b1 b2 streak : Int)
    (hb0l : 0 ≤ b0) (hb0u : b0 ≤ 10) (hb1l : 0 ≤ b1) (hb1u : b1 ≤ 9)
    (hb2l : 2 ≤ b2) (hb2u : b2 ≤ 9) (hsl : 0 ≤ streak) (hsu : streak ≤ 2) :
    sadwObsBinGateBps b0 (b1 + 1) (b2 + 1) 1 streak
      - sadwObsBinGateBps b0 (b1 + 1) b2 1 streak
      - sadwObsBinGateBps b0 b1 (b2 + 1) 1 streak
      + sadwObsBinGateBps b0 b1 b2 1 streak = 10 := by
  rw [thm05_admitted_eval_poly b0 (b1 + 1) (b2 + 1) 1 streak ⟨hb0l, hb0u, by omega, by omega, by omega, by omega, rfl, hsl, hsu⟩]
  rw [thm05_admitted_eval_poly b0 (b1 + 1) b2 1 streak ⟨hb0l, hb0u, by omega, by omega, hb2l, by omega, rfl, hsl, hsu⟩]
  rw [thm05_admitted_eval_poly b0 b1 (b2 + 1) 1 streak ⟨hb0l, hb0u, hb1l, by omega, by omega, by omega, rfl, hsl, hsu⟩]
  rw [thm05_admitted_eval_poly b0 b1 b2 1 streak ⟨hb0l, hb0u, hb1l, by omega, hb2l, by omega, rfl, hsl, hsu⟩]
  unfold polyScoreBps
  have h11 : (b1 + 1) * (b2 + 1) = b1 * b2 + b1 + b2 + 1 := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one]; omega
  have h10 : (b1 + 1) * b2 = b1 * b2 + b2 := by rw [Int.add_mul, Int.one_mul]
  have h01 : b1 * (b2 + 1) = b1 * b2 + b1 := by rw [Int.mul_add, Int.mul_one]
  have ha : b0 * (b1 + 1) = b0 * b1 + b0 := by rw [Int.mul_add, Int.mul_one]
  have hb : b0 * (b2 + 1) = b0 * b2 + b0 := by rw [Int.mul_add, Int.mul_one]
  omega

theorem thm15_supermodular_b0_b2_exact_10 (b0 b1 b2 streak : Int)
    (hb0l : 0 ≤ b0) (hb0u : b0 ≤ 9) (hb1l : 0 ≤ b1) (hb1u : b1 ≤ 10)
    (hb2l : 2 ≤ b2) (hb2u : b2 ≤ 9) (hsl : 0 ≤ streak) (hsu : streak ≤ 2) :
    sadwObsBinGateBps (b0 + 1) b1 (b2 + 1) 1 streak
      - sadwObsBinGateBps (b0 + 1) b1 b2 1 streak
      - sadwObsBinGateBps b0 b1 (b2 + 1) 1 streak
      + sadwObsBinGateBps b0 b1 b2 1 streak = 10 := by
  rw [thm05_admitted_eval_poly (b0 + 1) b1 (b2 + 1) 1 streak ⟨by omega, by omega, hb1l, hb1u, by omega, by omega, rfl, hsl, hsu⟩]
  rw [thm05_admitted_eval_poly (b0 + 1) b1 b2 1 streak ⟨by omega, by omega, hb1l, hb1u, hb2l, by omega, rfl, hsl, hsu⟩]
  rw [thm05_admitted_eval_poly b0 b1 (b2 + 1) 1 streak ⟨hb0l, by omega, hb1l, hb1u, by omega, by omega, rfl, hsl, hsu⟩]
  rw [thm05_admitted_eval_poly b0 b1 b2 1 streak ⟨hb0l, by omega, hb1l, hb1u, hb2l, by omega, rfl, hsl, hsu⟩]
  unfold polyScoreBps
  have h11 : (b0 + 1) * (b2 + 1) = b0 * b2 + b0 + b2 + 1 := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one]; omega
  have h10 : (b0 + 1) * b2 = b0 * b2 + b2 := by rw [Int.add_mul, Int.one_mul]
  have h01 : b0 * (b2 + 1) = b0 * b2 + b0 := by rw [Int.mul_add, Int.mul_one]
  have ha : (b0 + 1) * b1 = b0 * b1 + b1 := by rw [Int.add_mul, Int.one_mul]
  have hb : b1 * (b2 + 1) = b1 * b2 + b1 := by rw [Int.mul_add, Int.mul_one]
  omega

theorem thm16_zombie_reclamation_strict_and_bounded (cap active reaped : Int)
    (_hcap : 1 ≤ cap) (_hact : 0 ≤ active) (_hle : active ≤ cap)
    (hreap_pos : 1 ≤ reaped) (hreap_le : reaped ≤ active) :
    cap - active < cap - (active - reaped) ∧ cap - (active - reaped) ≤ cap := by
  omega

theorem thm17_epoch_fenced_cas_prevents_double_release (cap avail curEpoch tokenEpoch : Int)
    (hbound : avail ≤ cap) (hmismatch : curEpoch ≠ tokenEpoch) :
    (if curEpoch == tokenEpoch then avail + 1 else avail) ≤ cap := by
  have hfalse : (curEpoch == tokenEpoch) = false := beq_false_of_ne hmismatch
  rw [hfalse]
  exact hbound

theorem thm18_cf_sampling_monotone_antitone_in_usage (u1 u2 persistOff : Int)
    (hu : u1 ≤ u2) :
    cfRecommendedSamplingBps u2 persistOff ≤ cfRecommendedSamplingBps u1 persistOff := by
  unfold cfRecommendedSamplingBps cfHardStopMib cfLock80BudgetMib cfHalfBudgetMib
  repeat (first | omega | split)

theorem thm19_cf_sampling_fail_closed_zero (usedMib persistOff : Int)
    (h : persistOff ≠ 1 ∨ usedMib ≥ cfHardStopMib) :
    cfRecommendedSamplingBps usedMib persistOff = 0 := by
  unfold cfRecommendedSamplingBps cfHardStopMib at *
  rcases h with hp | _hu
  · split
    · rfl
    · next hnot =>
      exfalso
      apply hp
      revert hnot; cases decEq persistOff 1 <;> simp [bne]
  · split
    · rfl
    · rfl

theorem thm20_cf_persist_false_zero_bill_and_32gib_below_storage_cliff
    (persistedGb rateMicroUsdPerGb : Int) :
    cfPersistedStorageCostMicroUsd persistedGb rateMicroUsdPerGb 1 = 0 ∧
    7 * 32 < 300 := by
  unfold cfPersistedStorageCostMicroUsd
  constructor
  · rfl
  · omega

end DriftWatch.SadwObsQuota

namespace DriftWatch.SadwV2

def basetenTailIdleTime : Nat → Nat → Nat
  | 0, D => 1 * D
  | k + 1, D => 2 ^ (k + 1) * D + basetenTailIdleTime k D

theorem pow2_succ (k : Nat) : 2 ^ (k + 1) = 2 * 2 ^ k := by
  change 2 ^ k * 2 = 2 * 2 ^ k
  omega

theorem pow2_pos (k : Nat) : 1 ≤ 2 ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ n _ih =>
    have hstep : 2 ^ (n + 1) = 2 * 2 ^ n := pow2_succ n
    omega

theorem add_mul_right (a b d : Nat) : (a + b) * d = a * d + b * d := by
  induction d with
  | zero => rfl
  | succ k _ih =>
    change (a + b) * k + (a + b) = (a * k + a) + (b * k + b)
    omega

theorem baseten_tail_pos (k D : Nat) (hD : D ≥ 1) : 1 ≤ basetenTailIdleTime k D := by
  induction k with
  | zero =>
    change 1 ≤ 1 * D
    omega
  | succ n _ih =>
    change 1 ≤ 2 ^ (n + 1) * D + basetenTailIdleTime n D
    omega

theorem t1a_baseten_geometric_tail_closed_form (k D : Nat) :
    basetenTailIdleTime k D = (2 ^ (k + 1) - 1) * D ∧
    (2 ^ (k + 1) - 1) * D = (2 * 2 ^ k - 1) * D := by
  apply And.intro
  · induction k with
    | zero => rfl
    | succ n ih =>
      change 2 ^ (n + 1) * D + basetenTailIdleTime n D = (2 ^ (n + 2) - 1) * D
      rw [ih]
      rw [← add_mul_right (2 ^ (n + 1)) (2 ^ (n + 1) - 1) D]
      have hsum : 2 ^ (n + 1) + (2 ^ (n + 1) - 1) = 2 ^ (n + 2) - 1 := by
        have hpos : 1 ≤ 2 ^ (n + 1) := pow2_pos (n + 1)
        have hstep : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := pow2_succ (n + 1)
        omega
      rw [hsum]
  · rw [pow2_succ k]

theorem t1b_baseten_geometric_tail_exceeds_naive
    (k D : Nat) (hk : k ≥ 1) (hD : D ≥ 1) :
    basetenTailIdleTime k D = (2 ^ (k + 1) - 1) * D ∧
    (2 ^ (k + 1) - 1) * D = (2 * 2 ^ k - 1) * D ∧
    basetenTailIdleTime k D > 2 ^ k * D := by
  have hclosed := t1a_baseten_geometric_tail_closed_form k D
  refine ⟨hclosed.1, hclosed.2, ?_⟩
  cases k with
  | zero => omega
  | succ m =>
    have hpos : 1 ≤ basetenTailIdleTime m D := baseten_tail_pos m D hD
    change 2 ^ (m + 1) * D + basetenTailIdleTime m D > 2 ^ (m + 1) * D
    omega

def effectiveStreak (streak t cooldownUntil : Nat) : Nat :=
  if streak ≥ 3 then
    if t ≥ cooldownUntil then 2 else streak
  else
    streak

def offpeakBin (offpeakEligible utcOffpeak : Bool) : Int :=
  if offpeakEligible && utcOffpeak then 10 else 2

def offpeakBonus (offpeakEligible utcOffpeak : Bool) (bonusBps : Nat) : Int :=
  if offpeakEligible && utcOffpeak then (bonusBps : Int) else 0

def sadwV2GateScore
    (streak t cooldownUntil persistOff b1 b2 : Nat)
    (offpeakEligible utcOffpeak : Bool) : Int :=
  let s := effectiveStreak streak t cooldownUntil
  let b0 := offpeakBin offpeakEligible utcOffpeak
  if persistOff ≠ 1 then
    -29000
  else if b2 < 2 then
    -28000
  else if s ≥ 3 then
    -27000
  else
    500 + 210 * b0 + 220 * (b1 : Int) + 200 * (b2 : Int)
      + 12 * (b0 * (b1 : Int)) + 10 * ((b1 : Int) * (b2 : Int)) + 10 * (b0 * (b2 : Int))
      - 280 * (s : Int)

def sadwV2WhittleIndex
    (creditExhausted probeInFlight streak t cooldownUntil persistOff b1 b2 bonusBps : Nat)
    (offpeakEligible utcOffpeak : Bool)
    (baseMinusHazard : Int) : Int :=
  if creditExhausted = 1 then
    -30000
  else if probeInFlight = 1 then
    -27500
  else
    let g := sadwV2GateScore streak t cooldownUntil persistOff b1 b2 offpeakEligible utcOffpeak
    if g < 0 then g else baseMinusHazard + offpeakBonus offpeakEligible utcOffpeak bonusBps + g

theorem t2_http402_credit_circuit_breaker
    (creditExhausted probeInFlight streak t cooldownUntil persistOff b1 b2 bonusBps : Nat)
    (offpeakEligible utcOffpeak : Bool)
    (baseMinusHazard : Int)
    (hcred : creditExhausted = 1) :
    sadwV2WhittleIndex creditExhausted probeInFlight streak t cooldownUntil persistOff b1 b2
      bonusBps offpeakEligible utcOffpeak baseMinusHazard = -30000 ∧
    sadwV2WhittleIndex creditExhausted probeInFlight streak t cooldownUntil persistOff b1 b2
      bonusBps offpeakEligible utcOffpeak baseMinusHazard < 0 := by
  subst hcred
  unfold sadwV2WhittleIndex
  simp

theorem t3_half_open_cooldown_recovery
    (streak t cooldownUntil persistOff b1 b2 : Nat)
    (offpeakEligible utcOffpeak : Bool)
    (hs : streak ≥ 3)
    (hcool : t ≥ cooldownUntil)
    (hp : persistOff = 1)
    (hb1 : b1 ≤ 10)
    (hb2l : 2 ≤ b2)
    (hb2u : b2 ≤ 10) :
    effectiveStreak streak t cooldownUntil = 2 ∧
    sadwV2GateScore streak t cooldownUntil persistOff b1 b2 offpeakEligible utcOffpeak ≥ 760 ∧
    sadwV2GateScore streak t cooldownUntil persistOff b1 b2 offpeakEligible utcOffpeak > 0 := by
  have heff : effectiveStreak streak t cooldownUntil = 2 := by
    unfold effectiveStreak
    repeat (first | omega | split)
  subst hp
  unfold sadwV2GateScore offpeakBin
  rw [heff]
  cases offpeakEligible <;> cases utcOffpeak <;> (
    simp
    have hb1_nn : (0 : Int) ≤ (b1 : Int) := Int.natCast_nonneg b1
    have hb2_nn : (0 : Int) ≤ (b2 : Int) := Int.natCast_nonneg b2
    have _hmul : (0 : Int) ≤ (b1 : Int) * (b2 : Int) := Int.mul_nonneg hb1_nn hb2_nn
    have _ := hb1; have _ := hb2u; have _ := hb2l
    omega
  )

theorem t4_pre_cooldown_circuit_locked
    (streak t cooldownUntil b1 b2 : Nat)
    (offpeakEligible utcOffpeak : Bool)
    (hs : streak ≥ 3)
    (hwait : t < cooldownUntil)
    (hb2 : 2 ≤ b2) :
    sadwV2GateScore streak t cooldownUntil 1 b1 b2 offpeakEligible utcOffpeak = -27000 ∧
    sadwV2GateScore streak t cooldownUntil 1 b1 b2 offpeakEligible utcOffpeak < 0 := by
  have heff : effectiveStreak streak t cooldownUntil = streak := by
    unfold effectiveStreak
    repeat (first | omega | split)
  unfold sadwV2GateScore
  rw [heff]
  have hnb2 : ¬ (b2 < 2) := by omega
  simp [hnb2, hs]

theorem t5_flat_rate_offpeak_invariance
    (creditExhausted probeInFlight streak t cooldownUntil persistOff b1 b2 bonusBps : Nat)
    (utc1 utc2 : Bool)
    (baseMinusHazard : Int) :
    sadwV2WhittleIndex creditExhausted probeInFlight streak t cooldownUntil persistOff b1 b2
      bonusBps false utc1 baseMinusHazard =
    sadwV2WhittleIndex creditExhausted probeInFlight streak t cooldownUntil persistOff b1 b2
      bonusBps false utc2 baseMinusHazard := by
  cases utc1 <;> cases utc2 <;> rfl

def runpodRemainingWindow (jobTtlMs queueWaitMs : Nat) : Nat :=
  jobTtlMs - queueWaitMs

def runpodIsTruncated (queueWaitMs execMs jobTtlMs : Nat) : Prop :=
  runpodRemainingWindow jobTtlMs queueWaitMs < execMs

theorem t6_runpod_submission_ttl_window
    (queueWaitMs execMs jobTtlMs : Nat)
    (_hexec : execMs ≥ 1) :
    (queueWaitMs + execMs ≤ jobTtlMs →
      runpodRemainingWindow jobTtlMs queueWaitMs ≥ execMs ∧
      ¬ runpodIsTruncated queueWaitMs execMs jobTtlMs) ∧
    (queueWaitMs + execMs > jobTtlMs →
      runpodIsTruncated queueWaitMs execMs jobTtlMs) := by
  unfold runpodIsTruncated runpodRemainingWindow
  omega

def elevenLabsBurstCap (cSub : Nat) : Nat :=
  min (3 * cSub) 300

def elevenLabsNormalizedUnits (cSub active : Nat) : Nat :=
  if active ≤ cSub then active else cSub + 2 * (active - cSub)

def elevenLabsMarginalUnits (cSub active : Nat) : Nat :=
  elevenLabsNormalizedUnits cSub active - elevenLabsNormalizedUnits cSub (active - 1)

theorem t7_elevenlabs_burst_cap_and_strict_convexity
    (cSub active : Nat)
    (_hsub : cSub ≥ 1)
    (_hlow : cSub < active)
    (hhigh : active ≤ elevenLabsBurstCap cSub) :
    elevenLabsBurstCap cSub ≤ 300 ∧
    elevenLabsMarginalUnits cSub active = 2 ∧
    elevenLabsNormalizedUnits cSub active > active ∧
    elevenLabsNormalizedUnits cSub (cSub - 1) + elevenLabsNormalizedUnits cSub (cSub + 1) >
      2 * elevenLabsNormalizedUnits cSub cSub ∧
    elevenLabsNormalizedUnits cSub active ≤ 600 := by
  unfold elevenLabsBurstCap at hhigh
  unfold elevenLabsMarginalUnits elevenLabsNormalizedUnits elevenLabsBurstCap
  repeat (first | omega | split)

structure SlotPoolState where
  activeSlots : Nat
  freeSlots : Nat
  maxSlots : Nat
  quarantineCount : Nat

def evictOnClockSkew (s : SlotPoolState) : SlotPoolState :=
  if s.activeSlots ≥ 1 then
    { activeSlots := s.activeSlots - 1
      freeSlots := s.freeSlots + 1
      maxSlots := s.maxSlots
      quarantineCount := s.quarantineCount + 1 }
  else
    { activeSlots := 0
      freeSlots := s.freeSlots
      maxSlots := s.maxSlots
      quarantineCount := s.quarantineCount + 1 }

def iteratedClockSkewEvict : Nat → SlotPoolState → SlotPoolState
  | 0, s => s
  | n + 1, s => evictOnClockSkew (iteratedClockSkewEvict n s)

theorem t8_clock_skew_eviction_slot_conservation
    (s : SlotPoolState)
    (_hinv : s.activeSlots + s.freeSlots = s.maxSlots) :
    (evictOnClockSkew s).activeSlots + (evictOnClockSkew s).freeSlots =
      (evictOnClockSkew s).maxSlots ∧
    (evictOnClockSkew s).maxSlots = s.maxSlots ∧
    (evictOnClockSkew s).quarantineCount = s.quarantineCount + 1 := by
  unfold evictOnClockSkew
  split <;> simp <;> omega

theorem t9_iterated_clock_skew_conservation
    (n : Nat) (s : SlotPoolState)
    (hinv : s.activeSlots + s.freeSlots = s.maxSlots) :
    (iteratedClockSkewEvict n s).activeSlots + (iteratedClockSkewEvict n s).freeSlots =
      (iteratedClockSkewEvict n s).maxSlots ∧
    (iteratedClockSkewEvict n s).maxSlots = s.maxSlots ∧
    (iteratedClockSkewEvict n s).quarantineCount = s.quarantineCount + n := by
  induction n with
  | zero =>
    change s.activeSlots + s.freeSlots = s.maxSlots ∧
      s.maxSlots = s.maxSlots ∧
      s.quarantineCount = s.quarantineCount + 0
    omega
  | succ k ih =>
    change (evictOnClockSkew (iteratedClockSkewEvict k s)).activeSlots +
        (evictOnClockSkew (iteratedClockSkewEvict k s)).freeSlots =
        (evictOnClockSkew (iteratedClockSkewEvict k s)).maxSlots ∧
      (evictOnClockSkew (iteratedClockSkewEvict k s)).maxSlots = s.maxSlots ∧
      (evictOnClockSkew (iteratedClockSkewEvict k s)).quarantineCount =
        s.quarantineCount + (k + 1)
    have _hstep := t8_clock_skew_eviction_slot_conservation (iteratedClockSkewEvict k s) ih.1
    omega

theorem t10_single_flight_probe_blocks_concurrent_herd
    (streak t cooldownUntil persistOff b1 b2 bonusBps : Nat)
    (offpeakEligible utcOffpeak : Bool)
    (baseMinusHazard : Int) :
    sadwV2WhittleIndex 0 1 streak t cooldownUntil persistOff b1 b2
      bonusBps offpeakEligible utcOffpeak baseMinusHazard = -27500 ∧
    sadwV2WhittleIndex 0 1 streak t cooldownUntil persistOff b1 b2
      bonusBps offpeakEligible utcOffpeak baseMinusHazard < 0 := by
  unfold sadwV2WhittleIndex
  simp

theorem t11_circuit_breaker_strict_hierarchy
    (streak tLocked tOpen cooldownUntil b1 b2 bonusBps : Nat)
    (offpeakEligible utcOffpeak : Bool)
    (baseMinusHazard : Int)
    (hs : streak ≥ 3)
    (hwait : tLocked < cooldownUntil)
    (hopen : tOpen ≥ cooldownUntil)
    (hb1 : b1 ≤ 10)
    (hb2l : 2 ≤ b2)
    (hb2u : b2 ≤ 10)
    (hbase : baseMinusHazard ≥ 0) :
    sadwV2WhittleIndex 1 0 streak tLocked cooldownUntil 1 b1 b2
      bonusBps offpeakEligible utcOffpeak baseMinusHazard <
    sadwV2WhittleIndex 0 1 streak tLocked cooldownUntil 1 b1 b2
      bonusBps offpeakEligible utcOffpeak baseMinusHazard ∧
    sadwV2WhittleIndex 0 1 streak tLocked cooldownUntil 1 b1 b2
      bonusBps offpeakEligible utcOffpeak baseMinusHazard <
    sadwV2WhittleIndex 0 0 streak tLocked cooldownUntil 1 b1 b2
      bonusBps offpeakEligible utcOffpeak baseMinusHazard ∧
    sadwV2WhittleIndex 0 0 streak tLocked cooldownUntil 1 b1 b2
      bonusBps offpeakEligible utcOffpeak baseMinusHazard < 0 ∧
    0 < sadwV2WhittleIndex 0 0 streak tOpen cooldownUntil 1 b1 b2
      bonusBps offpeakEligible utcOffpeak baseMinusHazard := by
  have h402 := (t2_http402_credit_circuit_breaker 1 0 streak tLocked cooldownUntil 1 b1 b2
    bonusBps offpeakEligible utcOffpeak baseMinusHazard rfl).1
  have hprobe := (t10_single_flight_probe_blocks_concurrent_herd streak tLocked cooldownUntil 1 b1 b2
    bonusBps offpeakEligible utcOffpeak baseMinusHazard).1
  have hlock := (t4_pre_cooldown_circuit_locked streak tLocked cooldownUntil b1 b2
    offpeakEligible utcOffpeak hs hwait hb2l).1
  have hrec := (t3_half_open_cooldown_recovery streak tOpen cooldownUntil 1 b1 b2
    offpeakEligible utcOffpeak hs hopen rfl hb1 hb2l hb2u).2.1
  rw [h402, hprobe]
  have hlocked_idx : sadwV2WhittleIndex 0 0 streak tLocked cooldownUntil 1 b1 b2
      bonusBps offpeakEligible utcOffpeak baseMinusHazard = -27000 := by
    unfold sadwV2WhittleIndex
    simp [hlock]
  rw [hlocked_idx]
  unfold sadwV2WhittleIndex
  simp
  split
  · omega
  · unfold offpeakBonus
    cases offpeakEligible <;> cases utcOffpeak <;> omega

theorem t12_eligible_offpeak_strict_gain
    (streak t cooldownUntil b1 b2 : Nat)
    (hs : effectiveStreak streak t cooldownUntil ≤ 2)
    (hb2 : 2 ≤ b2) :
    sadwV2GateScore streak t cooldownUntil 1 b1 b2 true true >
    sadwV2GateScore streak t cooldownUntil 1 b1 b2 true false := by
  unfold sadwV2GateScore offpeakBin
  have hns : ¬ (effectiveStreak streak t cooldownUntil ≥ 3) := by omega
  have hnb2 : ¬ (b2 < 2) := by omega
  simp [hnb2, hns]
  omega

end DriftWatch.SadwV2
