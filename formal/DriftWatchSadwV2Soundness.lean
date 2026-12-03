-- SPDX-FileCopyrightText: 2026 Alp Albayrak
-- SPDX-License-Identifier: MIT
/-
  DriftWatchSadwV2Soundness.lean
  Tarih: 2026-12-02
  Proje: AlpLab KONU-5-FIRSAT-KOTA-RADARI (IS-AMAHMUT-F59978)
  Derleme: lean --trust=0 -DwarningAsError=true formal/DriftWatchSadwV2Soundness.lean
  KURAL-3: Tum parasal referanslar yalniz USD cinsindendir (sifir ASCII-36 bayt).

  KANIT KURALI (b) — ACIK KAPSAM VE SINIR BEYANI:
  (i) BU DOSYA NEYI KANITLAR:
      1. Baseten %50 max_scale_down_rate geometrik kuyruk teoremi: R = 2^k bosta kopya
         sifir trafikte 0 kopyaya inene dek tam olarak (2^(k+1) - 1) * D = (2 * 2^k - 1) * D
         bosta kopya-suresi yakar (T1a) ve k >= 1, D >= 1 icin naif tek-pencere 2^k * D
         tahminini kesin asar (T1b).
      2. Devre kesici ve half-open canlilik (liveness) sinirlari: HTTP 402 USD kredi
         tukenmesi (-30000 < 0, T2), aktif tek-ucus yoklama kilidi (-27500 < 0, T10),
         cooldown oncesi HTTP 429 kilidi (-27000 < 0, T4) ve t >= cooldownUntil altinda
         half-open toparlanmanin kapi skorunu >= 760 > 0 bolgesine tasimasi (T3, T11).
      3. Tarife, pencere ve yuva korunumu degismezleri: offpeak_eligible = false duz USD
         tarifeli kollarda UTC offpeak bayragina tam degismezlik (T5), uygun kollarda
         kesin pozitif kazanc (T12), RunPod gonderim-baslangicli job_ttl_ms kesinti esigi (T6),
         ElevenLabs min(3 * c_sub, 300) burst tavani ve 2x marjinal maliyet konveksligi (T7),
         ve saat kaymasi (clock-skew) aninda tahliyede active + free = max_slots yuva
         korunumu ile tekil +1 karantina artisi (T8, T9).
      4. SADW-v2.1 yama teoremleri (IS-BLG-2F045F38): aktif HALF_OPEN yoklamasi sirasinda
         probe_epoch = None kilit-oncesi tamamlanmalarin (402/432/433 haric) aktif yoklama
         epochunu bozmamasi ve gercek yoklama basarisinin toparlanmayi tamamlamasi (T13, T14),
         Tavily HTTP 432/433 kredi tukenmesinin -30000 karantinaya ve HTTP 434 Flex asiminin
         -27000 cooldown kilidine eslenmesi (T15), ve sadw tam sayi polinomunun tam karisik
         ikinci farklari (+12, +10, +10 bps, T16). decide kullanilmamistir.
  (ii) BU DOSYA NEYI KANITLAMAZ:
      1. Gercek internet trafigi altinda HTTP 429 / 503 varislarinin stokastik dagilimini
         (Poisson, Hawkes veya Markov-modullu kuyruk surecleri) kanitlamaz.
      2. Duragan-olmayan dis fiyat degisimleri altinda Whittle politikasinin asimptotik
         ampirik USD maliyet optimalligini veya saglayici SLA garantilerini kanitlamaz.
      Yalnizca yukaridaki deterministik durum makinesi ve tam sayi maliyet cebirini kanitlar.
-/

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


structure ProbeFenceState where
  probeInFlight : Bool
  probeEpoch : Nat
  streak : Nat
  creditExhausted : Bool

def isHardBillingCode (httpCode : Nat) : Bool :=
  httpCode == 402 || httpCode == 432 || httpCode == 433

def observePreLockoutCompletion (s : ProbeFenceState) (httpCode : Nat) : ProbeFenceState :=
  if s.probeInFlight then
    if isHardBillingCode httpCode then
      { probeInFlight := false
        probeEpoch := 0
        streak := s.streak + 1
        creditExhausted := true }
    else
      s
  else
    s

def observeFencedProbeSuccess (s : ProbeFenceState) (presentedEpoch : Nat) : ProbeFenceState :=
  if s.probeInFlight && (presentedEpoch == s.probeEpoch) && !s.creditExhausted then
    { probeInFlight := false
      probeEpoch := 0
      streak := 0
      creditExhausted := false }
  else
    s

theorem t13_cx5_pre_probe_non402_preserves_active_probe
    (s : ProbeFenceState) (httpCode : Nat)
    (hp : s.probeInFlight = true)
    (hc : s.creditExhausted = false)
    (h402 : httpCode ≠ 402)
    (h432 : httpCode ≠ 432)
    (h433 : httpCode ≠ 433) :
    (observePreLockoutCompletion s httpCode).probeInFlight = true ∧
    (observePreLockoutCompletion s httpCode).probeEpoch = s.probeEpoch ∧
    (observePreLockoutCompletion s httpCode).streak = s.streak ∧
    (observePreLockoutCompletion s httpCode).creditExhausted = false := by
  unfold observePreLockoutCompletion isHardBillingCode
  have hnb : (httpCode == 402 || httpCode == 432 || httpCode == 433) = false := by
    simp [h402, h432, h433]
  simp [hp, hc, hnb]

theorem t14_cx5_fenced_probe_recovers_while_wrong_epoch_rejected
    (s : ProbeFenceState) (httpCode wrongEpoch : Nat)
    (hp : s.probeInFlight = true)
    (hc : s.creditExhausted = false)
    (h402 : httpCode ≠ 402)
    (h432 : httpCode ≠ 432)
    (h433 : httpCode ≠ 433)
    (hw : wrongEpoch ≠ s.probeEpoch) :
    let s1 := observePreLockoutCompletion s httpCode
    let sWrong := observeFencedProbeSuccess s1 wrongEpoch
    let sGood := observeFencedProbeSuccess sWrong s.probeEpoch
    sWrong.probeInFlight = true ∧
    sWrong.probeEpoch = s.probeEpoch ∧
    sGood.probeInFlight = false ∧
    sGood.streak = 0 := by
  have hs1 : observePreLockoutCompletion s httpCode = s := by
    unfold observePreLockoutCompletion isHardBillingCode
    have hnb : (httpCode == 402 || httpCode == 432 || httpCode == 433) = false := by
      simp [h402, h432, h433]
    simp [hp, hnb]
  dsimp
  rw [hs1]
  have hsw : observeFencedProbeSuccess s wrongEpoch = s := by
    unfold observeFencedProbeSuccess
    have hne : (wrongEpoch == s.probeEpoch) = false := by
      simp [hw]
    simp [hp, hne]
  rw [hsw]
  unfold observeFencedProbeSuccess
  simp [hp, hc]

def classifyTavilyAwareOutcome (httpCode : Nat) : Nat :=
  if httpCode == 402 || httpCode == 432 || httpCode == 433 then 2
  else if httpCode == 429 || httpCode == 434 then 1
  else 0

theorem t15_cx6_tavily_432_433_quarantine_and_434_cooldown
    (probeInFlight streak t cooldownUntil persistOff b1 b2 bonusBps : Nat)
    (offpeakEligible utcOffpeak : Bool)
    (baseMinusHazard : Int)
    (hs2 : streak ≥ 2)
    (hwait : t < cooldownUntil)
    (hb2 : 2 ≤ b2) :
    classifyTavilyAwareOutcome 432 = 2 ∧
    classifyTavilyAwareOutcome 433 = 2 ∧
    classifyTavilyAwareOutcome 434 = 1 ∧
    sadwV2WhittleIndex (if classifyTavilyAwareOutcome 432 == 2 then 1 else 0)
      probeInFlight streak t cooldownUntil persistOff b1 b2
      bonusBps offpeakEligible utcOffpeak baseMinusHazard = -30000 ∧
    sadwV2WhittleIndex (if classifyTavilyAwareOutcome 433 == 2 then 1 else 0)
      probeInFlight streak t cooldownUntil persistOff b1 b2
      bonusBps offpeakEligible utcOffpeak baseMinusHazard = -30000 ∧
    sadwV2GateScore (streak + classifyTavilyAwareOutcome 434) t cooldownUntil 1 b1 b2
      offpeakEligible utcOffpeak = -27000 := by
  have hc432 : classifyTavilyAwareOutcome 432 = 2 := rfl
  have hc433 : classifyTavilyAwareOutcome 433 = 2 := rfl
  have hc434 : classifyTavilyAwareOutcome 434 = 1 := rfl
  refine ⟨hc432, hc433, hc434, ?_, ?_, ?_⟩
  · unfold classifyTavilyAwareOutcome sadwV2WhittleIndex; simp
  · unfold classifyTavilyAwareOutcome sadwV2WhittleIndex; simp
  · rw [hc434]
    have hs3 : streak + 1 ≥ 3 := by omega
    exact (t4_pre_cooldown_circuit_locked (streak + 1) t cooldownUntil b1 b2
      offpeakEligible utcOffpeak hs3 hwait hb2).1

def sadwPoly (b0 b1 b2 s : Int) : Int :=
  500 + 210 * b0 + 220 * b1 + 200 * b2 + 12 * (b0 * b1) + 10 * (b1 * b2) + 10 * (b0 * b2) - 280 * s

theorem t16_supermodular_mixed_differences_exact
    (b0 b1 b2 s : Int) :
    sadwPoly (b0 + 1) (b1 + 1) b2 s - sadwPoly (b0 + 1) b1 b2 s
      - sadwPoly b0 (b1 + 1) b2 s + sadwPoly b0 b1 b2 s = 12 ∧
    sadwPoly b0 (b1 + 1) (b2 + 1) s - sadwPoly b0 (b1 + 1) b2 s
      - sadwPoly b0 b1 (b2 + 1) s + sadwPoly b0 b1 b2 s = 10 ∧
    sadwPoly (b0 + 1) b1 (b2 + 1) s - sadwPoly (b0 + 1) b1 b2 s
      - sadwPoly b0 b1 (b2 + 1) s + sadwPoly b0 b1 b2 s = 10 := by
  unfold sadwPoly
  simp [Int.add_mul, Int.mul_add]
  omega


#print axioms t1a_baseten_geometric_tail_closed_form
#print axioms t1b_baseten_geometric_tail_exceeds_naive
#print axioms t2_http402_credit_circuit_breaker
#print axioms t3_half_open_cooldown_recovery
#print axioms t4_pre_cooldown_circuit_locked
#print axioms t5_flat_rate_offpeak_invariance
#print axioms t6_runpod_submission_ttl_window
#print axioms t7_elevenlabs_burst_cap_and_strict_convexity
#print axioms t8_clock_skew_eviction_slot_conservation
#print axioms t9_iterated_clock_skew_conservation
#print axioms t10_single_flight_probe_blocks_concurrent_herd
#print axioms t11_circuit_breaker_strict_hierarchy
#print axioms t12_eligible_offpeak_strict_gain
#print axioms t13_cx5_pre_probe_non402_preserves_active_probe
#print axioms t14_cx5_fenced_probe_recovers_while_wrong_epoch_rejected
#print axioms t15_cx6_tavily_432_433_quarantine_and_434_cooldown
#print axioms t16_supermodular_mixed_differences_exact

end DriftWatch.SadwV2
