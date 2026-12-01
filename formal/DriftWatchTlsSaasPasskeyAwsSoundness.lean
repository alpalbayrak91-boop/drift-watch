-- SPDX-FileCopyrightText: 2026 Alp Albayrak
-- SPDX-License-Identifier: MIT
/-
  DriftWatchTlsSaasPasskeyAwsSoundness.lean
  Pure-Init Lean 4 formal soundness suite (zero external imports, zero sorry,
  zero axiom, zero decide/native_decide, warningAsError=true, zero ASCII-36 bytes).
-/

set_option autoImplicit false
set_option warningAsError true

namespace DriftWatch.TlsSaasPasskeyAwsSoundness

-- ============================================================================
-- Section 1: TLS / ACME CA/B SC-081v3 & Let's Encrypt + RFC 9773 ARI Algebra
-- ============================================================================

def fixedCronIntervalDays : Int := 60
def leMinSafeMarginDays   : Int := 14
def leValidationRetryDays : Int := 7
def leShortlivedHours     : Int := 160
def cabShortlivedMaxHours : Int := 168

def cabSc081CertDays (stage : Int) : Int :=
  if stage <= 0 then 200
  else if stage = 1 then 100
  else 47

def cabSc081ShouldMaxDays (stage : Int) : Int :=
  cabSc081CertDays stage - 1

def cabSc081DcvDays (stage : Int) : Int :=
  if stage <= 0 then 200
  else if stage = 1 then 100
  else 10

def letsEncryptCertDays (stage : Int) : Int :=
  if stage <= 0 then 90
  else if stage = 1 then 64
  else 45

def cronMarginDays (lifetimeDays cronDays : Int) : Int :=
  lifetimeDays - cronDays

def ariRenewalDay (L : Int) : Int :=
  (2 * L) / 3

def ariRecoveryMarginDays (L : Int) : Int :=
  L - ariRenewalDay L

def ariReplaceHttpStatus (inSuggestedWindow priorReplacedCount : Int) : Int :=
  if priorReplacedCount >= 1 then 409
  else if inSuggestedWindow = 1 then 200
  else 429

def scheduleLen : List Int -> Int
  | [] => 0
  | _ :: rest => 1 + scheduleLen rest

def AllCertLifetimesAtLeast45 : List Int -> Prop
  | [] => True
  | L :: rest => 45 <= L ∧ AllCertLifetimesAtLeast45 rest

def AllCertLifetimesShort47 : List Int -> Prop
  | [] => True
  | L :: rest => L <= 47 ∧ AllCertLifetimesShort47 rest

def countAriOutages : List Int -> Int
  | [] => 0
  | L :: rest => (if ariRenewalDay L >= L then 1 else 0) + countAriOutages rest

def countFixedCronOutages (cronDays : Int) : List Int -> Int
  | [] => 0
  | L :: rest => (if cronDays > L then 1 else 0) + countFixedCronOutages cronDays rest

theorem thm01_cab_sc081_cert_and_dcv_antitone :
    ∀ (s1 s2 : Int),
      s1 <= s2 ->
      cabSc081CertDays s2 <= cabSc081CertDays s1 ∧
      cabSc081DcvDays s2 <= cabSc081DcvDays s1 ∧
      cabSc081ShouldMaxDays s2 < cabSc081CertDays s2 :=
by
  intro s1 s2 _hs
  unfold cabSc081ShouldMaxDays cabSc081CertDays cabSc081DcvDays
  repeat (first | omega | split)

theorem thm02_cab_sc081_strict_stage_transitions :
    ∀ (stage : Int),
      0 <= stage -> stage <= 1 ->
      cabSc081CertDays (stage + 1) < cabSc081CertDays stage ∧
      cabSc081DcvDays (stage + 1) < cabSc081DcvDays stage :=
by
  intro stage _hlo _hhi
  unfold cabSc081CertDays cabSc081DcvDays
  repeat (first | omega | split)

theorem thm03_letsencrypt_stages_antitone_and_shortlived_cap :
    ∀ (s1 s2 : Int),
      s1 <= s2 ->
      letsEncryptCertDays s2 <= letsEncryptCertDays s1 ∧
      leShortlivedHours < cabShortlivedMaxHours ∧
      cabShortlivedMaxHours - leShortlivedHours = 8 :=
by
  intro s1 s2 _hs
  unfold letsEncryptCertDays leShortlivedHours cabShortlivedMaxHours
  repeat (first | omega | split)

theorem thm04_tls_horizon_strict_ordering_chain :
    ∀ (epochDay : Int),
      epochDay + cabSc081DcvDays 2 < epochDay + letsEncryptCertDays 2 ∧
      epochDay + letsEncryptCertDays 2 < epochDay + cabSc081CertDays 2 ∧
      epochDay + cabSc081CertDays 2 < epochDay + fixedCronIntervalDays ∧
      epochDay + fixedCronIntervalDays < epochDay + letsEncryptCertDays 1 ∧
      epochDay + letsEncryptCertDays 1 < epochDay + letsEncryptCertDays 0 ∧
      epochDay + letsEncryptCertDays 0 < epochDay + cabSc081CertDays 1 ∧
      epochDay + cabSc081CertDays 1 < epochDay + cabSc081CertDays 0 :=
by
  intro epochDay
  unfold cabSc081DcvDays letsEncryptCertDays cabSc081CertDays fixedCronIntervalDays
  omega

theorem thm05_fixed_cron60_exceeds_45_and_47_outage :
    ∀ (lifetimeDays : Int),
      (lifetimeDays = 45 ∨ lifetimeDays = 47) ->
      fixedCronIntervalDays > lifetimeDays ∧
      cronMarginDays lifetimeDays fixedCronIntervalDays < 0 :=
by
  intro lifetimeDays _hlife
  unfold fixedCronIntervalDays cronMarginDays
  omega

theorem thm06_fixed_cron60_at_64_violates_recovery_and_phase_drift :
    ∀ (lifetimeDays phaseDay : Int),
      lifetimeDays = 64 ->
      phaseDay = 33 ->
      cronMarginDays lifetimeDays fixedCronIntervalDays = 4 ∧
      cronMarginDays lifetimeDays fixedCronIntervalDays < leValidationRetryDays ∧
      cronMarginDays lifetimeDays fixedCronIntervalDays < leMinSafeMarginDays ∧
      lifetimeDays - phaseDay > 30 ∧
      phaseDay + fixedCronIntervalDays > lifetimeDays :=
by
  intro lifetimeDays phaseDay _h64 _hp
  unfold cronMarginDays fixedCronIntervalDays leValidationRetryDays leMinSafeMarginDays
  omega

theorem thm07_ari_proportional_renewal_sound_ge_45 :
    ∀ (L : Int),
      45 <= L ->
      ariRenewalDay L < L ∧
      15 <= ariRecoveryMarginDays L ∧
      leMinSafeMarginDays < ariRecoveryMarginDays L ∧
      L / 3 <= ariRecoveryMarginDays L :=
by
  intro L _hL
  unfold ariRecoveryMarginDays ariRenewalDay leMinSafeMarginDays
  omega

theorem thm08_ari_exact_benchmarks_64_and_45 :
    ∀ (L64 L45 : Int),
      L64 = 64 -> L45 = 45 ->
      ariRenewalDay L64 = 42 ∧
      ariRecoveryMarginDays L64 = 22 ∧
      ariRenewalDay L45 = 30 ∧
      ariRecoveryMarginDays L45 = 15 :=
by
  intro L64 L45 _h64 _h45
  unfold ariRecoveryMarginDays ariRenewalDay
  omega

theorem thm09_ari_already_replaced_http409_duality :
    ∀ (inWindow priorCount : Int),
      (priorCount >= 1 -> ariReplaceHttpStatus inWindow priorCount = 409) ∧
      (priorCount = 0 -> inWindow = 1 -> ariReplaceHttpStatus inWindow priorCount = 200) :=
by
  intro inWindow priorCount
  unfold ariReplaceHttpStatus
  repeat (first | omega | split)

theorem thm10_ari_zero_outages_multi_cycle_induction :
    ∀ (schedule : List Int),
      AllCertLifetimesAtLeast45 schedule ->
      countAriOutages schedule = 0 :=
by
  intro schedule
  induction schedule with
  | nil =>
    intro _h
    rfl
  | cons L rest ih =>
    intro h
    rcases h with ⟨hL, hrest⟩
    have hlt : ariRenewalDay L < L := (thm07_ari_proportional_renewal_sound_ge_45 L hL).1
    have htail : countAriOutages rest = 0 := ih hrest
    simp only [countAriOutages]
    rw [htail]
    split <;> omega

theorem thm11_fixed_cron60_total_outage_short_schedule_induction :
    ∀ (schedule : List Int),
      AllCertLifetimesShort47 schedule ->
      countFixedCronOutages fixedCronIntervalDays schedule = scheduleLen schedule :=
by
  intro schedule
  induction schedule with
  | nil =>
    intro _h
    rfl
  | cons L rest ih =>
    intro h
    rcases h with ⟨_hL, hrest⟩
    have htail : countFixedCronOutages fixedCronIntervalDays rest = scheduleLen rest := ih hrest
    simp only [countFixedCronOutages, scheduleLen]
    rw [htail]
    unfold fixedCronIntervalDays
    split <;> omega

-- ============================================================================
-- Section 2: AWS New Free Plan (100 + 5*20 = 200 USD, 184d) vs Paid Plan
-- ============================================================================

def awsBaseSignupMicroUsd : Int := 100000000
def awsTaskBonusMicroUsd  : Int := 20000000
def awsMaxPoolMicroUsd    : Int := 200000000
def awsFreePlanWindowDays : Int := 184

def awsFreePlanPoolMicroUsd (tasksDone inAwsOrg : Int) : Int :=
  if inAwsOrg >= 1 then 0
  else if tasksDone <= 0 then awsBaseSignupMicroUsd
  else if tasksDone <= 5 then awsBaseSignupMicroUsd + tasksDone * awsTaskBonusMicroUsd
  else awsMaxPoolMicroUsd

def awsEffectiveCreditMicroUsd (credit daysElapsed : Int) : Int :=
  if daysElapsed > awsFreePlanWindowDays then 0
  else if credit <= 0 then 0
  else credit

def awsCardOverageMicroUsd (isPaidPlan usage credit daysElapsed : Int) : Int :=
  if isPaidPlan <= 0 then 0
  else if usage > awsEffectiveCreditMicroUsd credit daysElapsed then
    usage - awsEffectiveCreditMicroUsd credit daysElapsed
  else 0

def awsEffectiveSpendLimitActive (isPaidPlan hasSpendLimit advancedFeaturesEnabled : Int) : Int :=
  if isPaidPlan <= 0 then 1
  else if advancedFeaturesEnabled >= 1 then 0
  else if hasSpendLimit >= 1 then 1
  else 0

theorem thm12_aws_free_plan_pool_bounds_and_org_forfeiture :
    ∀ (tasksDone : Int),
      100000000 <= awsFreePlanPoolMicroUsd tasksDone 0 ∧
      awsFreePlanPoolMicroUsd tasksDone 0 <= 200000000 ∧
      awsFreePlanPoolMicroUsd tasksDone 1 = 0 :=
by
  intro tasksDone
  unfold awsFreePlanPoolMicroUsd awsBaseSignupMicroUsd awsTaskBonusMicroUsd awsMaxPoolMicroUsd
  repeat (first | omega | split)

theorem thm13_aws_free_plan_6task_pool_caps_at_5 :
    ∀ (t : Int),
      0 <= t -> t <= 5 ->
      awsFreePlanPoolMicroUsd t 0 = 100000000 + t * 20000000 ∧
      awsFreePlanPoolMicroUsd 6 0 = awsFreePlanPoolMicroUsd 5 0 :=
by
  intro t _hlo _hhi
  unfold awsFreePlanPoolMicroUsd awsBaseSignupMicroUsd awsTaskBonusMicroUsd awsMaxPoolMicroUsd
  repeat (first | omega | split)

theorem thm14_aws_free_plan_pool_monotone :
    ∀ (t1 t2 : Int),
      t1 <= t2 ->
      awsFreePlanPoolMicroUsd t1 0 <= awsFreePlanPoolMicroUsd t2 0 :=
by
  intro t1 t2 _hle
  unfold awsFreePlanPoolMicroUsd awsBaseSignupMicroUsd awsTaskBonusMicroUsd awsMaxPoolMicroUsd
  repeat (first | omega | split)

theorem thm15_aws_free_plan_zero_card_overage_all_inputs :
    ∀ (usage credit daysElapsed : Int),
      awsCardOverageMicroUsd 0 usage credit daysElapsed = 0 :=
by
  intro _u _c _d
  unfold awsCardOverageMicroUsd
  omega

theorem thm16_aws_free_vs_paid_overage_duality :
    ∀ (usage credit daysElapsed : Int),
      0 <= credit ->
      daysElapsed <= awsFreePlanWindowDays ->
      credit < usage ->
      awsCardOverageMicroUsd 0 usage credit daysElapsed = 0 ∧
      awsCardOverageMicroUsd 1 usage credit daysElapsed = usage - credit ∧
      0 < awsCardOverageMicroUsd 1 usage credit daysElapsed :=
by
  intro usage credit daysElapsed _hcred _hdays _hgt
  unfold awsCardOverageMicroUsd awsEffectiveCreditMicroUsd awsFreePlanWindowDays at *
  repeat (first | omega | split)

theorem thm17_aws_paid_advanced_features_wipes_spend_limit :
    ∀ (hasSpendLimit : Int),
      awsEffectiveSpendLimitActive 1 hasSpendLimit 1 = 0 ∧
      awsEffectiveSpendLimitActive 0 hasSpendLimit 1 = 1 :=
by
  intro _hsl
  unfold awsEffectiveSpendLimitActive
  omega

-- ============================================================================
-- Section 3: Cloudflare for SaaS, Passkey/CTI Cliffs & 5-Ring Gate
-- ============================================================================

def cfSaasFreeLimit      : Int := 100
def cfSaasLock80Limit    : Int := 80
def cfSaasPendingSafeCap : Int := 20

def cfSaasBillableHostnames (active pending : Int) : Int :=
  active + pending

def cfSaasOverageHostnames (active pending : Int) : Int :=
  if cfSaasBillableHostnames active pending > cfSaasFreeLimit then
    cfSaasBillableHostnames active pending - cfSaasFreeLimit
  else 0

def cfSaasOverageMicroUsd (active pending unitRateMicroUsd : Int) : Int :=
  cfSaasOverageHostnames active pending * unitRateMicroUsd

def cfSaasProactiveReaperPending (active pending : Int) : Int :=
  if pending <= 0 then 0
  else if active >= cfSaasFreeLimit then 0
  else if pending <= cfSaasFreeLimit - active then pending
  else cfSaasFreeLimit - active

def passkeyZeroCashEligible (idpCode mau isB2b : Int) : Int :=
  -- idpCode: 0=clerk_free, 1=cognito_lite, 2=cognito_essentials, 3=stytch, 4=auth0_free
  if idpCode <= 1 then 0
  else if idpCode = 2 then (if mau <= 10000 then 1 else 0)
  else if idpCode = 3 then (if isB2b = 0 then (if mau <= 10000 then 1 else 0) else 0)
  else if idpCode = 4 then (if mau <= 25000 then 1 else 0)
  else 0

theorem thm18_cf_saas_zombie_pending_21_breaks_lock80 :
    ∀ (active pending unitRateMicroUsd : Int),
      active = 80 ->
      21 <= pending ->
      1 <= unitRateMicroUsd ->
      active <= cfSaasLock80Limit ∧
      cfSaasFreeLimit < cfSaasBillableHostnames active pending ∧
      unitRateMicroUsd <= cfSaasOverageMicroUsd active pending unitRateMicroUsd :=
by
  intro active pending unitRateMicroUsd _hact _hpend _hrate
  have hov : 1 <= cfSaasOverageHostnames active pending := by
    unfold cfSaasOverageHostnames cfSaasBillableHostnames cfSaasFreeLimit
    split <;> omega
  have hrate0 : 0 <= unitRateMicroUsd := by omega
  have hmul : 1 * unitRateMicroUsd <= cfSaasOverageHostnames active pending * unitRateMicroUsd :=
    Int.mul_le_mul_of_nonneg_right hov hrate0
  rw [Int.one_mul] at hmul
  unfold cfSaasOverageMicroUsd cfSaasLock80Limit cfSaasFreeLimit cfSaasBillableHostnames
  omega

theorem thm19_cf_saas_proactive_reaper_zero_overage :
    ∀ (active pending unitRateMicroUsd : Int),
      active <= cfSaasLock80Limit ->
      cfSaasProactiveReaperPending active pending <= 100 - active ∧
      cfSaasOverageMicroUsd active (cfSaasProactiveReaperPending active pending) unitRateMicroUsd = 0 :=
by
  intro active pending unitRateMicroUsd hact
  unfold cfSaasLock80Limit at hact
  have hreap : cfSaasProactiveReaperPending active pending <= 100 - active := by
    unfold cfSaasProactiveReaperPending cfSaasFreeLimit
    repeat (first | omega | split)
  have hov0 : cfSaasOverageHostnames active (cfSaasProactiveReaperPending active pending) = 0 := by
    unfold cfSaasOverageHostnames cfSaasBillableHostnames cfSaasFreeLimit
    split <;> omega
  refine ⟨hreap, ?_⟩
  unfold cfSaasOverageMicroUsd
  rw [hov0, Int.zero_mul]

theorem thm20_passkey_clerk_cognitolite_and_stytch_b2b_exclusions :
    ∀ (mau : Int),
      passkeyZeroCashEligible 0 mau 0 = 0 ∧
      passkeyZeroCashEligible 1 mau 0 = 0 ∧
      passkeyZeroCashEligible 3 mau 1 = 0 ∧
      (mau <= 10000 -> passkeyZeroCashEligible 3 mau 0 = 1) :=
by
  intro mau
  unfold passkeyZeroCashEligible
  repeat (first | omega | split)

-- 5-Ring Supermodular Gate matching Python tls_saas_passkey_aws_zero_cash_gate_bps
def polyFromU (u1 u2 u3 u4 u5 : Int) : Int :=
  61000 +
  (6 * u1 + 5 * u2 + 4 * u3 + 3 * u4 + 2 * u5) +
  (2 * (u1 * u2) + u1 * u3 + 2 * (u1 * u4) + u1 * u5 +
   u2 * u3 + u2 * u4 + u2 * u5 + u3 * u4 + u3 * u5 + u4 * u5)

def tlsSaasPasskeyAwsGateBps (b1 b2 b3 b4 b5 : Int) : Int :=
  if b1 < 0 || b1 > 100 || b2 < 0 || b2 > 100 || b3 < 0 || b3 > 100 ||
     b4 < 0 || b4 > 100 || b5 < 0 || b5 > 100 then
    -31000
  else if b1 < 60 || b2 < 60 || b3 < 60 || b4 < 60 || b5 < 60 then
    -27000
  else
    polyFromU (b1 - 60) (b2 - 60) (b3 - 60) (b4 - 60) (b5 - 60)

def isAdmitted5 (b1 b2 b3 b4 b5 : Int) : Prop :=
  60 <= b1 ∧ b1 <= 100 ∧
  60 <= b2 ∧ b2 <= 100 ∧
  60 <= b3 ∧ b3 <= 100 ∧
  60 <= b4 ∧ b4 <= 100 ∧
  60 <= b5 ∧ b5 <= 100

theorem prod_le_1600 (x y : Int) (_hx0 : 0 <= x) (hx1 : x <= 40) (hy0 : 0 <= y) (_hy1 : y <= 40) :
    x * y <= 1600 :=
by
  have h1 : x * y <= 40 * y := Int.mul_le_mul_of_nonneg_right hx1 hy0
  omega

theorem mul_step_l (x y : Int) : (x + 1) * y = x * y + y := by
  rw [Int.add_mul, Int.one_mul]

theorem mul_step_r (x y : Int) : x * (y + 1) = x * y + x := by
  rw [Int.mul_add, Int.mul_one]

theorem mul_step_lr (x y : Int) : (x + 1) * (y + 1) = x * y + x + y + 1 := by
  rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one]
  omega

theorem thm21_gate_ood_rejects_minus_31000 :
    ∀ (b1 b2 b3 b4 b5 : Int),
      (b1 < 0 ∨ b1 > 100 ∨ b2 < 0 ∨ b2 > 100 ∨ b3 < 0 ∨ b3 > 100 ∨
       b4 < 0 ∨ b4 > 100 ∨ b5 < 0 ∨ b5 > 100) ->
      tlsSaasPasskeyAwsGateBps b1 b2 b3 b4 b5 = -31000 :=
by
  intro b1 b2 b3 b4 b5 _hood
  unfold tlsSaasPasskeyAwsGateBps
  split
  · rfl
  · next hdom =>
    exfalso
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hdom
    omega

theorem thm22_gate_sub60_rejects_minus_27000 :
    ∀ (b1 b2 b3 b4 b5 : Int),
      0 <= b1 -> b1 <= 100 -> 0 <= b2 -> b2 <= 100 -> 0 <= b3 -> b3 <= 100 ->
      0 <= b4 -> b4 <= 100 -> 0 <= b5 -> b5 <= 100 ->
      (b1 < 60 ∨ b2 < 60 ∨ b3 < 60 ∨ b4 < 60 ∨ b5 < 60) ->
      tlsSaasPasskeyAwsGateBps b1 b2 b3 b4 b5 = -27000 :=
by
  intro b1 b2 b3 b4 b5 _ _ _ _ _ _ _ _ _ _ _hsub
  unfold tlsSaasPasskeyAwsGateBps
  split
  · next hbad =>
    exfalso
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
    omega
  · split
    · rfl
    · next hge =>
      exfalso
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hge
      omega

theorem thm23_gate_admitted_eq_poly :
    ∀ (b1 b2 b3 b4 b5 : Int),
      isAdmitted5 b1 b2 b3 b4 b5 ->
      tlsSaasPasskeyAwsGateBps b1 b2 b3 b4 b5 =
        polyFromU (b1 - 60) (b2 - 60) (b3 - 60) (b4 - 60) (b5 - 60) :=
by
  intro b1 b2 b3 b4 b5 hadm
  rcases hadm with ⟨_, _, _, _, _, _, _, _, _, _⟩
  unfold tlsSaasPasskeyAwsGateBps
  split
  · next hbad =>
    exfalso
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
    omega
  · split
    · next hsub =>
      exfalso
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hsub
      omega
    · rfl

theorem thm24_gate_admitted_range_61000_to_81000 :
    ∀ (b1 b2 b3 b4 b5 : Int),
      isAdmitted5 b1 b2 b3 b4 b5 ->
      61000 <= tlsSaasPasskeyAwsGateBps b1 b2 b3 b4 b5 ∧
      tlsSaasPasskeyAwsGateBps b1 b2 b3 b4 b5 <= 81000 :=
by
  intro b1 b2 b3 b4 b5 hadm
  rw [thm23_gate_admitted_eq_poly b1 b2 b3 b4 b5 hadm]
  rcases hadm with ⟨_, _, _, _, _, _, _, _, _, _⟩
  have hu1 : 0 <= b1 - 60 ∧ b1 - 60 <= 40 := by omega
  have hu2 : 0 <= b2 - 60 ∧ b2 - 60 <= 40 := by omega
  have hu3 : 0 <= b3 - 60 ∧ b3 - 60 <= 40 := by omega
  have hu4 : 0 <= b4 - 60 ∧ b4 - 60 <= 40 := by omega
  have hu5 : 0 <= b5 - 60 ∧ b5 - 60 <= 40 := by omega
  have p12_0 : 0 <= (b1 - 60) * (b2 - 60) := Int.mul_nonneg hu1.1 hu2.1
  have p13_0 : 0 <= (b1 - 60) * (b3 - 60) := Int.mul_nonneg hu1.1 hu3.1
  have p14_0 : 0 <= (b1 - 60) * (b4 - 60) := Int.mul_nonneg hu1.1 hu4.1
  have p15_0 : 0 <= (b1 - 60) * (b5 - 60) := Int.mul_nonneg hu1.1 hu5.1
  have p23_0 : 0 <= (b2 - 60) * (b3 - 60) := Int.mul_nonneg hu2.1 hu3.1
  have p24_0 : 0 <= (b2 - 60) * (b4 - 60) := Int.mul_nonneg hu2.1 hu4.1
  have p25_0 : 0 <= (b2 - 60) * (b5 - 60) := Int.mul_nonneg hu2.1 hu5.1
  have p34_0 : 0 <= (b3 - 60) * (b4 - 60) := Int.mul_nonneg hu3.1 hu4.1
  have p35_0 : 0 <= (b3 - 60) * (b5 - 60) := Int.mul_nonneg hu3.1 hu5.1
  have p45_0 : 0 <= (b4 - 60) * (b5 - 60) := Int.mul_nonneg hu4.1 hu5.1
  have p12_1 : (b1 - 60) * (b2 - 60) <= 1600 := prod_le_1600 _ _ hu1.1 hu1.2 hu2.1 hu2.2
  have p13_1 : (b1 - 60) * (b3 - 60) <= 1600 := prod_le_1600 _ _ hu1.1 hu1.2 hu3.1 hu3.2
  have p14_1 : (b1 - 60) * (b4 - 60) <= 1600 := prod_le_1600 _ _ hu1.1 hu1.2 hu4.1 hu4.2
  have p15_1 : (b1 - 60) * (b5 - 60) <= 1600 := prod_le_1600 _ _ hu1.1 hu1.2 hu5.1 hu5.2
  have p23_1 : (b2 - 60) * (b3 - 60) <= 1600 := prod_le_1600 _ _ hu2.1 hu2.2 hu3.1 hu3.2
  have p24_1 : (b2 - 60) * (b4 - 60) <= 1600 := prod_le_1600 _ _ hu2.1 hu2.2 hu4.1 hu4.2
  have p25_1 : (b2 - 60) * (b5 - 60) <= 1600 := prod_le_1600 _ _ hu2.1 hu2.2 hu5.1 hu5.2
  have p34_1 : (b3 - 60) * (b4 - 60) <= 1600 := prod_le_1600 _ _ hu3.1 hu3.2 hu4.1 hu4.2
  have p35_1 : (b3 - 60) * (b5 - 60) <= 1600 := prod_le_1600 _ _ hu3.1 hu3.2 hu5.1 hu5.2
  have p45_1 : (b4 - 60) * (b5 - 60) <= 1600 := prod_le_1600 _ _ hu4.1 hu4.2 hu5.1 hu5.2
  unfold polyFromU
  omega

theorem thm25_gate_separation_gap_ge_88000 :
    ∀ (a1 a2 a3 a4 a5 r1 r2 r3 r4 r5 : Int),
      isAdmitted5 a1 a2 a3 a4 a5 ->
      ¬ isAdmitted5 r1 r2 r3 r4 r5 ->
      tlsSaasPasskeyAwsGateBps r1 r2 r3 r4 r5 <= -27000 ∧
      88000 <= tlsSaasPasskeyAwsGateBps a1 a2 a3 a4 a5 - tlsSaasPasskeyAwsGateBps r1 r2 r3 r4 r5 :=
by
  intro a1 a2 a3 a4 a5 r1 r2 r3 r4 r5 hadm hrej
  have ha : 61000 <= tlsSaasPasskeyAwsGateBps a1 a2 a3 a4 a5 :=
    (thm24_gate_admitted_range_61000_to_81000 a1 a2 a3 a4 a5 hadm).1
  have hr : tlsSaasPasskeyAwsGateBps r1 r2 r3 r4 r5 <= -27000 := by
    unfold tlsSaasPasskeyAwsGateBps
    split
    · omega
    · next hdom =>
      split
      · omega
      · next hsub =>
        exfalso
        apply hrej
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hdom hsub
        unfold isAdmitted5
        omega
  omega

theorem thm26_gate_anchor_parity_60_80_100 :
    ∀ (x60 x80 x100 : Int),
      x60 = 60 -> x80 = 80 -> x100 = 100 ->
      tlsSaasPasskeyAwsGateBps x60 x60 x60 x60 x60 = 61000 ∧
      tlsSaasPasskeyAwsGateBps x80 x80 x80 x80 x80 = 66200 ∧
      tlsSaasPasskeyAwsGateBps x100 x100 x100 x100 x100 = 81000 :=
by
  intro x60 x80 x100 h60 h80 h100
  subst h60; subst h80; subst h100
  have a60 : isAdmitted5 60 60 60 60 60 := by unfold isAdmitted5; omega
  have a80 : isAdmitted5 80 80 80 80 80 := by unfold isAdmitted5; omega
  have a100 : isAdmitted5 100 100 100 100 100 := by unfold isAdmitted5; omega
  rw [thm23_gate_admitted_eq_poly 60 60 60 60 60 a60,
      thm23_gate_admitted_eq_poly 80 80 80 80 80 a80,
      thm23_gate_admitted_eq_poly 100 100 100 100 100 a100]
  unfold polyFromU
  omega

theorem thm27_poly_strict_monotone_first_coord :
    ∀ (u1 u2 u3 u4 u5 : Int),
      0 <= u2 -> 0 <= u3 -> 0 <= u4 -> 0 <= u5 ->
      polyFromU u1 u2 u3 u4 u5 + 6 <= polyFromU (u1 + 1) u2 u3 u4 u5 :=
by
  intro u1 u2 u3 u4 u5 _ _ _ _
  unfold polyFromU
  rw [mul_step_l u1 u2, mul_step_l u1 u3, mul_step_l u1 u4, mul_step_l u1 u5]
  omega

theorem thm28_gate_supermodular_b1_b2_exact_2bps :
    ∀ (b1 b2 b3 b4 b5 : Int),
      60 <= b1 -> b1 <= 99 -> 60 <= b2 -> b2 <= 99 ->
      60 <= b3 -> b3 <= 100 -> 60 <= b4 -> b4 <= 100 -> 60 <= b5 -> b5 <= 100 ->
      tlsSaasPasskeyAwsGateBps (b1 + 1) (b2 + 1) b3 b4 b5 -
      tlsSaasPasskeyAwsGateBps (b1 + 1) b2 b3 b4 b5 -
      tlsSaasPasskeyAwsGateBps b1 (b2 + 1) b3 b4 b5 +
      tlsSaasPasskeyAwsGateBps b1 b2 b3 b4 b5 = 2 :=
by
  intro b1 b2 b3 b4 b5 _ _ _ _ _ _ _ _ _ _
  have h00 : isAdmitted5 b1 b2 b3 b4 b5 := by unfold isAdmitted5; omega
  have h10 : isAdmitted5 (b1 + 1) b2 b3 b4 b5 := by unfold isAdmitted5; omega
  have h01 : isAdmitted5 b1 (b2 + 1) b3 b4 b5 := by unfold isAdmitted5; omega
  have h11 : isAdmitted5 (b1 + 1) (b2 + 1) b3 b4 b5 := by unfold isAdmitted5; omega
  rw [thm23_gate_admitted_eq_poly _ _ _ _ _ h11,
      thm23_gate_admitted_eq_poly _ _ _ _ _ h10,
      thm23_gate_admitted_eq_poly _ _ _ _ _ h01,
      thm23_gate_admitted_eq_poly _ _ _ _ _ h00]
  have s1 : b1 + 1 - 60 = (b1 - 60) + 1 := by omega
  have s2 : b2 + 1 - 60 = (b2 - 60) + 1 := by omega
  rw [s1, s2]
  unfold polyFromU
  rw [mul_step_lr (b1 - 60) (b2 - 60),
      mul_step_l (b1 - 60) (b2 - 60),
      mul_step_l (b1 - 60) (b3 - 60),
      mul_step_l (b1 - 60) (b4 - 60),
      mul_step_l (b1 - 60) (b5 - 60),
      mul_step_r (b1 - 60) (b2 - 60),
      mul_step_l (b2 - 60) (b3 - 60),
      mul_step_l (b2 - 60) (b4 - 60),
      mul_step_l (b2 - 60) (b5 - 60)]
  omega

theorem thm29_poly_supermodular_all_c5_edges :
    ∀ (u1 u2 u3 u4 u5 : Int),
      polyFromU u1 (u2 + 1) (u3 + 1) u4 u5 - polyFromU u1 (u2 + 1) u3 u4 u5 -
        polyFromU u1 u2 (u3 + 1) u4 u5 + polyFromU u1 u2 u3 u4 u5 = 1 ∧
      polyFromU u1 u2 (u3 + 1) (u4 + 1) u5 - polyFromU u1 u2 (u3 + 1) u4 u5 -
        polyFromU u1 u2 u3 (u4 + 1) u5 + polyFromU u1 u2 u3 u4 u5 = 1 ∧
      polyFromU u1 u2 u3 (u4 + 1) (u5 + 1) - polyFromU u1 u2 u3 (u4 + 1) u5 -
        polyFromU u1 u2 u3 u4 (u5 + 1) + polyFromU u1 u2 u3 u4 u5 = 1 ∧
      polyFromU (u1 + 1) u2 u3 u4 (u5 + 1) - polyFromU (u1 + 1) u2 u3 u4 u5 -
        polyFromU u1 u2 u3 u4 (u5 + 1) + polyFromU u1 u2 u3 u4 u5 = 1 :=
by
  intro u1 u2 u3 u4 u5
  unfold polyFromU
  rw [mul_step_lr u2 u3, mul_step_lr u3 u4, mul_step_lr u4 u5, mul_step_lr u1 u5,
      mul_step_r u1 u2, mul_step_r u1 u3, mul_step_r u1 u4, mul_step_r u1 u5,
      mul_step_l u1 u2, mul_step_l u1 u3, mul_step_l u1 u4, mul_step_l u1 u5,
      mul_step_r u2 u3, mul_step_r u2 u4, mul_step_r u2 u5,
      mul_step_l u2 u3, mul_step_l u2 u4, mul_step_l u2 u5,
      mul_step_r u3 u4, mul_step_r u3 u5,
      mul_step_l u3 u4, mul_step_l u3 u5,
      mul_step_r u4 u5, mul_step_l u4 u5]
  omega

end DriftWatch.TlsSaasPasskeyAwsSoundness
