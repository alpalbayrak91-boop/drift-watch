/-
  SPDX-FileCopyrightText: 2026 Alp Albayrak
  SPDX-License-Identifier: MIT

  Dosya: formal/DriftWatchPandoraNcDialectSoundness.lean
  Tarih: 2026-12-04
  Hedef Surum: Lean 4.36.0 (yalniz saf Init cekirdegi; harici paket veya Mathlib yok)
  Derleme Komutu: lean --trust=0 -DwarningAsError=true formal/DriftWatchPandoraNcDialectSoundness.lean

  KAPSAM VE DURUSTLUK BEYANI (NE KANITLANIR / NE KANITLANMAZ):
  - Kanitlanan: Nat, Int ve List uzerinde tanimli 4 soyut kesikli spesifikasyon ailesinde
    26 evrensel niceleyicili (forall) teorem (yalniz decide nokta kontrolu degil; yapisal
    tumevarim, tamsayi bolme-kalan cebiri ve omega karar proseduru; 0 sorryAx):
      Aile 1 (thm01..thm10): Weitzman Pandora + Kayan Pencere Whittle + Kesikli Weibull Aciliyet Kapisi
      Aile 2 (thm11..thm16): Cok-Pencereli Network Calculus (RPM, TPM, RPD, TPD) Dortlu Kabul Kapisi
      Aile 3 (thm17..thm22): Ortak-NAT HTTP 304 Lehce Asimetrisi (GitHub vs HF Hub) ve GraphQL Birlestirme
      Aile 4 (thm23..thm26): Aralik 2026 / Q1 2027 12-API Tarife ve Kota Ucurumu Degismezleri
        (Crossref 21 Temmuz 2026 10 RPS vs 3 RPS havuz ayrimi, OpenAlex 1000 vs 10000 kredi ve
         0-kredili tekil uc kacisi, Anthropic 1h x Batch = 1.0x paritesi, Cloudflare Queues 64KB 3x islem carpani).
  - Kanitlanmayan: CPython calisma zamani IEEE-754 kayan nokta yuvarlamalari, isletim sistemi
    soket zamanlayicisi sarsintisi (jitter) ve ucuncu taraf uzak HTTP sunucularinin ic uygulamalari.
-/

namespace DriftWatchPandoraNcDialectSoundness

def zeroCardZeroCompanyEligible (requiresCard requiresCompany : Bool) : Bool :=
  (!requiresCard) && (!requiresCompany)

structure Opportunity where
  eligible    : Bool
  deadline    : Nat
  reward      : Nat
  probNum     : Nat
  inspectCost : Nat
  penalty     : Nat
  deriving Repr, DecidableEq

def natPow (base : Nat) : Nat → Nat
  | 0     => 1
  | k + 1 => base * natPow base k

def weibullUrgency (W rem shape : Nat) : Nat :=
  let windowAge := W - min W rem
  windowAge + natPow (windowAge + 1) shape

def pandoraIndexInt (reward probNum : Nat) (c : Int) : Int :=
  ((probNum * reward : Nat) : Int) - c

def pandoraIndex (reward probNum inspectCost : Nat) : Int :=
  pandoraIndexInt reward probNum (inspectCost : Int)

def expectedExcess : List Nat → Nat → Nat
  | [], _      => 0
  | x :: xs, z => (x - z) + expectedExcess xs z

def gateScore (opp : Opportunity) (now W shape : Nat) (subsidy : Int) : Int :=
  if opp.eligible && decide (now < opp.deadline) then
    pandoraIndex opp.reward opp.probNum opp.inspectCost +
    subsidy +
    (weibullUrgency W (opp.deadline - now) shape : Int)
  else
    -((opp.penalty : Int) + 1)

def gateAdmit (opp : Opportunity) (now W shape : Nat) (subsidy : Int) : Bool :=
  if opp.eligible && decide (now < opp.deadline) then
    decide (0 < gateScore opp now W shape subsidy)
  else
    false

theorem thm01_natPow_mono_base :
    ∀ (b1 b2 shape : Nat), b1 ≤ b2 → natPow b1 shape ≤ natPow b2 shape := by
  intro b1 b2 shape hle
  induction shape with
  | zero =>
    exact Nat.le_refl 1
  | succ k ih =>
    dsimp only [natPow]
    exact Nat.mul_le_mul hle ih

#print axioms thm01_natPow_mono_base

theorem thm02_natPow_pos :
    ∀ (b shape : Nat), 1 ≤ b → 1 ≤ natPow b shape := by
  intro b shape hb
  induction shape with
  | zero =>
    exact Nat.le_refl 1
  | succ k ih =>
    dsimp only [natPow]
    exact Nat.mul_le_mul hb ih

#print axioms thm02_natPow_pos

theorem thm03_urgency_antitone_remaining :
    ∀ (W rem1 rem2 shape : Nat),
      rem1 ≤ rem2 → weibullUrgency W rem2 shape ≤ weibullUrgency W rem1 shape := by
  intro W rem1 rem2 shape hrem
  unfold weibullUrgency
  dsimp only
  have hAgeSucc : W - min W rem2 + 1 ≤ W - min W rem1 + 1 := by omega
  have hPow :
      natPow (W - min W rem2 + 1) shape ≤ natPow (W - min W rem1 + 1) shape :=
    thm01_natPow_mono_base (W - min W rem2 + 1) (W - min W rem1 + 1) shape hAgeSucc
  omega

#print axioms thm03_urgency_antitone_remaining

theorem thm04_urgency_strict_inside_window :
    ∀ (W rem1 rem2 shape : Nat),
      rem1 < rem2 → rem1 < W → weibullUrgency W rem2 shape < weibullUrgency W rem1 shape := by
  intro W rem1 rem2 shape hlt hwin
  unfold weibullUrgency
  dsimp only
  have hAgeStrict : W - min W rem2 < W - min W rem1 := by omega
  have hAgeSucc : W - min W rem2 + 1 ≤ W - min W rem1 + 1 := by omega
  have hPow :
      natPow (W - min W rem2 + 1) shape ≤ natPow (W - min W rem1 + 1) shape :=
    thm01_natPow_mono_base (W - min W rem2 + 1) (W - min W rem1 + 1) shape hAgeSucc
  omega

#print axioms thm04_urgency_strict_inside_window

theorem thm05_pandora_index_int_antitone_cost :
    ∀ (v p : Nat) (c1 c2 : Int),
      (c1 ≤ c2 → pandoraIndexInt v p c2 ≤ pandoraIndexInt v p c1) ∧
      (c1 < c2 → pandoraIndexInt v p c2 < pandoraIndexInt v p c1) := by
  intro v p c1 c2
  unfold pandoraIndexInt
  constructor
  · intro hle
    omega
  · intro hlt
    omega

#print axioms thm05_pandora_index_int_antitone_cost

theorem thm06_pandora_index_nat_antitone_cost :
    ∀ (v p c1 c2 : Nat),
      (c1 ≤ c2 → pandoraIndex v p c2 ≤ pandoraIndex v p c1) ∧
      (c1 < c2 → pandoraIndex v p c2 < pandoraIndex v p c1) := by
  intro v p c1 c2
  unfold pandoraIndex pandoraIndexInt
  constructor
  · intro hle
    omega
  · intro hlt
    omega

#print axioms thm06_pandora_index_nat_antitone_cost

theorem thm07_expected_excess_antitone :
    ∀ (outcomes : List Nat) (z1 z2 : Nat),
      z1 ≤ z2 → expectedExcess outcomes z2 ≤ expectedExcess outcomes z1 := by
  intro outcomes z1 z2 hz
  induction outcomes with
  | nil =>
    exact Nat.le_refl 0
  | cons x xs ih =>
    dsimp only [expectedExcess]
    omega

#print axioms thm07_expected_excess_antitone

theorem thm08_rejected_gate_always_negative :
    ∀ (opp : Opportunity) (now W shape : Nat) (subsidy : Int),
      (opp.eligible = false ∨ opp.deadline ≤ now) →
      gateScore opp now W shape subsidy < 0 ∧ gateAdmit opp now W shape subsidy = false := by
  intro opp now W shape subsidy hbad
  cases hbad with
  | inl helig =>
    unfold gateAdmit gateScore
    simp only [helig, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, trivial⟩
    omega
  | inr hdead =>
    have hdec : decide (now < opp.deadline) = false := by
      rw [decide_eq_false_iff_not]
      omega
    unfold gateAdmit gateScore
    simp only [hdec, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, trivial⟩
    omega

#print axioms thm08_rejected_gate_always_negative

theorem thm09_rejected_strictly_lt_positive_eligible :
    ∀ (bad good : Opportunity) (now W shape : Nat) (badSub goodSub : Int),
      (bad.eligible = false ∨ bad.deadline ≤ now) →
      good.eligible = true →
      now < good.deadline →
      (good.inspectCost : Int) ≤ ((good.probNum * good.reward : Nat) : Int) + goodSub →
      gateScore bad now W shape badSub < 0 ∧
      0 < gateScore good now W shape goodSub ∧
      gateScore bad now W shape badSub < gateScore good now W shape goodSub ∧
      gateAdmit good now W shape goodSub = true := by
  intro bad good now W shape badSub goodSub hbad hgoodElig hgoodTime hgoodNet
  have hBadNeg := (thm08_rejected_gate_always_negative bad now W shape badSub hbad).1
  have hPowPos : 1 ≤ natPow (W - min W (good.deadline - now) + 1) shape := by
    apply thm02_natPow_pos
    omega
  have hUrgPos : 1 ≤ weibullUrgency W (good.deadline - now) shape := by
    unfold weibullUrgency
    dsimp only
    omega
  have hDecTime : decide (now < good.deadline) = true := decide_eq_true hgoodTime
  have hGoodPos : 0 < gateScore good now W shape goodSub := by
    unfold gateScore pandoraIndex pandoraIndexInt
    simp only [hgoodElig, hDecTime, Bool.and_self, ↓reduceIte]
    omega
  have hGoodAdmit : gateAdmit good now W shape goodSub = true := by
    unfold gateAdmit
    simp only [hgoodElig, hDecTime, Bool.and_self, ↓reduceIte, decide_eq_true_eq]
    exact hGoodPos
  refine ⟨hBadNeg, hGoodPos, ?_, hGoodAdmit⟩
  omega

#print axioms thm09_rejected_strictly_lt_positive_eligible

theorem thm10_policy_violation_and_whittle_monotonicity :
    ∀ (reqCard reqComp : Bool) (bad good : Opportunity) (now W shape : Nat) (s1 s2 : Int),
      (reqCard = true ∨ reqComp = true) →
      bad.eligible = zeroCardZeroCompanyEligible reqCard reqComp →
      0 < gateScore good now W shape s1 →
      s1 ≤ s2 →
      gateScore bad now W shape s2 < gateScore good now W shape s1 ∧
      gateScore good now W shape s1 ≤ gateScore good now W shape s2 := by
  intro reqCard reqComp bad good now W shape s1 s2 hviol hbind hpos hsle
  have heligFalse : bad.eligible = false := by
    unfold zeroCardZeroCompanyEligible at hbind
    cases hviol with
    | inl hc => simp [hc] at hbind; exact hbind
    | inr hco => simp [hco] at hbind; exact hbind
  have hneg :=
    (thm08_rejected_gate_always_negative bad now W shape s2 (Or.inl heligFalse)).1
  have hmono : gateScore good now W shape s1 ≤ gateScore good now W shape s2 := by
    unfold gateScore
    cases hgate : good.eligible && decide (now < good.deadline)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [↓reduceIte]
      omega
  refine ⟨?_, hmono⟩
  omega

#print axioms thm10_policy_violation_and_whittle_monotonicity

def dailyFeasible (rpd tpd t n : Nat) : Prop :=
  n ≤ rpd ∧ n * t ≤ tpd

def singleCounterRpdAdmits (rpd n : Nat) : Prop :=
  n ≤ rpd

def signedDailyTokenSlack (tpd n t : Nat) : Int :=
  (tpd : Int) - ((n * t : Nat) : Int)

structure QuadState where
  rpmUsed : Nat
  tpmUsed : Nat
  rpdUsed : Nat
  tpdUsed : Nat
  deriving Repr, DecidableEq

structure QuadLimits where
  rpmLimit : Nat
  tpmLimit : Nat
  rpdLimit : Nat
  tpdLimit : Nat
  deriving Repr, DecidableEq

def lock80WindowGate (used cost limit : Nat) : Bool :=
  decide (5 * (used + cost) ≤ 4 * limit)

def quadLock80Admit (st : QuadState) (lim : QuadLimits) (reqCost tokCost : Nat) : Bool :=
  lock80WindowGate st.rpmUsed reqCost lim.rpmLimit &&
  lock80WindowGate st.tpmUsed tokCost lim.tpmLimit &&
  lock80WindowGate st.rpdUsed reqCost lim.rpdLimit &&
  lock80WindowGate st.tpdUsed tokCost lim.tpdLimit

def applyRequest (st : QuadState) (reqCost tokCost : Nat) : QuadState :=
  { rpmUsed := st.rpmUsed + reqCost
  , tpmUsed := st.tpmUsed + tokCost
  , rpdUsed := st.rpdUsed + reqCost
  , tpdUsed := st.tpdUsed + tokCost }

def QuadWithinLimits (st : QuadState) (lim : QuadLimits) : Prop :=
  st.rpmUsed ≤ lim.rpmLimit ∧
  st.tpmUsed ≤ lim.tpmLimit ∧
  st.rpdUsed ≤ lim.rpdLimit ∧
  st.tpdUsed ≤ lim.tpdLimit

def QuadLock80Inv (st : QuadState) (lim : QuadLimits) : Prop :=
  5 * st.rpmUsed ≤ 4 * lim.rpmLimit ∧
  5 * st.tpmUsed ≤ 4 * lim.tpmLimit ∧
  5 * st.rpdUsed ≤ 4 * lim.rpdLimit ∧
  5 * st.tpdUsed ≤ 4 * lim.tpdLimit

def QuadHeadroom20 (st : QuadState) (lim : QuadLimits) : Prop :=
  st.rpmUsed + lim.rpmLimit / 5 ≤ lim.rpmLimit ∧
  st.tpmUsed + lim.tpmLimit / 5 ≤ lim.tpmLimit ∧
  st.rpdUsed + lim.rpdLimit / 5 ≤ lim.rpdLimit ∧
  st.tpdUsed + lim.tpdLimit / 5 ≤ lim.tpdLimit

def processStream (st : QuadState) (lim : QuadLimits) : List (Nat × Nat) → QuadState
  | []                        => st
  | (reqCost, tokCost) :: rest =>
    let nextSt :=
      if quadLock80Admit st lim reqCost tokCost then
        applyRequest st reqCost tokCost
      else
        st
    processStream nextSt lim rest

theorem thm11_mul_le_iff_le_div :
    ∀ (tpd t n : Nat), 0 < t → (n * t ≤ tpd ↔ n ≤ tpd / t) := by
  intro tpd t n ht
  constructor
  · intro hmul
    have hdiv : (n * t) / t ≤ tpd / t := Nat.div_le_div_right hmul
    have hcancel : (n * t) / t = n := Nat.mul_div_cancel n ht
    omega
  · intro hle
    have hmul1 : n * t ≤ (tpd / t) * t := Nat.mul_le_mul_right t hle
    have hmul2 : (tpd / t) * t ≤ tpd := Nat.div_mul_le_self tpd t
    exact Nat.le_trans hmul1 hmul2

#print axioms thm11_mul_le_iff_le_div

theorem thm12_effective_daily_ceiling_iff :
    ∀ (rpd tpd t n : Nat),
      0 < t → (dailyFeasible rpd tpd t n ↔ n ≤ min rpd (tpd / t)) := by
  intro rpd tpd t n ht
  unfold dailyFeasible
  have hdiv := thm11_mul_le_iff_le_div tpd t n ht
  omega

#print axioms thm12_effective_daily_ceiling_iff

theorem thm13_effective_daily_ceiling_tight :
    ∀ (rpd tpd t : Nat),
      0 < t →
      dailyFeasible rpd tpd t (min rpd (tpd / t)) ∧
      ∀ n : Nat, min rpd (tpd / t) < n → ¬ dailyFeasible rpd tpd t n := by
  intro rpd tpd t ht
  constructor
  · rw [thm12_effective_daily_ceiling_iff rpd tpd t (min rpd (tpd / t)) ht]
    exact Nat.le_refl _
  · intro n hgt hfeas
    rw [thm12_effective_daily_ceiling_iff rpd tpd t n ht] at hfeas
    omega

#print axioms thm13_effective_daily_ceiling_tight

theorem thm14_single_counter_rpd_breaches_tpd :
    ∀ (rpd tpd t : Nat),
      0 < t →
      tpd < rpd * t →
      let breachStep := tpd / t + 1
      singleCounterRpdAdmits rpd breachStep ∧
      tpd < breachStep * t ∧
      signedDailyTokenSlack tpd breachStep t < 0 ∧
      singleCounterRpdAdmits rpd rpd ∧
      tpd < rpd * t ∧
      signedDailyTokenSlack tpd rpd t < 0 := by
  intro rpd tpd t ht hlt
  dsimp only
  unfold singleCounterRpdAdmits signedDailyTokenSlack
  have hNotRpdLeDiv : ¬ (rpd ≤ tpd / t) := by
    intro hle
    have hmul : rpd * t ≤ tpd := (thm11_mul_le_iff_le_div tpd t rpd ht).mpr hle
    omega
  have hBreachLeRpd : tpd / t + 1 ≤ rpd := by omega
  have hModLt : tpd % t < t := Nat.mod_lt tpd ht
  have hDivMod : t * (tpd / t) + tpd % t = tpd := Nat.div_add_mod tpd t
  have hComm1 : (tpd / t) * t = t * (tpd / t) := Nat.mul_comm (tpd / t) t
  have hDist : (tpd / t + 1) * t = (tpd / t) * t + t := by
    rw [Nat.add_mul, Nat.one_mul]
  have hBreachGtTpd : tpd < (tpd / t + 1) * t := by omega
  refine ⟨hBreachLeRpd, hBreachGtTpd, ?_, Nat.le_refl rpd, hlt, ?_⟩
  · omega
  · omega

#print axioms thm14_single_counter_rpd_breaches_tpd

theorem thm15_quad_lock80_deterministic_safety :
    ∀ (st : QuadState) (lim : QuadLimits) (reqCost tokCost : Nat),
      quadLock80Admit st lim reqCost tokCost = true →
      QuadWithinLimits (applyRequest st reqCost tokCost) lim ∧
      QuadHeadroom20 (applyRequest st reqCost tokCost) lim ∧
      QuadLock80Inv (applyRequest st reqCost tokCost) lim := by
  intro st lim reqCost tokCost hadmit
  unfold quadLock80Admit lock80WindowGate at hadmit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hadmit
  rcases hadmit with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  unfold QuadWithinLimits QuadHeadroom20 QuadLock80Inv applyRequest
  dsimp only
  refine ⟨⟨by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega⟩⟩

#print axioms thm15_quad_lock80_deterministic_safety

theorem thm16_quad_lock80_stream_invariant :
    ∀ (stream : List (Nat × Nat)) (st : QuadState) (lim : QuadLimits),
      QuadLock80Inv st lim →
      QuadLock80Inv (processStream st lim stream) lim ∧
      QuadWithinLimits (processStream st lim stream) lim ∧
      QuadHeadroom20 (processStream st lim stream) lim := by
  intro stream
  induction stream with
  | nil =>
    intro st lim hinv
    dsimp only [processStream]
    unfold QuadLock80Inv at hinv
    rcases hinv with ⟨h1, h2, h3, h4⟩
    refine ⟨⟨h1, h2, h3, h4⟩,
            ⟨by omega, by omega, by omega, by omega⟩,
            ⟨by omega, by omega, by omega, by omega⟩⟩
  | cons hd tl ih =>
    intro st lim hinv
    rcases hd with ⟨reqCost, tokCost⟩
    dsimp only [processStream]
    cases hadm : quadLock80Admit st lim reqCost tokCost
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih st lim hinv
    · simp only [↓reduceIte]
      have hstep := (thm15_quad_lock80_deterministic_safety st lim reqCost tokCost hadm).2.2
      exact ih (applyRequest st reqCost tokCost) lim hstep

#print axioms thm16_quad_lock80_stream_invariant

inductive HttpEvent where
  | ok200
  | notModified304
  deriving Repr, DecidableEq

def githubEventPrimaryCost : HttpEvent → Nat
  | .ok200          => 1
  | .notModified304 => 0

def hfHubEventPrimaryCost : HttpEvent → Nat
  | .ok200          => 1
  | .notModified304 => 1

def tracePrimaryCost (costFn : HttpEvent → Nat) : List HttpEvent → Nat
  | []      => 0
  | e :: es => costFn e + tracePrimaryCost costFn es

def count304Events : List HttpEvent → Nat
  | []                      => 0
  | .ok200 :: es            => count304Events es
  | .notModified304 :: es   => 1 + count304Events es

theorem thm17_shared_nat_304_worker_poll_asymmetry :
    ∀ (workers polls : Nat),
      1 ≤ workers →
      1 ≤ polls →
      githubEventPrimaryCost .notModified304 * (workers * polls) = 0 ∧
      hfHubEventPrimaryCost .notModified304 * (workers * polls) = workers * polls ∧
      1 ≤ hfHubEventPrimaryCost .notModified304 * (workers * polls) := by
  intro workers polls hw hp
  dsimp only [githubEventPrimaryCost, hfHubEventPrimaryCost]
  have hmul : 1 ≤ workers * polls := Nat.mul_le_mul hw hp
  refine ⟨Nat.zero_mul (workers * polls), Nat.one_mul (workers * polls), ?_⟩
  rw [Nat.one_mul]
  exact hmul

#print axioms thm17_shared_nat_304_worker_poll_asymmetry

theorem thm18_trace_304_gap_equals_count :
    ∀ (trace : List HttpEvent),
      tracePrimaryCost githubEventPrimaryCost trace + count304Events trace =
      tracePrimaryCost hfHubEventPrimaryCost trace := by
  intro trace
  induction trace with
  | nil =>
    rfl
  | cons e es ih =>
    cases e with
    | ok200 =>
      dsimp only [tracePrimaryCost, count304Events, githubEventPrimaryCost, hfHubEventPrimaryCost]
      omega
    | notModified304 =>
      dsimp only [tracePrimaryCost, count304Events, githubEventPrimaryCost, hfHubEventPrimaryCost]
      omega

#print axioms thm18_trace_304_gap_equals_count

theorem thm19_graphql_coalescing_savings :
    ∀ (kResources rounds : Nat),
      2 ≤ kResources →
      1 ≤ rounds →
      1 ≤ rounds * (kResources - 1) ∧
      rounds + rounds * (kResources - 1) = rounds * kResources := by
  intro kResources rounds hk hr
  have hk1 : 1 ≤ kResources - 1 := by omega
  have hprod : 1 ≤ rounds * (kResources - 1) := Nat.mul_le_mul hr hk1
  have hsub : 1 + (kResources - 1) = kResources := by omega
  have hdist : rounds * (1 + (kResources - 1)) = rounds * 1 + rounds * (kResources - 1) :=
    Nat.mul_add rounds 1 (kResources - 1)
  rw [hsub, Nat.mul_one] at hdist
  refine ⟨hprod, ?_⟩
  omega

#print axioms thm19_graphql_coalescing_savings

def restSeparateUnits : List Nat → Nat
  | []      => 0
  | _ :: xs => 1 + restSeparateUnits xs

theorem thm20_graphql_list_coalescing_savings :
    ∀ (r1 r2 : Nat) (rest : List Nat),
      1 ≤ restSeparateUnits (r1 :: r2 :: rest) - 1 ∧
      restSeparateUnits (r1 :: r2 :: rest) = rest.length + 2 := by
  intro r1 r2 rest
  induction rest with
  | nil =>
    dsimp only [restSeparateUnits, List.length]
    omega
  | cons x xs ih =>
    dsimp only [restSeparateUnits, List.length] at ih ⊢
    omega

#print axioms thm20_graphql_list_coalescing_savings

theorem thm21_lock80_iff_floor_div :
    ∀ (limit n : Nat), 5 * n ≤ 4 * limit ↔ n ≤ (4 * limit) / 5 := by
  intro limit n
  omega

#print axioms thm21_lock80_iff_floor_div

def githubAuthHourlyLimit : Nat := 5000
def githubUnauthHourlyLimit : Nat := 60

theorem thm22_github_auth_dominates_shared_nat_unauth :
    ∀ (natWorkers : Nat),
      1 ≤ natWorkers →
      let authLock80 := (4 * githubAuthHourlyLimit) / 5
      let unauthLock80 := (4 * githubUnauthHourlyLimit) / 5
      authLock80 = 4000 ∧
      unauthLock80 = 48 ∧
      unauthLock80 / natWorkers ≤ 48 ∧
      unauthLock80 / natWorkers < authLock80 ∧
      authLock80 - unauthLock80 = 3952 := by
  intro natWorkers hw
  dsimp only [githubAuthHourlyLimit, githubUnauthHourlyLimit]
  have hauth : (4 * 5000) / 5 = 4000 := rfl
  have hunauth : (4 * 60) / 5 = 48 := rfl
  rw [hauth, hunauth]
  have hdiv : 48 / natWorkers ≤ 48 := Nat.div_le_self 48 natWorkers
  refine ⟨rfl, rfl, hdiv, by omega, rfl⟩

#print axioms thm22_github_auth_dominates_shared_nat_unauth

def crossrefPoolRps (polite isListQuery : Bool) : Nat :=
  match polite, isListQuery with
  | true, false  => 10
  | true, true   => 3
  | false, false => 5
  | false, true  => 1

theorem thm23_crossref_july2026_pool_asymmetry :
    ∀ (secs : Nat),
      1 ≤ secs →
      crossrefPoolRps true true * secs + 7 * secs = crossrefPoolRps true false * secs ∧
      crossrefPoolRps false true * secs + 4 * secs = crossrefPoolRps false false * secs ∧
      crossrefPoolRps true true * secs < 10 * secs := by
  intro secs hsec
  dsimp only [crossrefPoolRps]
  refine ⟨by omega, by omega, by omega⟩

#print axioms thm23_crossref_july2026_pool_asymmetry

inductive OpenAlexRouteKind where
  | singletonZero
  | worksFilterOne
  | searchTen
  deriving Repr, DecidableEq

def openAlexRouteCredit : OpenAlexRouteKind → Nat
  | .singletonZero  => 0
  | .worksFilterOne => 1
  | .searchTen      => 10

def openAlexDailyCap : Bool → Nat
  | true  => 10000
  | false => 1000

theorem thm24_openalex_singleton_zero_credit_escape :
    ∀ (calls : Nat),
      openAlexRouteCredit .singletonZero * calls ≤ openAlexDailyCap false ∧
      openAlexDailyCap false * 10 = openAlexDailyCap true ∧
      (1001 ≤ calls → openAlexDailyCap false < openAlexRouteCredit .worksFilterOne * calls) ∧
      (101 ≤ calls → openAlexDailyCap false < openAlexRouteCredit .searchTen * calls) := by
  intro calls
  dsimp only [openAlexRouteCredit, openAlexDailyCap]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro h1; omega
  · intro h2; omega

#print axioms thm24_openalex_singleton_zero_credit_escape

def anthropicBatch1hWriteCost (baseCost : Nat) : Nat :=
  (2 * baseCost) / 2

def anthropicSync5mWriteScaled4 (baseCost : Nat) : Nat :=
  5 * baseCost

def anthropicBatchReadCost20 (baseCost : Nat) : Nat :=
  baseCost / 20

theorem thm25_anthropic_1h_batch_cache_parity :
    ∀ (baseCost : Nat),
      0 < baseCost →
      anthropicBatch1hWriteCost baseCost = baseCost ∧
      4 * anthropicBatch1hWriteCost baseCost < anthropicSync5mWriteScaled4 baseCost ∧
      anthropicBatchReadCost20 baseCost + (19 * baseCost) / 20 ≤ baseCost := by
  intro baseCost hpos
  unfold anthropicBatch1hWriteCost anthropicSync5mWriteScaled4 anthropicBatchReadCost20
  refine ⟨by omega, by omega, by omega⟩

#print axioms thm25_anthropic_1h_batch_cache_parity

def cfQueueChunks (payloadBytes : Nat) : Nat :=
  if payloadBytes == 0 then 1 else (payloadBytes + 63999) / 64000

def cfQueueStandardOps (payloadBytes retries : Nat) (dlqWrite : Bool) : Nat :=
  cfQueueChunks payloadBytes * (3 + retries + (if dlqWrite then 2 else 0))

theorem thm26_cloudflare_queues_chunk_multiplier :
    ∀ (payloadBytes : Nat),
      1 ≤ payloadBytes →
      payloadBytes ≤ 64000 →
      cfQueueChunks payloadBytes = 1 ∧
      cfQueueStandardOps payloadBytes 0 false = 3 ∧
      cfQueueStandardOps payloadBytes 3 true = 8 ∧
      3333 * cfQueueStandardOps payloadBytes 0 false ≤ 10000 ∧
      10000 < 3334 * cfQueueStandardOps payloadBytes 0 false := by
  intro payloadBytes hlo hhi
  unfold cfQueueStandardOps cfQueueChunks
  have hnez : (payloadBytes == 0) = false := by
    cases payloadBytes with
    | zero => omega
    | succ k => rfl
  simp only [hnez, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

#print axioms thm26_cloudflare_queues_chunk_multiplier

end DriftWatchPandoraNcDialectSoundness

namespace DriftWatch.BountyGateAndBillingCap

/-- Tier-2 Open Source (`github.com/cloudflare`) payout cap by severity `0..3` in micro-USD. -/
def cfTier2OssCapMicroUsd (sev : Nat) : Nat :=
  match sev with
  | 0 => 250000000
  | 1 => 750000000
  | 2 => 1750000000
  | _ => 3500000000

/-- Tier-1 Production (including MCP OAuth/Consent & AI Agent Config Injection) cap in micro-USD. -/
def cfTier1ProdCapMicroUsd (sev : Nat) : Nat :=
  match sev with
  | 0 => 500000000
  | 1 => 750000000
  | 2 => 3000000000
  | _ => 10000000000

/-- Effective payout ceiling in micro-USD incorporating paused-program veto and Cloudflare's
    2026-11-02 `250 USD` (`250,000,000` micro-USD) cap on pure billing/plan-enforcement bypasses.
    `scopeClass = 0` denotes Tier-2 OSS; nonzero denotes Tier-1 Prod/MCP/Agent. -/
def effectiveBountyCapMicroUsd
    (active : Bool)
    (scopeClass sev : Nat)
    (isBillingBypass securityBoundaryCrossed : Bool) : Nat :=
  if !active then
    0
  else if isBillingBypass && !securityBoundaryCrossed then
    250000000
  else
    match scopeClass with
    | 0 => cfTier2OssCapMicroUsd sev
    | _ => cfTier1ProdCapMicroUsd sev

/-- HackerOne admission gate with optional trial-report carveout and minimum PoC rigor guard. -/
def hackerOneAdmissible
    (active trialEnabled : Bool)
    (rep reqRep signalBps reqSignalBps ageDays reqAgeDays trialRem pocQualityBps minQualityBps : Nat) : Bool :=
  if !active then
    false
  else if decide (reqRep <= rep) && decide (reqSignalBps <= signalBps) && decide (reqAgeDays <= ageDays) then
    true
  else if trialEnabled && decide (0 < trialRem) && decide (minQualityBps <= pocQualityBps) then
    true
  else
    false

/-- curl 2026-10-20 human-only concise security report intake predicate. -/
def curlIntakeAccepted (aiAssisted : Bool) (proseSentences pocLines : Nat) : Bool :=
  (!aiAssisted) && decide (proseSentences <= 6) && decide (pocLines <= 30)

/-- Solo independent researcher eligibility gate for external refereed grants. -/
def soloRefereedGrantAdmissible
    (allowsIndividual allowsTurkiye requiresPhd : Bool)
    (upfrontFeeMicroUsd nowEpoch submissionDeadlineEpoch : Nat) : Bool :=
  allowsIndividual &&
  allowsTurkiye &&
  (!requiresPhd) &&
  decide (upfrontFeeMicroUsd = 0) &&
  decide (nowEpoch <= submissionDeadlineEpoch)

/-- Indicator for the aggregator announcement-date trap (submission closed, winner announcement future). -/
def inAnnouncementAfterCloseWindow
    (nowEpoch submissionDeadlineEpoch announcementEpoch : Nat) : Bool :=
  decide (submissionDeadlineEpoch < nowEpoch) && decide (nowEpoch <= announcementEpoch)

/-- Overhead deduction in micro-USD: capped at 10% for universities, 0 for individuals (CLR Fund). -/
def overheadDeductionMicroUsd (isUniversity : Bool) (grossAwardMicroUsd : Nat) : Nat :=
  if isUniversity then grossAwardMicroUsd / 10 else 0

/-- Basis-point-scaled expected net value: `(pAcceptBps * capMicroUsd : Int) - 10000 * effortMicroUsd`. -/
def netExpectedBountyScaled (pAcceptBps capMicroUsd effortMicroUsd : Nat) : Int :=
  ((pAcceptBps * capMicroUsd : Nat) : Int) - ((10000 * effortMicroUsd : Nat) : Int)

/-- 6-slot supermodular readiness gate returning up to `10,000 bps`. -/
def bountyGrantGate6Bps (b0 b1 b2 b3 b4 b5 : Bool) : Int :=
  let s0 : Int := if b0 then 1400 else 0
  let s1 : Int := if b1 then 1500 else 0
  let s2 : Int := if b2 then 1500 else 0
  let s3 : Int := if b3 then 1400 else 0
  let s4 : Int := if b4 then 1500 else 0
  let s5 : Int := if b5 then 1500 else 0
  let syn01 : Int := if b0 && b1 then 300 else 0
  let syn23 : Int := if b2 && b3 then 400 else 0
  let syn45 : Int := if b4 && b5 then 500 else 0
  s0 + s1 + s2 + s3 + s4 + s5 + syn01 + syn23 + syn45

theorem bg01_paused_or_discontinued_bounty_zero_cap
    (scopeClass sev : Nat) (isBilling secCrossed : Bool) :
    effectiveBountyCapMicroUsd false scopeClass sev isBilling secCrossed = 0 := by
  rfl

theorem bg02_hard_account_gate_blocks_new_researcher
    (active : Bool)
    (rep reqRep signalBps reqSignalBps ageDays reqAgeDays trialRem pocQ minQ : Nat)
    (hBelow : rep < reqRep ∨ signalBps < reqSignalBps ∨ ageDays < reqAgeDays) :
    hackerOneAdmissible active false rep reqRep signalBps reqSignalBps ageDays reqAgeDays trialRem pocQ minQ = false := by
  unfold hackerOneAdmissible
  cases active with
  | false => rfl
  | true =>
    rcases hBelow with hRep | hSig | hAge
    · have hNot : ¬ (reqRep <= rep) := Nat.not_le.mpr hRep
      simp [hNot]
    · have hNot : ¬ (reqSignalBps <= signalBps) := Nat.not_le.mpr hSig
      simp [hNot]
    · have hNot : ¬ (reqAgeDays <= ageDays) := Nat.not_le.mpr hAge
      simp [hNot]

theorem bg03_trial_carveout_admits_high_rigor_poc
    (reqRep reqSignalBps reqAgeDays trialRem pocQ minQ : Nat)
    (hSlot : 0 < trialRem)
    (hQual : minQ <= pocQ) :
    hackerOneAdmissible true true 0 reqRep 0 reqSignalBps 0 reqAgeDays trialRem pocQ minQ = true := by
  unfold hackerOneAdmissible
  by_cases hFull : reqRep <= 0 ∧ reqSignalBps <= 0 ∧ reqAgeDays <= 0
  · rcases hFull with ⟨h1, h2, h3⟩
    simp [h1, h2, h3]
  · simp [hSlot, hQual]

theorem bg04_trial_slot_protected_against_low_rigor_poc
    (rep reqRep signalBps reqSignalBps ageDays reqAgeDays trialRem pocQ minQ : Nat)
    (hUnest : signalBps < reqSignalBps)
    (hLowQ : pocQ < minQ) :
    hackerOneAdmissible true true rep reqRep signalBps reqSignalBps ageDays reqAgeDays trialRem pocQ minQ = false := by
  unfold hackerOneAdmissible
  have hNotSig : ¬ (reqSignalBps <= signalBps) := Nat.not_le.mpr hUnest
  have hNotQ : ¬ (minQ <= pocQ) := Nat.not_le.mpr hLowQ
  simp [hNotSig, hNotQ]

theorem bg05_cloudflare_billing_bypass_capped_at_250_usd
    (active : Bool) (scopeClass sev : Nat) :
    effectiveBountyCapMicroUsd active scopeClass sev true false <= 250000000 := by
  unfold effectiveBountyCapMicroUsd
  cases active <;> simp

theorem bg06_tier2_oss_and_tier1_mcp_strictly_dominate_billing_cap :
    effectiveBountyCapMicroUsd true 1 3 true false < effectiveBountyCapMicroUsd true 0 3 false false ∧
    effectiveBountyCapMicroUsd true 0 3 false false < effectiveBountyCapMicroUsd true 1 3 false true := by
  unfold effectiveBountyCapMicroUsd cfTier2OssCapMicroUsd cfTier1ProdCapMicroUsd
  simp

theorem bg07_naive_cvss_high_or_crit_overestimates_billing_by_at_least_2750_usd
    (sev : Nat) (hHighOrCrit : 2 <= sev) :
    effectiveBountyCapMicroUsd true 1 sev true false + 2750000000 <= cfTier1ProdCapMicroUsd sev := by
  unfold effectiveBountyCapMicroUsd cfTier1ProdCapMicroUsd
  match sev with
  | 0 => omega
  | 1 => omega
  | 2 => simp
  | _ + 3 => simp

theorem bg08_curl_concise_human_intake_rejects_ai_or_bloat
    (aiAssisted : Bool) (proseSentences pocLines : Nat)
    (hBad : aiAssisted = true ∨ 6 < proseSentences ∨ 30 < pocLines) :
    curlIntakeAccepted aiAssisted proseSentences pocLines = false := by
  unfold curlIntakeAccepted
  rcases hBad with hAi | hProse | hPoc
  · simp [hAi]
  · have hNotP : ¬ (proseSentences <= 6) := Nat.not_le.mpr hProse
    simp [hNotP]
  · have hNotL : ¬ (pocLines <= 30) := Nat.not_le.mpr hPoc
    simp [hNotL]

theorem bg09_announcement_window_does_not_reopen_closed_grant
    (ind tr phd : Bool) (fee nowEp subEp annEp : Nat)
    (hTrap : inAnnouncementAfterCloseWindow nowEp subEp annEp = true) :
    soloRefereedGrantAdmissible ind tr phd fee nowEp subEp = false := by
  unfold inAnnouncementAfterCloseWindow at hTrap
  unfold soloRefereedGrantAdmissible
  have hClosed : subEp < nowEp := by
    cases h1 : decide (subEp < nowEp) <;> simp [h1] at hTrap
    exact of_decide_eq_true h1
  have hNotLe : ¬ (nowEp <= subEp) := Nat.not_le.mpr hClosed
  simp [hNotLe]

theorem bg10_phd_entity_country_or_fee_blocks_solo_grant
    (ind tr phd : Bool) (fee nowEp subEp : Nat)
    (hDisq : ind = false ∨ tr = false ∨ phd = true ∨ 0 < fee) :
    soloRefereedGrantAdmissible ind tr phd fee nowEp subEp = false := by
  unfold soloRefereedGrantAdmissible
  rcases hDisq with hI | hT | hP | hF
  · simp [hI]
  · simp [hT]
  · simp [hP]
  · have hNe : fee ≠ 0 := by omega
    simp [hNe]

theorem bg11_clr_solo_profile_admitted_with_zero_overhead
    (nowEp subEp grossMicroUsd : Nat)
    (hOpen : nowEp <= subEp) :
    soloRefereedGrantAdmissible true true false 0 nowEp subEp = true ∧
      overheadDeductionMicroUsd false grossMicroUsd = 0 := by
  unfold soloRefereedGrantAdmissible overheadDeductionMicroUsd
  simp [hOpen]

theorem bg12_trial_slot_escrow_conservation
    (used inflight rem cap r : Nat)
    (hInv : used + inflight + rem = cap)
    (hAdmit : r <= rem) :
    let inflight1 := inflight + r
    let rem1 := rem - r
    let used2 := used + r
    let inflight2 := inflight1 - r
    used + inflight1 + rem1 = cap ∧
      used2 + inflight2 + rem1 = cap := by
  dsimp only
  refine ⟨by omega, by omega⟩

theorem bg13_ev_router_strictly_prefers_oss_or_mcp_over_capped_billing
    (pAcceptBps effortMicroUsd : Nat)
    (hPos : 0 < pAcceptBps) :
    netExpectedBountyScaled pAcceptBps (effectiveBountyCapMicroUsd true 1 3 true false) effortMicroUsd <
      netExpectedBountyScaled pAcceptBps (effectiveBountyCapMicroUsd true 0 3 false false) effortMicroUsd ∧
    netExpectedBountyScaled pAcceptBps (effectiveBountyCapMicroUsd true 0 3 false false) effortMicroUsd <
      netExpectedBountyScaled pAcceptBps (effectiveBountyCapMicroUsd true 1 3 false true) effortMicroUsd := by
  have hCap0 : effectiveBountyCapMicroUsd true 1 3 true false = 250000000 := rfl
  have hCap1 : effectiveBountyCapMicroUsd true 0 3 false false = 3500000000 := rfl
  have hCap2 : effectiveBountyCapMicroUsd true 1 3 false true = 10000000000 := rfl
  rw [hCap0, hCap1, hCap2]
  unfold netExpectedBountyScaled
  omega

theorem bg14_gate6_strict_supermodularity_and_10000_ceiling
    (b2 b3 b4 b5 : Bool) :
    bountyGrantGate6Bps true true true true true true = 10000 ∧
    bountyGrantGate6Bps true false b2 b3 b4 b5 + bountyGrantGate6Bps false true b2 b3 b4 b5 <
      bountyGrantGate6Bps true true b2 b3 b4 b5 + bountyGrantGate6Bps false false b2 b3 b4 b5 := by
  unfold bountyGrantGate6Bps
  simp
  omega

#print axioms bg01_paused_or_discontinued_bounty_zero_cap
#print axioms bg02_hard_account_gate_blocks_new_researcher
#print axioms bg03_trial_carveout_admits_high_rigor_poc
#print axioms bg04_trial_slot_protected_against_low_rigor_poc
#print axioms bg05_cloudflare_billing_bypass_capped_at_250_usd
#print axioms bg06_tier2_oss_and_tier1_mcp_strictly_dominate_billing_cap
#print axioms bg07_naive_cvss_high_or_crit_overestimates_billing_by_at_least_2750_usd
#print axioms bg08_curl_concise_human_intake_rejects_ai_or_bloat
#print axioms bg09_announcement_window_does_not_reopen_closed_grant
#print axioms bg10_phd_entity_country_or_fee_blocks_solo_grant
#print axioms bg11_clr_solo_profile_admitted_with_zero_overhead
#print axioms bg12_trial_slot_escrow_conservation
#print axioms bg13_ev_router_strictly_prefers_oss_or_mcp_over_capped_billing
#print axioms bg14_gate6_strict_supermodularity_and_10000_ceiling

end DriftWatch.BountyGateAndBillingCap
