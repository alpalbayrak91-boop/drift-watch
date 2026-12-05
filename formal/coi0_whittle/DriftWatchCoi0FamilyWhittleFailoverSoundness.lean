-- SPDX-FileCopyrightText: 2026 Alp Albayrak
-- SPDX-License-Identifier: MIT
/-
  DriftWatchCoi0FamilyWhittleFailoverSoundness.lean
  KONU-5-FIRSAT-KOTA-RADARI | Coi0FamilyWhittleFailoverGuard (2026-12-05)
  Dayanaklar: BLG-E01FE8CE, BLG-3A96A107, BLG-AA095F8D, BLG-628843FA,
              TRT-BDA23369, TRT-BB996EFF.
  KURAL-3 Uyum: Sifir ASCII-36 sembolu (para birimi yalniz USD).
  Derleme Hedefi: Pure-Init Lean 4 (sifir dis import, sifir sorry, sifir ozel aksiyom).

  ==============================================================================
  KANIT KURALI (b) KAPSAM VE SINIR BEYANI
  ==============================================================================
  1. GENEL SEMBOLIK (forall) OLARAK KANITLANANLAR (T1..T14 — `decide` TAKTIGI
     KULLANILMADAN, yapisal tumevarim, mantiksal yikim ve `omega` ile tum sonlu
     veya keyfi uzunluktaki `slots`/`priorReferees` ve tam sayi parametrelerinde):
     - T1  (thm01_routeSlot_coi0_producer_exclusion):
           Keyfi `slots` ve `req` icin `routeSlot slots req = Decision.routed s`
           ise `s.accountId != req.producerAccount` (COI=0 uretici dislama).
     - T2  (thm02_routeSlot_prior_referees_exclusion):
           Keyfi `slots` ve `req` icin `routeSlot slots req = Decision.routed s`
           ise `s.accountId notin req.priorReferees` (onceki hakemleri dislama).
     - T3  (thm03_routeSlot_required_family_and_no_hydrogen):
           Secilen yuva asla alt-sinif `ModelFamily.hydrogen` olamaz ve
           `req.requiredFamily = some fam` verildiginde `s.activeFamily = fam` zorunludur.
     - T4  (thm04_routeSlot_disjoint_producer_family):
           `req.requireDisjointFamily = true` iken secilen yuvanin canli model
           ailesi uretici model ailesinden ayrdir (`s.activeFamily != req.producerFamily`).
     - T5  (thm05_routeSlot_concurrency_and_cliff_reserve_soundness):
           Secilen yuvada `s.healthy = true`, `s.cooldownSec = 0`,
           `s.inFlight < s.maxConcurrency`, `cliffReserveBps s.tRemSec < s.remainingBps`
           ve `cliffReserveBps s.tRemSec + req.costBps <= s.remainingBps` saglanir.
     - T6  (thm06_cliffReserveBps_monotone_and_bounded):
           Tum `t1 <= t2` icin `800 <= cliffReserveBps t1 <= cliffReserveBps t2 <= 2000`.
     - T7  (thm07_whittleIndexBps_monotone_remaining_antitone_hazard):
           Whittle indeksi kalan kota (`remainingBps`) ile monoton artan (kesin artis
           dahil) ve `429` tehlike cezasi (`hazardBps`) ile monoton azalandir.
     - T8  (thm08_fail_closed_completeness_and_whittle_maximality):
           Uygun aday kumesi bossa ve ancak o zaman karar `Decision.deferUntilReset`
           olur; secilen yuva tum uygun adaylar icinde Whittle skorunu maksimize eder.
     - T9  (thm09_twin_referee_carbon_neon_orthogonality):
           Ikiz-hakem (`routeTwinCarbonNeon`) atamasi `some (s1, s2)` dondugunde
           `s1.accountId != s2.accountId`, `s1.activeFamily != s2.activeFamily`,
           `s1.activeFamily = carbon`, `s2.activeFamily = neon` ve her iki hesap da
           ureticiden ve `priorReferees` listesinden ayrdir.
     - T10 (thm10_defer_dominates_panic_failover_threshold):
           `penalty429 * p429 > deferDelayCost + reward -> netUtilityDefer > netUtilityPanic`.
     - T11 (thm11_defer_dominates_panic_bps_bernoulli_threshold):
           10,000-bps Bernoulli olasilik olceginde `(penalty429 + reward) * p429Bps >
           10000 * deferDelayCost -> netUtilityDeferBps > netUtilityPanicBps`.
     - T12 (thm12_deterministic_filter_and_singleton_idempotence):
           Uygunluk on-filtresi altinda idempotentlik ve secilen yuvanin tekil listede
           yeniden sorgulanmasinda karar degismezligi.
     - T13 (thm13_candidate_narrowing_safety_preservation):
           Aday havuzunun keyfi bir alt-listeye daraltilmasinda tum COI=0, model ailesi,
           eszamanlilik ve ucurum-rezervi guvenlik degismezlerinin korunumu.
     - T14 (thm14_permutation_decision_and_score_invariance):
           Aday listesinin keyfi permutasyonunda (uyelik esdegerliginde) `deferUntilReset`
           durumu, optimal Whittle skoru, esitlik bozucu `slotId` ve (benzersiz `slotId`
           varsayiminda) tam `Decision` cikti esitligi korunur.

  2. SONLU TANIK (`decide`) OLARAK KANITLANANLAR (W1..W3 — ACIKCA `decide` ETIKETLI):
     - W1 (witness01_trt_bb996eff_port9318_carbon_drift_decide):
           TRT-BB996EFF / BLG-628843FA canli vakasinda saf Whittle'in COI ihlali yaptigi,
           yalniz-hesap COI yönlendiricisinin port 9318 (`mulayimabi98`, `carbon`'a dusmus)
           yuvasina gorev atadigi, `routeSlot`'un ise temiz `neon` yuvasina (`parska97`)
           yonlendirdigi somut tanik (`by decide`).
     - W2 (witness02_cliff_boundary_fail_closed_defer_decide):
           BLG-AA095F8D / BLG-E01FE8CE ucurum-alti (`remainingBps <= cliffReserveBps`) ve
           dolu eszamanlilik durumunda panik-failover yerine `Decision.deferUntilReset`
           verildiginin somut tanigi (`by decide`).
     - W3 (witness03_twin_referee_hydrogen_and_alias_rejection_decide):
           Yuksek kotali `hydrogen` yuvasini ve ayni hesabin ikinci oturumunu reddedip
           dikgen (`carbon`, `neon`) ikiz hakem atayan somut tanik (`by decide`).

  3. KANITLANMAYANLAR (SINIRLAR):
     - Fiziksel HTTP/CDP ag zaman asimlari, saglayici tarafi saat kaymasi (clock skew)
       ve surekli-zamanli stokastik varis surecleri bu soyut modelin kapsami disindadir.
     - 500 tohumlu Ortak Rastgele Sayilar (CRN-500) Monte Carlo istatistiksel ortalamalari
       Lean icinde degil, eslik eden Python simülasyon testinde sayisal olarak dogrulanir.
  ==============================================================================
-/

namespace DriftWatch.Coi0FamilyWhittleFailover

inductive ModelFamily where
  | carbon
  | neon
  | argon
  | hydrogen
  deriving DecidableEq, Repr

structure SlotState where
  slotId         : Nat
  port           : Nat
  accountId      : Nat
  activeFamily   : ModelFamily
  remainingBps   : Nat
  tRemSec        : Nat
  inFlight       : Nat
  maxConcurrency : Nat
  cooldownSec    : Nat
  healthy        : Bool
  baseRewardBps  : Nat
  hazardBps      : Nat
  deriving DecidableEq, Repr

structure FailoverRequest where
  producerAccount       : Nat
  producerFamily        : ModelFamily
  priorReferees         : List Nat
  requiredFamily        : Option ModelFamily
  requireDisjointFamily : Bool
  costBps               : Nat
  deriving DecidableEq, Repr

inductive Decision where
  | routed (slot : SlotState)
  | deferUntilReset
  deriving DecidableEq, Repr

/-- Kalan sifirlanma suresine (`tRemSec`) bagli dinamik ucurum rezervi (800..2000 bps). -/
def cliffReserveBps (tRemSec : Nat) : Nat :=
  800 + (if tRemSec ≥ 3600 then 1200 else tRemSec / 3)

/-- Tam sayi olcekli Whittle indeks skoru (bps). -/
def whittleIndexBps (baseRewardBps remainingBps tRemSec inFlight hazardBps : Nat) : Int :=
  (baseRewardBps : Int)
    + 2 * (remainingBps : Int)
    - (cliffReserveBps tRemSec : Int)
    - 250 * (inFlight : Int)
    - 3 * (hazardBps : Int)

def slotWhittleScore (s : SlotState) : Int :=
  whittleIndexBps s.baseRewardBps s.remainingBps s.tRemSec s.inFlight s.hazardBps

def memAccount (acc : Nat) : List Nat → Bool
  | [] => false
  | h :: t => if acc == h then true else memAccount acc t

def matchesRequiredFamily (active : ModelFamily) : Option ModelFamily → Bool
  | none => true
  | some fam => active == fam

/-- COI=0 + Model Ailesi + Ucurum Rezervi + Eszamanlilik birlesik uygunluk kapisi. -/
def isEligibleSlot (s : SlotState) (req : FailoverRequest) : Bool :=
  s.healthy &&
  (s.cooldownSec == 0) &&
  (s.accountId != req.producerAccount) &&
  !(memAccount s.accountId req.priorReferees) &&
  (s.activeFamily != ModelFamily.hydrogen) &&
  matchesRequiredFamily s.activeFamily req.requiredFamily &&
  (!req.requireDisjointFamily || (s.activeFamily != req.producerFamily)) &&
  decide (s.inFlight < s.maxConcurrency) &&
  decide (cliffReserveBps s.tRemSec < s.remainingBps) &&
  decide (cliffReserveBps s.tRemSec + req.costBps ≤ s.remainingBps)

/-- Deterministik Whittle karsilastirici (esit skorda kucuk `slotId` kazanir). -/
def betterCandidate (cand incumbent : SlotState) : Bool :=
  if slotWhittleScore cand > slotWhittleScore incumbent then true
  else if slotWhittleScore cand = slotWhittleScore incumbent then
    decide (cand.slotId < incumbent.slotId)
  else false

def selectBestEligible (slots : List SlotState) (req : FailoverRequest) : Option SlotState :=
  match slots with
  | [] => none
  | s :: rest =>
    let tailBest := selectBestEligible rest req
    if isEligibleSlot s req then
      match tailBest with
      | none => some s
      | some b => if betterCandidate s b then some s else some b
    else
      tailBest

/-- Ana fail-closed yönlendirici (`Coi0FamilyWhittleFailoverGuard`). -/
def routeSlot (slots : List SlotState) (req : FailoverRequest) : Decision :=
  match selectBestEligible slots req with
  | some s => Decision.routed s
  | none => Decision.deferUntilReset

/-- Karsi-ornek karsilastirmasi icin Saf Whittle (COI-koru, aile-koru, ucurum-koru). -/
def selectBestByFilter (flt : SlotState → Bool) (slots : List SlotState) : Option SlotState :=
  match slots with
  | [] => none
  | s :: rest =>
    let tailBest := selectBestByFilter flt rest
    if flt s then
      match tailBest with
      | none => some s
      | some b => if betterCandidate s b then some s else some b
    else
      tailBest

def routeNaiveWhittle (slots : List SlotState) : Decision :=
  match selectBestByFilter (fun s => s.healthy && (s.cooldownSec == 0)) slots with
  | some s => Decision.routed s
  | none => Decision.deferUntilReset

/-- Karsi-ornek karsilastirmasi icin Yalniz-Hesap COI yönlendiricisi (aile ve ucurum koru). -/
def routeAccountOnlyCoi (slots : List SlotState) (req : FailoverRequest) : Decision :=
  let flt := fun (s : SlotState) =>
    s.healthy &&
    (s.cooldownSec == 0) &&
    (s.accountId != req.producerAccount) &&
    !(memAccount s.accountId req.priorReferees) &&
    decide (s.inFlight < s.maxConcurrency)
  match selectBestByFilter flt slots with
  | some s => Decision.routed s
  | none => Decision.deferUntilReset

/-- Ikiz-hakem (1. Carbon, 2. Neon) ardisik dikgen yönlendirici. -/
def routeTwinCarbonNeon
    (slots : List SlotState)
    (producerAccount : Nat)
    (producerFamily : ModelFamily)
    (priorReferees : List Nat)
    (costBps : Nat) : Option (SlotState × SlotState) :=
  let reqCarbon : FailoverRequest := {
    producerAccount := producerAccount
    producerFamily := producerFamily
    priorReferees := priorReferees
    requiredFamily := some ModelFamily.carbon
    requireDisjointFamily := false
    costBps := costBps
  }
  match routeSlot slots reqCarbon with
  | Decision.deferUntilReset => none
  | Decision.routed s1 =>
    let reqNeon : FailoverRequest := {
      producerAccount := producerAccount
      producerFamily := s1.activeFamily
      priorReferees := s1.accountId :: priorReferees
      requiredFamily := some ModelFamily.neon
      requireDisjointFamily := true
      costBps := costBps
    }
    match routeSlot slots reqNeon with
    | Decision.deferUntilReset => none
    | Decision.routed s2 => some (s1, s2)

/-- Panik-failover vs `deferUntilReset` beklenen net fayda fonksiyonlari. -/
def netUtilityDefer (deferDelayCost : Int) : Int :=
  -deferDelayCost

def netUtilityPanic (reward penalty429 p429 : Int) : Int :=
  reward - penalty429 * p429

def netUtilityDeferBps (reward deferDelayCost : Int) : Int :=
  10000 * (reward - deferDelayCost)

def netUtilityPanicBps (reward penalty429 p429Bps : Int) : Int :=
  (10000 - p429Bps) * reward - p429Bps * penalty429

/-! ### Yapisal Yardimci Lemmalar (Genel Sembolik) -/

theorem memAccount_eq_true_iff (acc : Nat) (xs : List Nat) :
    memAccount acc xs = true ↔ acc ∈ xs := by
  induction xs with
  | nil =>
    simp [memAccount]
  | cons h t ih =>
    unfold memAccount
    cases hbeq : (acc == h)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : acc ≠ h := by
        intro heq
        rw [heq] at hbeq
        simp at hbeq
      simp [ih, hne]
    · simp only [↓reduceIte, true_iff]
      have heq : acc = h := LawfulBEq.eq_of_beq hbeq
      rw [heq]
      exact List.Mem.head t

theorem selectBestEligible_mem_and_eligible
    (slots : List SlotState) (req : FailoverRequest) (s : SlotState)
    (hsel : selectBestEligible slots req = some s) :
    s ∈ slots ∧ isEligibleSlot s req = true := by
  induction slots generalizing s with
  | nil =>
    simp [selectBestEligible] at hsel
  | cons hd tl ih =>
    unfold selectBestEligible at hsel
    cases helig : isEligibleSlot hd req
    · simp [helig] at hsel
      obtain ⟨hmem, he⟩ := ih s hsel
      exact ⟨List.Mem.tail hd hmem, he⟩
    · simp [helig] at hsel
      cases htail : selectBestEligible tl req with
      | none =>
        simp [htail] at hsel
        subst hsel
        exact ⟨List.Mem.head tl, helig⟩
      | some b =>
        simp [htail] at hsel
        cases hbet : betterCandidate hd b
        · simp [hbet] at hsel
          subst hsel
          obtain ⟨hmem, he⟩ := ih b htail
          exact ⟨List.Mem.tail hd hmem, he⟩
        · simp [hbet] at hsel
          subst hsel
          exact ⟨List.Mem.head tl, helig⟩

theorem selectBestEligible_eq_none_iff
    (slots : List SlotState) (req : FailoverRequest) :
    selectBestEligible slots req = none ↔ (∀ s ∈ slots, isEligibleSlot s req = false) := by
  induction slots with
  | nil =>
    simp [selectBestEligible]
  | cons hd tl ih =>
    unfold selectBestEligible
    cases helig : isEligibleSlot hd req
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      constructor
      · intro htl s hmem
        cases hmem with
        | head => exact helig
        | tail _ hm => exact htl s hm
      · intro hall s hm
        exact hall s (List.Mem.tail hd hm)
    · simp only [↓reduceIte]
      constructor
      · intro hnone
        cases htail : selectBestEligible tl req with
        | none =>
          rw [htail] at hnone
          simp at hnone
        | some b =>
          rw [htail] at hnone
          cases hbet : betterCandidate hd b <;> simp [hbet] at hnone
      · intro hall
        have hfalse := hall hd (List.Mem.head tl)
        rw [helig] at hfalse
        contradiction

theorem routeSlot_routed_iff
    (slots : List SlotState) (req : FailoverRequest) (s : SlotState) :
    routeSlot slots req = Decision.routed s ↔ selectBestEligible slots req = some s := by
  unfold routeSlot
  cases selectBestEligible slots req <;> simp

theorem routeSlot_defer_iff
    (slots : List SlotState) (req : FailoverRequest) :
    routeSlot slots req = Decision.deferUntilReset ↔ selectBestEligible slots req = none := by
  unfold routeSlot
  cases selectBestEligible slots req <;> simp

theorem isEligibleSlot_unpack (s : SlotState) (req : FailoverRequest)
    (h : isEligibleSlot s req = true) :
    s.healthy = true ∧
    s.cooldownSec = 0 ∧
    s.accountId ≠ req.producerAccount ∧
    s.accountId ∉ req.priorReferees ∧
    s.activeFamily ≠ ModelFamily.hydrogen ∧
    matchesRequiredFamily s.activeFamily req.requiredFamily = true ∧
    (req.requireDisjointFamily = true → s.activeFamily ≠ req.producerFamily) ∧
    s.inFlight < s.maxConcurrency ∧
    cliffReserveBps s.tRemSec < s.remainingBps ∧
    cliffReserveBps s.tRemSec + req.costBps ≤ s.remainingBps := by
  unfold isEligibleSlot at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  have hcoold : s.cooldownSec = 0 := LawfulBEq.eq_of_beq h2
  have hprod : s.accountId ≠ req.producerAccount := by
    intro heq
    rw [heq] at h3
    simp at h3
  have hprior : s.accountId ∉ req.priorReferees := by
    intro hmem
    have hmtrue : memAccount s.accountId req.priorReferees = true :=
      (memAccount_eq_true_iff s.accountId req.priorReferees).mpr hmem
    rw [hmtrue] at h4
    contradiction
  have hhyd : s.activeFamily ≠ ModelFamily.hydrogen := by
    intro heq
    rw [heq] at h5
    simp at h5
  have hdisj : req.requireDisjointFamily = true → s.activeFamily ≠ req.producerFamily := by
    intro hreq heq
    rw [hreq, heq] at h7
    simp at h7
  exact ⟨h1, hcoold, hprod, hprior, hhyd, h6, hdisj, h8, h9, h10⟩

theorem betterCandidate_true_iff (cand inc : SlotState) :
    betterCandidate cand inc = true →
    slotWhittleScore inc < slotWhittleScore cand ∨
      (slotWhittleScore cand = slotWhittleScore inc ∧ cand.slotId < inc.slotId) := by
  unfold betterCandidate
  intro h
  split at h
  · left; omega
  · split at h
    · right
      simp only [decide_eq_true_eq] at h
      exact ⟨‹_›, h⟩
    · contradiction

theorem betterCandidate_false_iff (cand inc : SlotState) :
    betterCandidate cand inc = false →
    slotWhittleScore cand < slotWhittleScore inc ∨
      (slotWhittleScore cand = slotWhittleScore inc ∧ inc.slotId ≤ cand.slotId) := by
  unfold betterCandidate
  intro h
  split at h
  · contradiction
  · split at h
    · simp only [decide_eq_false_iff_not] at h
      right
      exact ⟨‹_›, by omega⟩
    · left
      omega

theorem selectBestEligible_optimal
    (slots : List SlotState) (req : FailoverRequest) (s c : SlotState)
    (hsel : selectBestEligible slots req = some s)
    (hc_mem : c ∈ slots)
    (hc_elig : isEligibleSlot c req = true) :
    slotWhittleScore c ≤ slotWhittleScore s ∧
    (slotWhittleScore c = slotWhittleScore s → s.slotId ≤ c.slotId) := by
  induction slots generalizing s with
  | nil =>
    cases hc_mem
  | cons hd tl ih =>
    unfold selectBestEligible at hsel
    cases helig_hd : isEligibleSlot hd req
    · simp [helig_hd] at hsel
      cases hc_mem with
      | head =>
        rw [hc_elig] at helig_hd
        contradiction
      | tail _ hc_tl =>
        exact ih s hsel hc_tl
    · simp [helig_hd] at hsel
      cases htail : selectBestEligible tl req with
      | none =>
        simp [htail] at hsel
        subst hsel
        cases hc_mem with
        | head =>
          exact ⟨by omega, fun _ => by omega⟩
        | tail _ hc_tl =>
          have hall := (selectBestEligible_eq_none_iff tl req).mp htail
          have hfalse := hall c hc_tl
          rw [hc_elig] at hfalse
          contradiction
      | some b =>
        simp [htail] at hsel
        cases hbet : betterCandidate hd b
        · simp [hbet] at hsel
          subst hsel
          have hbf := betterCandidate_false_iff hd b hbet
          cases hc_mem with
          | head =>
            rcases hbf with hlt | ⟨heq, hle⟩
            · exact ⟨by omega, fun heq' => by omega⟩
            · exact ⟨by omega, fun _ => hle⟩
          | tail _ hc_tl =>
            exact ih b htail hc_tl
        · simp [hbet] at hsel
          subst hsel
          have hbt := betterCandidate_true_iff hd b hbet
          cases hc_mem with
          | head =>
            exact ⟨by omega, fun _ => by omega⟩
          | tail _ hc_tl =>
            obtain ⟨hb_sc, hb_id⟩ := ih b htail hc_tl
            rcases hbt with hlt | ⟨heq, hlt_id⟩
            · exact ⟨by omega, fun heq' => by omega⟩
            · refine ⟨by omega, ?_⟩
              intro hceq
              have hcb : slotWhittleScore c = slotWhittleScore b := by omega
              have hbid := hb_id hcb
              omega

/-! ============================================================================
    GENEL SEMBOLIK TEOREMLER (T1 .. T14 — Sifir `decide` taktik kullanimi)
    ============================================================================ -/

/-- T1 (Genel): `routeSlot` COI=0 uretici dislama saglamligi. -/
theorem thm01_routeSlot_coi0_producer_exclusion
    (slots : List SlotState) (req : FailoverRequest) (s : SlotState)
    (hroute : routeSlot slots req = Decision.routed s) :
    s.accountId ≠ req.producerAccount := by
  have hsel := (routeSlot_routed_iff slots req s).mp hroute
  obtain ⟨_, helig⟩ := selectBestEligible_mem_and_eligible slots req s hsel
  exact (isEligibleSlot_unpack s req helig).2.2.1

#print axioms thm01_routeSlot_coi0_producer_exclusion

/-- T2 (Genel): `routeSlot` onceki hakem hesaplari (`priorReferees`) dislama saglamligi. -/
theorem thm02_routeSlot_prior_referees_exclusion
    (slots : List SlotState) (req : FailoverRequest) (s : SlotState)
    (hroute : routeSlot slots req = Decision.routed s) :
    s.accountId ∉ req.priorReferees := by
  have hsel := (routeSlot_routed_iff slots req s).mp hroute
  obtain ⟨_, helig⟩ := selectBestEligible_mem_and_eligible slots req s hsel
  exact (isEligibleSlot_unpack s req helig).2.2.2.1

#print axioms thm02_routeSlot_prior_referees_exclusion

/-- T3 (Genel): Zorunlu model ailesi (`requiredFamily`) eslesmesi ve `HYDROGEN` alt-sinif reddi. -/
theorem thm03_routeSlot_required_family_and_no_hydrogen
    (slots : List SlotState) (req : FailoverRequest) (s : SlotState)
    (hroute : routeSlot slots req = Decision.routed s) :
    s.activeFamily ≠ ModelFamily.hydrogen ∧
    (∀ fam : ModelFamily, req.requiredFamily = some fam → s.activeFamily = fam) := by
  have hsel := (routeSlot_routed_iff slots req s).mp hroute
  obtain ⟨_, helig⟩ := selectBestEligible_mem_and_eligible slots req s hsel
  have hunp := isEligibleSlot_unpack s req helig
  refine ⟨hunp.2.2.2.2.1, ?_⟩
  intro fam hrf
  have hm := hunp.2.2.2.2.2.1
  rw [hrf] at hm
  unfold matchesRequiredFamily at hm
  exact LawfulBEq.eq_of_beq hm

#print axioms thm03_routeSlot_required_family_and_no_hydrogen

/-- T4 (Genel): Uretici model ailesinden ayrilik (`requireDisjointFamily = true`) saglamligi. -/
theorem thm04_routeSlot_disjoint_producer_family
    (slots : List SlotState) (req : FailoverRequest) (s : SlotState)
    (hroute : routeSlot slots req = Decision.routed s)
    (hdisj : req.requireDisjointFamily = true) :
    s.activeFamily ≠ req.producerFamily := by
  have hsel := (routeSlot_routed_iff slots req s).mp hroute
  obtain ⟨_, helig⟩ := selectBestEligible_mem_and_eligible slots req s hsel
  exact (isEligibleSlot_unpack s req helig).2.2.2.2.2.2.1 hdisj

#print axioms thm04_routeSlot_disjoint_producer_family

/-- T5 (Genel): Saglik, soguma, eszamanlilik ve bagli-ucurum rezervi saglamligi. -/
theorem thm05_routeSlot_concurrency_and_cliff_reserve_soundness
    (slots : List SlotState) (req : FailoverRequest) (s : SlotState)
    (hroute : routeSlot slots req = Decision.routed s) :
    s.healthy = true ∧
    s.cooldownSec = 0 ∧
    s.inFlight < s.maxConcurrency ∧
    cliffReserveBps s.tRemSec < s.remainingBps ∧
    cliffReserveBps s.tRemSec + req.costBps ≤ s.remainingBps := by
  have hsel := (routeSlot_routed_iff slots req s).mp hroute
  obtain ⟨_, helig⟩ := selectBestEligible_mem_and_eligible slots req s hsel
  have hunp := isEligibleSlot_unpack s req helig
  exact ⟨hunp.1, hunp.2.1, hunp.2.2.2.2.2.2.2.1, hunp.2.2.2.2.2.2.2.2.1, hunp.2.2.2.2.2.2.2.2.2⟩

#print axioms thm05_routeSlot_concurrency_and_cliff_reserve_soundness

/-- T6 (Genel): `cliffReserveBps` kalan sifirlanma suresine (`tRemSec`) gore monoton artandir
    ve `[800, 2000]` bps araliginda sinirlidir. -/
theorem thm06_cliffReserveBps_monotone_and_bounded
    (t1 t2 : Nat) (hle : t1 ≤ t2) :
    800 ≤ cliffReserveBps t1 ∧
    cliffReserveBps t1 ≤ cliffReserveBps t2 ∧
    cliffReserveBps t2 ≤ 2000 := by
  unfold cliffReserveBps
  split <;> split <;> omega

#print axioms thm06_cliffReserveBps_monotone_and_bounded

/-- T7 (Genel): Whittle indeksi kalan kota (`remainingBps`) ile monoton artan,
    `HTTP 429` tehlike cezasi (`hazardBps`) ile monoton azalandir. -/
theorem thm07_whittleIndexBps_monotone_remaining_antitone_hazard
    (base r1 r2 tRem inf h1 h2 : Nat)
    (hr : r1 ≤ r2) (hh : h2 ≤ h1) :
    whittleIndexBps base r1 tRem inf h1 ≤ whittleIndexBps base r2 tRem inf h2 ∧
    (r1 < r2 ∨ h2 < h1 →
      whittleIndexBps base r1 tRem inf h1 < whittleIndexBps base r2 tRem inf h2) := by
  unfold whittleIndexBps
  constructor
  · omega
  · intro hstrict
    omega

#print axioms thm07_whittleIndexBps_monotone_remaining_antitone_hazard

/-- T8 (Genel): Fail-closed tamligi ve uygun adaylar uzerinde Whittle maksimalligi. -/
theorem thm08_fail_closed_completeness_and_whittle_maximality
    (slots : List SlotState) (req : FailoverRequest) :
    ((∀ s ∈ slots, isEligibleSlot s req = false) ↔
      routeSlot slots req = Decision.deferUntilReset) ∧
    (∀ s c : SlotState,
      routeSlot slots req = Decision.routed s →
      c ∈ slots →
      isEligibleSlot c req = true →
      slotWhittleScore c ≤ slotWhittleScore s) := by
  constructor
  · rw [routeSlot_defer_iff, selectBestEligible_eq_none_iff]
  · intro s c hroute hc_mem hc_elig
    have hsel := (routeSlot_routed_iff slots req s).mp hroute
    exact (selectBestEligible_optimal slots req s c hsel hc_mem hc_elig).1

#print axioms thm08_fail_closed_completeness_and_whittle_maximality

/-- T9 (Genel): Ikiz-hakem (`Carbon` + `Neon`) ardisik atama dikligi. -/
theorem thm09_twin_referee_carbon_neon_orthogonality
    (slots : List SlotState)
    (producerAccount : Nat)
    (producerFamily : ModelFamily)
    (priorReferees : List Nat)
    (costBps : Nat)
    (s1 s2 : SlotState)
    (htwin : routeTwinCarbonNeon slots producerAccount producerFamily priorReferees costBps = some (s1, s2)) :
    s1.accountId ≠ s2.accountId ∧
    s1.activeFamily ≠ s2.activeFamily ∧
    s1.activeFamily = ModelFamily.carbon ∧
    s2.activeFamily = ModelFamily.neon ∧
    s1.accountId ≠ producerAccount ∧
    s2.accountId ≠ producerAccount ∧
    s1.accountId ∉ priorReferees ∧
    s2.accountId ∉ priorReferees := by
  dsimp only [routeTwinCarbonNeon] at htwin
  cases hr1 : routeSlot slots {
      producerAccount := producerAccount
      producerFamily := producerFamily
      priorReferees := priorReferees
      requiredFamily := some ModelFamily.carbon
      requireDisjointFamily := false
      costBps := costBps } with
  | deferUntilReset =>
    rw [hr1] at htwin
    contradiction
  | routed r1 =>
    rw [hr1] at htwin
    dsimp only at htwin
    cases hr2 : routeSlot slots {
        producerAccount := producerAccount
        producerFamily := r1.activeFamily
        priorReferees := r1.accountId :: priorReferees
        requiredFamily := some ModelFamily.neon
        requireDisjointFamily := true
        costBps := costBps } with
    | deferUntilReset =>
      rw [hr2] at htwin
      contradiction
    | routed r2 =>
      rw [hr2] at htwin
      simp only [Option.some.injEq, Prod.mk.injEq] at htwin
      rcases htwin with ⟨heq1, heq2⟩
      subst heq1
      subst heq2
      have h1_prod := thm01_routeSlot_coi0_producer_exclusion slots _ r1 hr1
      have h2_prod := thm01_routeSlot_coi0_producer_exclusion slots _ r2 hr2
      have h1_prior := thm02_routeSlot_prior_referees_exclusion slots _ r1 hr1
      have h2_prior := thm02_routeSlot_prior_referees_exclusion slots _ r2 hr2
      have h1_fam := (thm03_routeSlot_required_family_and_no_hydrogen slots _ r1 hr1).2
        ModelFamily.carbon rfl
      have h2_fam := (thm03_routeSlot_required_family_and_no_hydrogen slots _ r2 hr2).2
        ModelFamily.neon rfl
      have h2_disj := thm04_routeSlot_disjoint_producer_family slots _ r2 hr2 rfl
      have hne_acc : r1.accountId ≠ r2.accountId := by
        intro heq
        apply h2_prior
        rw [← heq]
        exact List.Mem.head priorReferees
      have hne_fam : r1.activeFamily ≠ r2.activeFamily := by
        intro heq
        exact h2_disj heq.symm
      have h2_prior_tail : r2.accountId ∉ priorReferees := by
        intro hm
        exact h2_prior (List.Mem.tail r1.accountId hm)
      exact ⟨hne_acc, hne_fam, h1_fam, h2_fam, h1_prod, h2_prod, h1_prior, h2_prior_tail⟩

#print axioms thm09_twin_referee_carbon_neon_orthogonality

/-- T10 (Genel): Panik-failover'a karsi `deferUntilReset` beklenen net fayda ustunlugu esigi. -/
theorem thm10_defer_dominates_panic_failover_threshold
    (reward penalty429 p429 deferDelayCost : Int)
    (hthresh : penalty429 * p429 > deferDelayCost + reward) :
    netUtilityDefer deferDelayCost > netUtilityPanic reward penalty429 p429 := by
  unfold netUtilityDefer netUtilityPanic
  omega

#print axioms thm10_defer_dominates_panic_failover_threshold

/-- T11 (Genel): 10,000-bps Bernoulli olasilik olceginde `deferUntilReset` ustunluk esigi. -/
theorem thm11_defer_dominates_panic_bps_bernoulli_threshold
    (reward penalty429 p429Bps deferDelayCost : Int)
    (hthresh : (penalty429 + reward) * p429Bps > 10000 * deferDelayCost) :
    netUtilityDeferBps reward deferDelayCost > netUtilityPanicBps reward penalty429 p429Bps := by
  unfold netUtilityDeferBps netUtilityPanicBps
  have hexp1 : (10000 - p429Bps) * reward = 10000 * reward - p429Bps * reward := by
    rw [Int.sub_mul]
  have hexp2 : (penalty429 + reward) * p429Bps = penalty429 * p429Bps + reward * p429Bps := by
    rw [Int.add_mul]
  have hcomm1 : p429Bps * reward = reward * p429Bps := Int.mul_comm p429Bps reward
  have hcomm2 : p429Bps * penalty429 = penalty429 * p429Bps := Int.mul_comm p429Bps penalty429
  omega

#print axioms thm11_defer_dominates_panic_bps_bernoulli_threshold

/-- T12 (Genel): Deterministik filtre idempotentligi ve secilen tekil-yuva idempotentligi. -/
theorem thm12_deterministic_filter_and_singleton_idempotence
    (slots : List SlotState) (req : FailoverRequest) :
    routeSlot (slots.filter (fun x => isEligibleSlot x req)) req = routeSlot slots req ∧
    (∀ s : SlotState,
      routeSlot slots req = Decision.routed s →
      routeSlot [s] req = Decision.routed s) := by
  have hfilt : ∀ xs : List SlotState,
      selectBestEligible (xs.filter (fun x => isEligibleSlot x req)) req =
        selectBestEligible xs req := by
    intro xs
    induction xs with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.filter]
      cases helig : isEligibleSlot hd req
      · conv => rhs; unfold selectBestEligible
        simp only [helig, Bool.false_eq_true, ↓reduceIte]
        exact ih
      · simp only [selectBestEligible, helig, ↓reduceIte, ih]
  constructor
  · unfold routeSlot
    rw [hfilt slots]
  · intro s hroute
    have hsel := (routeSlot_routed_iff slots req s).mp hroute
    obtain ⟨_, helig⟩ := selectBestEligible_mem_and_eligible slots req s hsel
    simp only [routeSlot, selectBestEligible, helig, ↓reduceIte]

#print axioms thm12_deterministic_filter_and_singleton_idempotence

/-- T13 (Genel): Aday listesi daraltmasinda (keyfi alt-kume) tum guvenlik degismezlerinin korunumu. -/
theorem thm13_candidate_narrowing_safety_preservation
    (slots slotsSub : List SlotState) (req : FailoverRequest) (s : SlotState)
    (hsub : ∀ x : SlotState, x ∈ slotsSub → x ∈ slots)
    (hroute : routeSlot slotsSub req = Decision.routed s) :
    s ∈ slots ∧
    isEligibleSlot s req = true ∧
    s.accountId ≠ req.producerAccount ∧
    s.accountId ∉ req.priorReferees ∧
    s.activeFamily ≠ ModelFamily.hydrogen ∧
    cliffReserveBps s.tRemSec + req.costBps ≤ s.remainingBps := by
  have hsel := (routeSlot_routed_iff slotsSub req s).mp hroute
  obtain ⟨hmem_sub, helig⟩ := selectBestEligible_mem_and_eligible slotsSub req s hsel
  have hunp := isEligibleSlot_unpack s req helig
  exact ⟨hsub s hmem_sub, helig, hunp.2.2.1, hunp.2.2.2.1, hunp.2.2.2.2.1, hunp.2.2.2.2.2.2.2.2.2⟩

#print axioms thm13_candidate_narrowing_safety_preservation

/-- T14 (Genel): Aday listesi permutasyonunda (uyelik esdegerliginde) karar, optimal Whittle
    skoru ve benzersiz `slotId` altinda tam `Decision` degismezligi. -/
theorem thm14_permutation_decision_and_score_invariance
    (slots1 slots2 : List SlotState) (req : FailoverRequest)
    (hperm : ∀ x : SlotState, x ∈ slots1 ↔ x ∈ slots2) :
    (routeSlot slots1 req = Decision.deferUntilReset ↔
      routeSlot slots2 req = Decision.deferUntilReset) ∧
    (∀ s1 s2 : SlotState,
      routeSlot slots1 req = Decision.routed s1 →
      routeSlot slots2 req = Decision.routed s2 →
      slotWhittleScore s1 = slotWhittleScore s2 ∧
      s1.slotId = s2.slotId ∧
      isEligibleSlot s1 req = true ∧
      isEligibleSlot s2 req = true) ∧
    ((∀ a b : SlotState, a ∈ slots1 → b ∈ slots1 → a.slotId = b.slotId → a = b) →
      routeSlot slots1 req = routeSlot slots2 req) := by
  have hdefer :
      routeSlot slots1 req = Decision.deferUntilReset ↔
      routeSlot slots2 req = Decision.deferUntilReset := by
    rw [routeSlot_defer_iff, routeSlot_defer_iff,
        selectBestEligible_eq_none_iff, selectBestEligible_eq_none_iff]
    constructor
    · intro h1 s hm2
      exact h1 s ((hperm s).mpr hm2)
    · intro h2 s hm1
      exact h2 s ((hperm s).mp hm1)
  have hpair :
      ∀ s1 s2 : SlotState,
        routeSlot slots1 req = Decision.routed s1 →
        routeSlot slots2 req = Decision.routed s2 →
        slotWhittleScore s1 = slotWhittleScore s2 ∧
        s1.slotId = s2.slotId ∧
        isEligibleSlot s1 req = true ∧
        isEligibleSlot s2 req = true := by
    intro s1 s2 hr1 hr2
    have hs1 := (routeSlot_routed_iff slots1 req s1).mp hr1
    have hs2 := (routeSlot_routed_iff slots2 req s2).mp hr2
    obtain ⟨hm1, he1⟩ := selectBestEligible_mem_and_eligible slots1 req s1 hs1
    obtain ⟨hm2, he2⟩ := selectBestEligible_mem_and_eligible slots2 req s2 hs2
    have hm1_in_2 : s1 ∈ slots2 := (hperm s1).mp hm1
    have hm2_in_1 : s2 ∈ slots1 := (hperm s2).mpr hm2
    obtain ⟨hle12, hid12⟩ := selectBestEligible_optimal slots2 req s2 s1 hs2 hm1_in_2 he1
    obtain ⟨hle21, hid21⟩ := selectBestEligible_optimal slots1 req s1 s2 hs1 hm2_in_1 he2
    have hsc_eq : slotWhittleScore s1 = slotWhittleScore s2 := by omega
    have hid_le1 : s2.slotId ≤ s1.slotId := hid12 hsc_eq
    have hid_le2 : s1.slotId ≤ s2.slotId := hid21 hsc_eq.symm
    exact ⟨hsc_eq, by omega, he1, he2⟩
  refine ⟨hdefer, hpair, ?_⟩
  intro hunique
  cases hr1 : routeSlot slots1 req with
  | deferUntilReset =>
    have hr2 := hdefer.mp hr1
    exact hr2.symm
  | routed s1 =>
    cases hr2 : routeSlot slots2 req with
    | deferUntilReset =>
      have hr1_def := hdefer.mpr hr2
      rw [hr1] at hr1_def
      contradiction
    | routed s2 =>
      obtain ⟨_, hid_eq, _, _⟩ := hpair s1 s2 hr1 hr2
      have hs1 := (routeSlot_routed_iff slots1 req s1).mp hr1
      have hs2 := (routeSlot_routed_iff slots2 req s2).mp hr2
      obtain ⟨hm1, _⟩ := selectBestEligible_mem_and_eligible slots1 req s1 hs1
      obtain ⟨hm2, _⟩ := selectBestEligible_mem_and_eligible slots2 req s2 hs2
      have hm2_in_1 : s2 ∈ slots1 := (hperm s2).mpr hm2
      have heq_slot : s1 = s2 := hunique s1 s2 hm1 hm2_in_1 hid_eq
      rw [heq_slot]

#print axioms thm14_permutation_decision_and_score_invariance

/-! ============================================================================
    SOMUT KARSI-ORNEK VE CANLI VAKA TANIKLARI (W1 .. W3 — ACIKCA `decide` ILE)
    ============================================================================ -/

def trtBb996effPool : List SlotState := [
  { slotId := 1, port := 9304, accountId := 101, activeFamily := ModelFamily.neon,
    remainingBps := 9500, tRemSec := 1800, inFlight := 0, maxConcurrency := 1,
    cooldownSec := 0, healthy := true, baseRewardBps := 4000, hazardBps := 50 },
  { slotId := 2, port := 9311, accountId := 202, activeFamily := ModelFamily.neon,
    remainingBps := 8800, tRemSec := 1800, inFlight := 1, maxConcurrency := 1,
    cooldownSec := 0, healthy := true, baseRewardBps := 4000, hazardBps := 80 },
  { slotId := 3, port := 9318, accountId := 203, activeFamily := ModelFamily.carbon,
    remainingBps := 9100, tRemSec := 1800, inFlight := 0, maxConcurrency := 1,
    cooldownSec := 0, healthy := true, baseRewardBps := 4000, hazardBps := 60 },
  { slotId := 4, port := 9319, accountId := 204, activeFamily := ModelFamily.neon,
    remainingBps := 7600, tRemSec := 1800, inFlight := 0, maxConcurrency := 1,
    cooldownSec := 0, healthy := true, baseRewardBps := 4000, hazardBps := 100 }
]

def trtBb996effNeonReq : FailoverRequest := {
  producerAccount := 101
  producerFamily := ModelFamily.carbon
  priorReferees := [205]
  requiredFamily := some ModelFamily.neon
  requireDisjointFamily := true
  costBps := 300
}

/-- W1 (Somut `decide` Tanigi): TRT-BB996EFF vakasinda saf Whittle uretici hesabi (101),
    yalniz-hesap COI port 9318 `carbon` yuvasini (203), `routeSlot` ise port 9319 temiz
    `neon` yuvasini (`parska97`, accountId=204) secer. -/
theorem witness01_trt_bb996eff_port9318_carbon_drift_decide :
    (match routeNaiveWhittle trtBb996effPool with
     | Decision.routed s => s.accountId == 101
     | Decision.deferUntilReset => false) = true ∧
    (match routeAccountOnlyCoi trtBb996effPool trtBb996effNeonReq with
     | Decision.routed s => (s.port == 9318) && (s.activeFamily == ModelFamily.carbon)
     | Decision.deferUntilReset => false) = true ∧
    (match routeSlot trtBb996effPool trtBb996effNeonReq with
     | Decision.routed s =>
         (s.port == 9319) && (s.accountId == 204) && (s.activeFamily == ModelFamily.neon)
     | Decision.deferUntilReset => false) = true := by
  decide

#print axioms witness01_trt_bb996eff_port9318_carbon_drift_decide

def cliffDeferPool : List SlotState := [
  { slotId := 10, port := 9319, accountId := 204, activeFamily := ModelFamily.neon,
    remainingBps := 1600, tRemSec := 2400, inFlight := 0, maxConcurrency := 1,
    cooldownSec := 0, healthy := true, baseRewardBps := 4000, hazardBps := 900 },
  { slotId := 11, port := 9320, accountId := 207, activeFamily := ModelFamily.neon,
    remainingBps := 7500, tRemSec := 2400, inFlight := 1, maxConcurrency := 1,
    cooldownSec := 0, healthy := true, baseRewardBps := 4000, hazardBps := 120 }
]

/-- W2 (Somut `decide` Tanigi): Ucurum-alti ve dolu eszamanlilik durumunda panik-failover
    Slot 10'u secerken `routeSlot` fail-closed `Decision.deferUntilReset` doner. -/
theorem witness02_cliff_boundary_fail_closed_defer_decide :
    cliffReserveBps 2400 = 1600 ∧
    (match routeAccountOnlyCoi cliffDeferPool trtBb996effNeonReq with
     | Decision.routed s => s.slotId == 10
     | Decision.deferUntilReset => false) = true ∧
    routeSlot cliffDeferPool trtBb996effNeonReq = Decision.deferUntilReset := by
  decide

#print axioms witness02_cliff_boundary_fail_closed_defer_decide

def twinRefereeWitnessPool : List SlotState := [
  { slotId := 20, port := 9315, accountId := 208, activeFamily := ModelFamily.hydrogen,
    remainingBps := 9900, tRemSec := 1200, inFlight := 0, maxConcurrency := 1,
    cooldownSec := 0, healthy := true, baseRewardBps := 5000, hazardBps := 10 },
  { slotId := 21, port := 9308, accountId := 206, activeFamily := ModelFamily.carbon,
    remainingBps := 8200, tRemSec := 1200, inFlight := 0, maxConcurrency := 1,
    cooldownSec := 0, healthy := true, baseRewardBps := 4000, hazardBps := 70 },
  { slotId := 22, port := 9309, accountId := 206, activeFamily := ModelFamily.neon,
    remainingBps := 9400, tRemSec := 1200, inFlight := 0, maxConcurrency := 1,
    cooldownSec := 0, healthy := true, baseRewardBps := 4200, hazardBps := 40 },
  { slotId := 23, port := 9319, accountId := 204, activeFamily := ModelFamily.neon,
    remainingBps := 7800, tRemSec := 1200, inFlight := 0, maxConcurrency := 1,
    cooldownSec := 0, healthy := true, baseRewardBps := 4000, hazardBps := 90 }
]

/-- W3 (Somut `decide` Tanigi): `routeTwinCarbonNeon` `hydrogen` yuvasini (Slot 20) ve
    ayni hesabin ikinci oturumunu (Slot 22) reddedip dikgen `(Slot 21, Slot 23)` ciftini secer. -/
theorem witness03_twin_referee_hydrogen_and_alias_rejection_decide :
    (match routeTwinCarbonNeon twinRefereeWitnessPool 101 ModelFamily.argon [] 250 with
     | some (s1, s2) =>
         (s1.slotId == 21) && (s1.accountId == 206) && (s1.activeFamily == ModelFamily.carbon) &&
         (s2.slotId == 23) && (s2.accountId == 204) && (s2.activeFamily == ModelFamily.neon)
     | none => false) = true := by
  decide

#print axioms witness03_twin_referee_hydrogen_and_alias_rejection_decide

end DriftWatch.Coi0FamilyWhittleFailover
