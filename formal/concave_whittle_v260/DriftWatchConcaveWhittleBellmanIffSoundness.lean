/-!
# KONU-5 FLEX-202612140251-3B0BC6 (v2.6.0): Discrete Concave Whittle Necessary-and-Sufficient (Iff) Characterization, q-Analogue Discounted Bellman Renewal-Capture Identity, Rational Offset Uniform Positivity Iff (eps >= 1), Pre-Lock80 Over-Delta Guard, and 5-State PG17 Grant Quarantine

Builds upon episode V15-TUR-20261214025100-1E3209 (IS-BLG-3A96A107 COI=0 v2.5.0) and proves 23 universal Pure-Init Lean 4 theorems with zero sorry, zero decide, zero native_decide, zero custom axioms, and zero ASCII-36 characters.
-/

namespace AlpLab.Konu5.CpbWhittleV260

def delta2 (V : Nat -> Int) (m : Nat) : Int :=
  V (m + 2) - 2 * V (m + 1) + V m

def wTan (V : Nat -> Int) (m : Nat) : Int :=
  (Int.ofNat m + 1) * V m - Int.ofNat m * V (m + 1)

def wCap (V : Nat -> Int) (m : Nat) : Int :=
  (Int.ofNat m + 2) * V m - (Int.ofNat m + 1) * V (m + 1)

def qSeq (p q : Int) : Nat -> Int
  | 0 => 0
  | k + 1 => q ^ k + p * qSeq p q k

def delta2Q (p q : Int) (V : Nat -> Int) (m : Nat) : Int :=
  p * V (m + 2) - (p + q) * V (m + 1) + q * V m

def wCapQScaled (p q : Int) (V : Nat -> Int) (m : Nat) : Int :=
  qSeq p q (m + 2) * V m - p * qSeq p q (m + 1) * V (m + 1)

theorem ofNat_add_one (m : Nat) : Int.ofNat (m + 1) = Int.ofNat m + 1 := rfl

theorem ofNat_nonneg_aux (m : Nat) : 0 <= Int.ofNat m := by
  induction m with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    rw [ofNat_add_one]
    omega

theorem step_linear_diff_identity (a v0 v1 v2 : Int) :
    ((a + 1) * v1 - a * v2) - (a * v0 - (a - 1) * v1) = -(a * (v2 - 2 * v1 + v0)) := by
  have h1 : (a + 1) * v1 = a * v1 + 1 * v1 := Int.add_mul a 1 v1
  have h2 : (a - 1) * v1 = a * v1 - 1 * v1 := Int.sub_mul a 1 v1
  have h3 : a * (v2 - 2 * v1 + v0) = a * (v2 - 2 * v1) + a * v0 := Int.mul_add a (v2 - 2 * v1) v0
  have h4 : a * (v2 - 2 * v1) = a * v2 - a * (2 * v1) := Int.mul_sub a v2 (2 * v1)
  have h5 : a * (2 * v1) = 2 * (a * v1) := by
    rw [<- Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]
  have hOne : 1 * v1 = v1 := Int.one_mul v1
  omega

theorem t01_wTan_forward_diff (V : Nat -> Int) (m : Nat) :
    wTan V (m + 1) - wTan V m = -((Int.ofNat m + 1) * delta2 V m) := by
  unfold wTan delta2
  rw [ofNat_add_one]
  have hId := step_linear_diff_identity (Int.ofNat m + 1) (V m) (V (m + 1)) (V (m + 2))
  have hSub : Int.ofNat m + 1 - 1 = Int.ofNat m := by omega
  rw [hSub] at hId
  exact hId

theorem t02_wCap_forward_diff (V : Nat -> Int) (m : Nat) :
    wCap V (m + 1) - wCap V m = -((Int.ofNat m + 2) * delta2 V m) := by
  unfold wCap delta2
  rw [ofNat_add_one]
  have hId := step_linear_diff_identity (Int.ofNat m + 2) (V m) (V (m + 1)) (V (m + 2))
  have hSub : Int.ofNat m + 2 - 1 = Int.ofNat m + 1 := by omega
  have hAdd : Int.ofNat m + 1 + 2 = Int.ofNat m + 2 + 1 := by omega
  have hAdd1 : Int.ofNat m + 1 + 1 = Int.ofNat m + 2 := by omega
  rw [hSub] at hId
  rw [hAdd, hAdd1]
  exact hId

theorem t03_qSeq_recurrence (p q : Int) (k : Nat) :
    qSeq p q (k + 2) + p * q * qSeq p q k = (p + q) * qSeq p q (k + 1) := by
  have h2 : qSeq p q (k + 2) = q ^ (k + 1) + p * qSeq p q (k + 1) := rfl
  have h1 : qSeq p q (k + 1) = q ^ k + p * qSeq p q k := rfl
  have hPow : q ^ (k + 1) = q ^ k * q := Int.pow_succ q k
  have hMulQ : q * qSeq p q (k + 1) = q * (q ^ k) + q * (p * qSeq p q k) := by
    rw [h1, Int.mul_add]
  have hComm1 : q * (q ^ k) = q ^ k * q := Int.mul_comm q (q ^ k)
  have hComm2 : q * (p * qSeq p q k) = p * q * qSeq p q k := by
    rw [<- Int.mul_assoc, Int.mul_comm q p]
  have hAddMul : (p + q) * qSeq p q (k + 1) = p * qSeq p q (k + 1) + q * qSeq p q (k + 1) :=
    Int.add_mul p q (qSeq p q (k + 1))
  omega

theorem t04_wCapQ_forward_diff (p q : Int) (V : Nat -> Int) (m : Nat) :
    wCapQScaled p q V (m + 1) - q * wCapQScaled p q V m =
      -(qSeq p q (m + 2) * delta2Q p q V m) := by
  unfold wCapQScaled delta2Q
  have hm2 : m + 1 + 1 = m + 2 := by omega
  have hm3 : m + 1 + 2 = m + 3 := by omega
  rw [hm2, hm3]
  have hRec := t03_qSeq_recurrence p q (m + 1)
  rw [hm2, hm3] at hRec
  have hQ0 : q * (qSeq p q (m + 2) * V m - p * qSeq p q (m + 1) * V (m + 1)) =
      q * (qSeq p q (m + 2) * V m) - q * (p * qSeq p q (m + 1) * V (m + 1)) :=
    Int.mul_sub q (qSeq p q (m + 2) * V m) (p * qSeq p q (m + 1) * V (m + 1))
  have hA1 : q * (qSeq p q (m + 2) * V m) = qSeq p q (m + 2) * (q * V m) := by
    rw [<- Int.mul_assoc, Int.mul_comm q (qSeq p q (m + 2)), Int.mul_assoc]
  have hA2 : q * (p * qSeq p q (m + 1) * V (m + 1)) = (p * q * qSeq p q (m + 1)) * V (m + 1) := by
    rw [<- Int.mul_assoc, <- Int.mul_assoc, Int.mul_comm q p]
  have hB1 : p * qSeq p q (m + 2) * V (m + 2) = qSeq p q (m + 2) * (p * V (m + 2)) := by
    rw [Int.mul_comm p (qSeq p q (m + 2)), Int.mul_assoc]
  have hB2 : qSeq p q (m + 3) * V (m + 1) + (p * q * qSeq p q (m + 1)) * V (m + 1) =
      (qSeq p q (m + 3) + p * q * qSeq p q (m + 1)) * V (m + 1) :=
    (Int.add_mul (qSeq p q (m + 3)) (p * q * qSeq p q (m + 1)) (V (m + 1))).symm
  have hB3 : ((p + q) * qSeq p q (m + 2)) * V (m + 1) =
      qSeq p q (m + 2) * ((p + q) * V (m + 1)) := by
    rw [Int.mul_comm (p + q) (qSeq p q (m + 2)), Int.mul_assoc]
  have hD1 : qSeq p q (m + 2) * (p * V (m + 2) - (p + q) * V (m + 1) + q * V m) =
      qSeq p q (m + 2) * (p * V (m + 2) - (p + q) * V (m + 1)) + qSeq p q (m + 2) * (q * V m) :=
    Int.mul_add (qSeq p q (m + 2)) (p * V (m + 2) - (p + q) * V (m + 1)) (q * V m)
  have hD2 : qSeq p q (m + 2) * (p * V (m + 2) - (p + q) * V (m + 1)) =
      qSeq p q (m + 2) * (p * V (m + 2)) - qSeq p q (m + 2) * ((p + q) * V (m + 1)) :=
    Int.mul_sub (qSeq p q (m + 2)) (p * V (m + 2)) ((p + q) * V (m + 1))
  have hRecV : (qSeq p q (m + 3) + p * q * qSeq p q (m + 1)) * V (m + 1) =
      ((p + q) * qSeq p q (m + 2)) * V (m + 1) := by
    rw [hRec]
  omega

theorem pos_mul_neg_iff {a x : Int} (ha : 0 < a) : 0 < -(a * x) <-> x < 0 := by
  constructor
  · intro h
    have hNeg : a * x < 0 := by omega
    cases Int.lt_trichotomy x 0 with
    | inl hLt => exact hLt
    | inr hGe =>
      cases hGe with
      | inl hEq =>
        rw [hEq, Int.mul_zero] at hNeg
        omega
      | inr hGt =>
        have hPos : 0 < a * x := Int.mul_pos ha hGt
        omega
  · intro hLt
    have hNegX : 0 < -x := by omega
    have hPos : 0 < a * (-x) := Int.mul_pos ha hNegX
    have hMulNeg : a * (-x) = -(a * x) := Int.mul_neg a x
    omega

theorem nonneg_mul_nonpos {a x : Int} (ha : 0 <= a) (hx : x <= 0) : 0 <= -(a * x) := by
  have hNx : 0 <= -x := by omega
  have hProd : 0 <= a * (-x) := Int.mul_nonneg ha hNx
  have hMulNeg : a * (-x) = -(a * x) := Int.mul_neg a x
  omega

theorem wTan_zero_eq (V : Nat -> Int) : wTan V 0 = V 0 := by
  unfold wTan
  change (0 + 1) * V 0 - 0 * V 1 = V 0
  rw [Int.zero_add, Int.one_mul, Int.zero_mul, Int.sub_zero]

theorem wCap_zero_eq (V : Nat -> Int) : wCap V 0 = 2 * V 0 - V 1 := by
  unfold wCap
  change (0 + 2) * V 0 - (0 + 1) * V 1 = 2 * V 0 - V 1
  rw [Int.zero_add, Int.zero_add, Int.one_mul]

theorem t05_wTan_step_strict_iff (V : Nat -> Int) (m : Nat) :
    wTan V m < wTan V (m + 1) <-> delta2 V m < 0 := by
  have hDiff := t01_wTan_forward_diff V m
  have hm0 := ofNat_nonneg_aux m
  have ha : 0 < Int.ofNat m + 1 := by omega
  have hPosIff := pos_mul_neg_iff (x := delta2 V m) ha
  omega

theorem t06_wCap_step_strict_iff (V : Nat -> Int) (m : Nat) :
    wCap V m < wCap V (m + 1) <-> delta2 V m < 0 := by
  have hDiff := t02_wCap_forward_diff V m
  have hm0 := ofNat_nonneg_aux m
  have ha : 0 < Int.ofNat m + 2 := by omega
  have hPosIff := pos_mul_neg_iff (x := delta2 V m) ha
  omega

theorem t07_wCap_global_indexable_iff (V : Nat -> Int) :
    (forall m : Nat, wCap V m < wCap V (m + 1)) <-> (forall m : Nat, delta2 V m < 0) := by
  constructor
  · intro h m
    exact (t06_wCap_step_strict_iff V m).mp (h m)
  · intro h m
    exact (t06_wCap_step_strict_iff V m).mpr (h m)

theorem t08_wTan_pos_and_indexable_iff (V : Nat -> Int) :
    (forall m : Nat, 0 < wTan V m /\ wTan V m < wTan V (m + 1)) <->
      (0 < V 0 /\ forall m : Nat, delta2 V m < 0) := by
  constructor
  · intro h
    constructor
    · have h0 := (h 0).1
      rw [wTan_zero_eq] at h0
      exact h0
    · intro m
      exact (t05_wTan_step_strict_iff V m).mp (h m).2
  · intro ⟨hV0, hConc⟩
    have hMono : forall k : Nat, wTan V k < wTan V (k + 1) :=
      fun k => (t05_wTan_step_strict_iff V k).mpr (hConc k)
    have hPos : forall k : Nat, 0 < wTan V k := by
      intro k
      induction k with
      | zero =>
        rw [wTan_zero_eq]
        exact hV0
      | succ n ih =>
        exact Int.lt_trans ih (hMono n)
    intro m
    exact ⟨hPos m, hMono m⟩

theorem t09_wCap_pos_and_indexable_iff (V : Nat -> Int) :
    (forall m : Nat, 0 < wCap V m /\ wCap V m < wCap V (m + 1)) <->
      (V 1 < 2 * V 0 /\ forall m : Nat, delta2 V m < 0) := by
  constructor
  · intro h
    constructor
    · have h0 := (h 0).1
      rw [wCap_zero_eq] at h0
      omega
    · intro m
      exact (t06_wCap_step_strict_iff V m).mp (h m).2
  · intro ⟨hInit, hConc⟩
    have hMono : forall k : Nat, wCap V k < wCap V (k + 1) :=
      fun k => (t06_wCap_step_strict_iff V k).mpr (hConc k)
    have hPos : forall k : Nat, 0 < wCap V k := by
      intro k
      induction k with
      | zero =>
        rw [wCap_zero_eq]
        omega
      | succ n ih =>
        exact Int.lt_trans ih (hMono n)
    intro m
    exact ⟨hPos m, hMono m⟩

theorem t10_weak_concave_wTan_pos_iff (V : Nat -> Int)
    (hWeak : forall m : Nat, delta2 V m <= 0) :
    (forall m : Nat, 0 < wTan V m) <-> 0 < V 0 := by
  constructor
  · intro h
    have h0 := h 0
    rw [wTan_zero_eq] at h0
    exact h0
  · intro hV0 m
    induction m with
    | zero =>
      rw [wTan_zero_eq]
      exact hV0
    | succ n ih =>
      have hDiff := t01_wTan_forward_diff V n
      have hn0 := ofNat_nonneg_aux n
      have ha : 0 <= Int.ofNat n + 1 := by omega
      have hNonNeg := nonneg_mul_nonpos ha (hWeak n)
      omega

theorem t11_weak_concave_wCap_pos_iff (V : Nat -> Int)
    (hWeak : forall m : Nat, delta2 V m <= 0) :
    (forall m : Nat, 0 < wCap V m) <-> V 1 < 2 * V 0 := by
  constructor
  · intro h
    have h0 := h 0
    rw [wCap_zero_eq] at h0
    omega
  · intro hInit m
    induction m with
    | zero =>
      rw [wCap_zero_eq]
      omega
    | succ n ih =>
      have hDiff := t02_wCap_forward_diff V n
      have hn0 := ofNat_nonneg_aux n
      have ha : 0 <= Int.ofNat n + 2 := by omega
      have hNonNeg := nonneg_mul_nonpos ha (hWeak n)
      omega

def rationalCapAge0Num (p q dSteps : Int) : Int :=
  2 * p * (q + p + q * dSteps) - (q + p) * (p + q * dSteps)

theorem t12_rational_cap_age0_factored (p q dSteps : Int) :
    rationalCapAge0Num p q dSteps = p * (p + q) + (p - q) * (q * dSteps) := by
  unfold rationalCapAge0Num
  have h1 : 2 * p * (q + p + q * dSteps) = (2 * p) * (q + p) + (2 * p) * (q * dSteps) :=
    Int.mul_add (2 * p) (q + p) (q * dSteps)
  have h2 : (2 * p) * (q + p) = 2 * (p * (p + q)) := by
    rw [Int.add_comm q p, Int.mul_assoc]
  have h3 : (2 * p) * (q * dSteps) = 2 * (p * (q * dSteps)) := by
    rw [Int.mul_assoc]
  have h4 : (q + p) * (p + q * dSteps) = (q + p) * p + (q + p) * (q * dSteps) :=
    Int.mul_add (q + p) p (q * dSteps)
  have h5 : (q + p) * p = p * (p + q) := by
    rw [Int.mul_comm (q + p) p, Int.add_comm q p]
  have h6 : (q + p) * (q * dSteps) = q * (q * dSteps) + p * (q * dSteps) :=
    Int.add_mul q p (q * dSteps)
  have h7 : (p - q) * (q * dSteps) = p * (q * dSteps) - q * (q * dSteps) :=
    Int.sub_mul p q (q * dSteps)
  omega

theorem t13_cw9_v25_quarter_offset_negative_bellman {dSteps : Int} (hD : 1 <= dSteps) :
    rationalCapAge0Num 1 4 dSteps = 5 - 12 * dSteps /\ rationalCapAge0Num 1 4 dSteps < 0 := by
  rw [t12_rational_cap_age0_factored]
  omega

theorem t14_rational_offset_uniform_pos_iff {p q : Int} (hp : 0 <= p) (hq : 1 <= q) :
    (forall dSteps : Int, 1 <= dSteps -> 0 < rationalCapAge0Num p q dSteps) <-> q <= p := by
  constructor
  · intro hAll
    cases Int.lt_trichotomy p q with
    | inl hLt =>
      have hBaseNonNeg : 0 <= p * (p + q) := Int.mul_nonneg hp (by omega)
      have hdWit : 1 <= p * (p + q) + 1 := by omega
      have hPosWit := hAll (p * (p + q) + 1) hdWit
      rw [t12_rational_cap_age0_factored] at hPosWit
      generalize hdEq : p * (p + q) + 1 = dWit at hPosWit hdWit
      have hdNonNeg : 0 <= dWit := by omega
      have hqWit : dWit <= q * dWit := by
        have hOneMul : 1 * dWit <= q * dWit := Int.mul_le_mul_of_nonneg_right hq hdNonNeg
        rw [Int.one_mul] at hOneMul
        exact hOneMul
      have hqp1 : 1 <= q - p := by omega
      have hqdNonNeg : 0 <= q * dWit := Int.le_trans hdNonNeg hqWit
      have hGap : q * dWit <= (q - p) * (q * dWit) := by
        have hOneGap : 1 * (q * dWit) <= (q - p) * (q * dWit) :=
          Int.mul_le_mul_of_nonneg_right hqp1 hqdNonNeg
        rw [Int.one_mul] at hOneGap
        exact hOneGap
      have hChain : dWit <= (q - p) * (q * dWit) := Int.le_trans hqWit hGap
      have hAddZero : (p - q) * (q * dWit) + (q - p) * (q * dWit) = 0 := by
        rw [<- Int.add_mul]
        have hSubAdd : (p - q) + (q - p) = 0 := by omega
        rw [hSubAdd, Int.zero_mul]
      omega
    | inr hGe =>
      cases hGe with
      | inl hEq => omega
      | inr hGt => omega
  · intro hpq dSteps hD
    rw [t12_rational_cap_age0_factored]
    have hp1 : 1 <= p := Int.le_trans hq hpq
    have hTerm1 : 0 < p * (p + q) := Int.mul_pos (by omega) (by omega)
    have hDiffNonNeg : 0 <= p - q := by omega
    have hQDNonNeg : 0 <= q * dSteps := Int.mul_nonneg (by omega) (by omega)
    have hTerm2 : 0 <= (p - q) * (q * dSteps) := Int.mul_nonneg hDiffNonNeg hQDNonNeg
    omega

def unitOffsetCapNum (m : Nat) : Int :=
  (Int.ofNat m + 1) * (Int.ofNat m + 2)

theorem t15_unit_offset_bellman_all_ages_pos (m : Nat) :
    2 <= unitOffsetCapNum m := by
  unfold unitOffsetCapNum
  have hm0 := ofNat_nonneg_aux m
  have hm1 : 1 <= Int.ofNat m + 1 := by omega
  have hm2 : 2 <= Int.ofNat m + 2 := by omega
  have hMul : 1 * 2 <= (Int.ofNat m + 1) * (Int.ofNat m + 2) :=
    Int.mul_le_mul hm1 hm2 (by omega) (by omega)
  omega

def v25PythonAdmissible (used reserved delta lock80Cap hardCap : Int) : Bool :=
  if delta <= 0 then false
  else if lock80Cap <= used + reserved then false
  else if hardCap < used + reserved + delta then false
  else true

def v26Lock80Admissible (used reserved delta lock80Cap hardCap : Int) : Bool :=
  if delta <= 0 then false
  else if lock80Cap <= used + reserved then false
  else if lock80Cap < used + reserved + delta then false
  else if hardCap < used + reserved + delta then false
  else true

theorem t16_cw8_v25_python_guard_breaches_lock80 :
    v25PythonAdmissible 59 0 6 60 75 = true /\ 60 < 59 + 0 + 6 := by
  unfold v25PythonAdmissible
  exact ⟨rfl, by omega⟩

theorem t17_v26_admissible_enforces_post_delta_lock80 {used reserved delta lock80Cap hardCap : Int}
    (hAdm : v26Lock80Admissible used reserved delta lock80Cap hardCap = true) :
    used + reserved + delta <= lock80Cap := by
  unfold v26Lock80Admissible at hAdm
  split at hAdm
  · contradiction
  · split at hAdm
    · contradiction
    · split at hAdm
      · contradiction
      · next hNotLt =>
        omega

theorem t18_v26_admissible_hard_cap_margin {used reserved delta lock80Cap margin hardCap : Int}
    (hAdm : v26Lock80Admissible used reserved delta lock80Cap hardCap = true)
    (hMargin : lock80Cap + margin <= hardCap) :
    used + reserved + delta + margin <= hardCap := by
  have hLe := t17_v26_admissible_enforces_post_delta_lock80 hAdm
  omega

inductive GrantStatusV26 where
  | taslak
  | gonderildi
  | ret
  | iptal
  | deadend
  deriving DecidableEq, Repr

def v25EnforceStatusBuggy (rawWhittle currentDay deadlineDay : Int) (st : GrantStatusV26) : Int :=
  if rawWhittle <= 0 then 0
  else if st == GrantStatusV26.gonderildi then 0
  else if st == GrantStatusV26.deadend then 0
  else if deadlineDay < currentDay then 0
  else rawWhittle

def v26EnforceGrantWhittle (rawWhittle currentDay deadlineDay : Int) (st : GrantStatusV26) : Int :=
  match st with
  | GrantStatusV26.taslak =>
      if rawWhittle <= 0 then 0
      else if deadlineDay < currentDay then 0
      else rawWhittle
  | GrantStatusV26.gonderildi => 0
  | GrantStatusV26.ret => 0
  | GrantStatusV26.iptal => 0
  | GrantStatusV26.deadend => 0

theorem t19_cw7_v25_fails_open_on_ret_or_iptal :
    v25EnforceStatusBuggy 5000 19 31 GrantStatusV26.iptal = 5000 /\
    v25EnforceStatusBuggy 5000 19 47 GrantStatusV26.ret = 5000 := by
  exact ⟨rfl, rfl⟩

theorem t20_v26_blocks_ret_and_iptal (rawWhittle currentDay deadlineDay : Int) :
    v26EnforceGrantWhittle rawWhittle currentDay deadlineDay GrantStatusV26.ret = 0 /\
    v26EnforceGrantWhittle rawWhittle currentDay deadlineDay GrantStatusV26.iptal = 0 := by
  exact ⟨rfl, rfl⟩

theorem t21_v26_blocks_gonderildi_and_deadend (rawWhittle currentDay deadlineDay : Int) :
    v26EnforceGrantWhittle rawWhittle currentDay deadlineDay GrantStatusV26.gonderildi = 0 /\
    v26EnforceGrantWhittle rawWhittle currentDay deadlineDay GrantStatusV26.deadend = 0 := by
  exact ⟨rfl, rfl⟩

theorem t22_v26_blocks_expired_taslak {rawWhittle currentDay deadlineDay : Int}
    (hExp : deadlineDay < currentDay) :
    v26EnforceGrantWhittle rawWhittle currentDay deadlineDay GrantStatusV26.taslak = 0 := by
  unfold v26EnforceGrantWhittle
  dsimp
  split <;> rfl

theorem t23_v26_preserves_active_taslak_and_nonneg {rawWhittle currentDay deadlineDay : Int}
    (hRaw : 0 <= rawWhittle) (hActive : currentDay <= deadlineDay) (st : GrantStatusV26) :
    v26EnforceGrantWhittle rawWhittle currentDay deadlineDay GrantStatusV26.taslak = rawWhittle /\
    0 <= v26EnforceGrantWhittle rawWhittle currentDay deadlineDay st := by
  constructor
  · unfold v26EnforceGrantWhittle
    dsimp
    split
    · omega
    · split
      · omega
      · rfl
  · cases st
    · unfold v26EnforceGrantWhittle
      dsimp
      split
      · exact Int.le_refl 0
      · split
        · exact Int.le_refl 0
        · exact hRaw
    · exact Int.le_refl 0
    · exact Int.le_refl 0
    · exact Int.le_refl 0
    · exact Int.le_refl 0

#print axioms t01_wTan_forward_diff
#print axioms t02_wCap_forward_diff
#print axioms t03_qSeq_recurrence
#print axioms t04_wCapQ_forward_diff
#print axioms t05_wTan_step_strict_iff
#print axioms t06_wCap_step_strict_iff
#print axioms t07_wCap_global_indexable_iff
#print axioms t08_wTan_pos_and_indexable_iff
#print axioms t09_wCap_pos_and_indexable_iff
#print axioms t10_weak_concave_wTan_pos_iff
#print axioms t11_weak_concave_wCap_pos_iff
#print axioms t12_rational_cap_age0_factored
#print axioms t13_cw9_v25_quarter_offset_negative_bellman
#print axioms t14_rational_offset_uniform_pos_iff
#print axioms t15_unit_offset_bellman_all_ages_pos
#print axioms t16_cw8_v25_python_guard_breaches_lock80
#print axioms t17_v26_admissible_enforces_post_delta_lock80
#print axioms t18_v26_admissible_hard_cap_margin
#print axioms t19_cw7_v25_fails_open_on_ret_or_iptal
#print axioms t20_v26_blocks_ret_and_iptal
#print axioms t21_v26_blocks_gonderildi_and_deadend
#print axioms t22_v26_blocks_expired_taslak
#print axioms t23_v26_preserves_active_taslak_and_nonneg

end AlpLab.Konu5.CpbWhittleV260
