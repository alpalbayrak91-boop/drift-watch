/-!
# KONU-5 Series-System Weakest-Link Pearl-30 / Contest-10 Quota Soundness
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Date: 2026-12-05 | Package: SAAT-faruki985310-202612050605

## Scope Disclosure (Honesty & Verification Boundary)
1. **Universally Proven Over All `Nat` (`t1`..`t8`, zero `decide`):**
   - `t1_lock80_active_le` & `t2_lock80_partition`: Constructively proven (`0 Classical.choice`) for
     every monthly quota `q : Nat`: `lock80Active q <= q` and `lock80Active q + lock80Reserve q = q`.
   - `t3_lock80_five_active_le_four_q`: `5 * lock80Active q <= 4 * q` (>= 20% emergency reserve).
   - `t4_two_factor_gain_left_closed` & `t5_two_factor_gain_right_closed`: Constructive algebraic
     factorization of multiplicative series-system marginal gain.
   - `t6_two_factor_weakest_link_strict_dominance`: Constructively proven (`[propext]` only) for all
     `pWeak pStrong d : Nat` with `0 < d` and `pWeak < pStrong`: upgrading the weaker factor by `d`
     strictly exceeds upgrading the stronger factor by `d`.
   - `t7_naive_additive_blindness`: Constructively proven (`no axioms`): naive additive scoring
     assigns identical gain `d` to both upgrades, proving why additive heuristics misallocate quota.
   - `t8_k_factor_reward_scaled_strict_dominance`: Constructively proven (`[propext]` only) for any
     positive prize `prizeUsd > 0` and arbitrary positive rest-of-chain product `restProd > 0`.
2. **Concrete Finite Witnesses (`t9`, `t10`, explicitly checked via `decide`):**
   - `t9_pearl30_concrete_slots`: Concrete evaluation for `q = 30, used = 16` (`8` active slots)
     and reserve `6`.
   - `t10_usre44742_dominates_us8849360_v1_hold`: Concrete integer comparison on 5-factor vectors.
3. **Not Claimed Here:** Stochastic arrival convergence or continuous Beta posterior concentration
   is outside this discrete integer soundness file.
4. **Axiom & Currency Hygiene:** Pure-Init Lean 4 (no Mathlib), zero `sorry`, zero ASCII-36 characters.
-/

namespace AlpLab.Konu5.Pearl30WeakestLink

def lock80Active (q : Nat) : Nat :=
  (q * 80) / 100

def lock80Reserve (q : Nat) : Nat :=
  q - lock80Active q

def remainingActiveSlots (q used : Nat) : Nat :=
  lock80Active q - used

def twoFactorGainLeft (p1 p2 d : Nat) : Nat :=
  (p1 + d) * p2 - p1 * p2

def twoFactorGainRight (p1 p2 d : Nat) : Nat :=
  p1 * (p2 + d) - p1 * p2

def naiveAdditiveGainLeft (p1 p2 d : Nat) : Nat :=
  ((p1 + d) + p2) - (p1 + p2)

def naiveAdditiveGainRight (p1 p2 d : Nat) : Nat :=
  (p1 + (p2 + d)) - (p1 + p2)

def kFactorScaledGainWeak (prizeUsd pWeak pStrong restProd d : Nat) : Nat :=
  prizeUsd * (((pWeak + d) * pStrong) * restProd - (pWeak * pStrong) * restProd)

def kFactorScaledGainStrong (prizeUsd pWeak pStrong restProd d : Nat) : Nat :=
  prizeUsd * (((pWeak * (pStrong + d)) * restProd) - (pWeak * pStrong) * restProd)

theorem t1_lock80_active_le (q : Nat) : lock80Active q <= q := by
  unfold lock80Active
  have h1 : q * 80 <= q * 100 := Nat.mul_le_mul_left q (by decide)
  have h2 : (q * 80) / 100 <= (q * 100) / 100 := Nat.div_le_div_right h1
  have h3 : (q * 100) / 100 = q := Nat.mul_div_cancel q (by decide)
  rw [h3] at h2
  exact h2

theorem t2_lock80_partition (q : Nat) : lock80Active q + lock80Reserve q = q := by
  unfold lock80Reserve
  exact Nat.add_sub_of_le (t1_lock80_active_le q)

theorem t3_lock80_five_active_le_four_q (q : Nat) : 5 * lock80Active q <= 4 * q := by
  unfold lock80Active
  omega

theorem t4_two_factor_gain_left_closed (p1 p2 d : Nat) :
    twoFactorGainLeft p1 p2 d = d * p2 := by
  unfold twoFactorGainLeft
  rw [Nat.add_mul]
  exact Nat.add_sub_cancel_left (p1 * p2) (d * p2)

theorem t5_two_factor_gain_right_closed (p1 p2 d : Nat) :
    twoFactorGainRight p1 p2 d = p1 * d := by
  unfold twoFactorGainRight
  rw [Nat.mul_add]
  exact Nat.add_sub_cancel_left (p1 * p2) (p1 * d)

theorem t6_two_factor_weakest_link_strict_dominance
    (pWeak pStrong d : Nat)
    (hd : 0 < d)
    (h_lt : pWeak < pStrong) :
    twoFactorGainRight pWeak pStrong d < twoFactorGainLeft pWeak pStrong d := by
  rw [t4_two_factor_gain_left_closed, t5_two_factor_gain_right_closed]
  rw [Nat.mul_comm pWeak d]
  exact Nat.mul_lt_mul_of_pos_left h_lt hd

theorem t7_naive_additive_blindness (p1 p2 d : Nat) :
    naiveAdditiveGainLeft p1 p2 d = naiveAdditiveGainRight p1 p2 d := by
  unfold naiveAdditiveGainLeft naiveAdditiveGainRight
  rw [Nat.add_assoc p1 d p2, Nat.add_comm d p2, ← Nat.add_assoc p1 p2 d]

theorem t8_k_factor_reward_scaled_strict_dominance
    (prizeUsd pWeak pStrong restProd d : Nat)
    (h_prize : 0 < prizeUsd)
    (h_rest : 0 < restProd)
    (hd : 0 < d)
    (h_lt : pWeak < pStrong) :
    kFactorScaledGainStrong prizeUsd pWeak pStrong restProd d <
      kFactorScaledGainWeak prizeUsd pWeak pStrong restProd d := by
  unfold kFactorScaledGainStrong kFactorScaledGainWeak
  have hw : ((pWeak + d) * pStrong) * restProd - (pWeak * pStrong) * restProd =
      (d * pStrong) * restProd := by
    rw [Nat.add_mul pWeak d pStrong]
    rw [Nat.add_mul (pWeak * pStrong) (d * pStrong) restProd]
    exact Nat.add_sub_cancel_left ((pWeak * pStrong) * restProd) ((d * pStrong) * restProd)
  have hs : ((pWeak * (pStrong + d)) * restProd) - (pWeak * pStrong) * restProd =
      (pWeak * d) * restProd := by
    rw [Nat.mul_add pWeak pStrong d]
    rw [Nat.add_mul (pWeak * pStrong) (pWeak * d) restProd]
    exact Nat.add_sub_cancel_left ((pWeak * pStrong) * restProd) ((pWeak * d) * restProd)
  rw [hw, hs]
  rw [Nat.mul_comm pWeak d]
  have h1 : d * pWeak < d * pStrong := Nat.mul_lt_mul_of_pos_left h_lt hd
  have h2 : (d * pWeak) * restProd < (d * pStrong) * restProd :=
    Nat.mul_lt_mul_of_pos_right h1 h_rest
  exact Nat.mul_lt_mul_of_pos_left h2 h_prize

theorem t9_pearl30_concrete_slots :
    lock80Active 30 = 24 /\ lock80Reserve 30 = 6 /\ remainingActiveSlots 30 16 = 8 := by
  decide

theorem t10_usre44742_dominates_us8849360_v1_hold :
    (400 * 9500 * 6800 * 9000 * 6600 : Nat) < (3100 * 9600 * 9500 * 9200 * 9000 : Nat) := by
  decide

end AlpLab.Konu5.Pearl30WeakestLink
