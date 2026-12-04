/-
  DriftWatchSubstitutionOverflowPoolSoundness.lean
  Formal Soundness for OpenRouter Silent Model Substitution, Account-Wide Shared `:free`
  Pool Coupling, and Rolling 24h >30% (3,000 bps) HTTP 429 Overflow Demotion.

  What this file proves (universally quantified over Nat and List Nat, zero `decide` point-only claims):
  1. `overflow_gate_iff_cross_mul`: Exact equivalence of the integer 24h overflow demotion predicate
     with `minSamples <= s + f` and `thresholdBps * (s + f) < f * 10000`.
  2. `overflow_monotone_in_failures`: If an arm triggers 24h overflow demotion at `(s, f)` with
     `thresholdBps <= 10000`, adding another HTTP 429 failure `(s, f + 1)` preserves demotion.
  3. `eff_quality_lower_bound`: For all `qSub <= qReq` and all counts `mExact, mSub : Nat`,
     the Beta(1,1) posterior expected quality satisfies `qSub <= effQualityBps qReq qSub mExact mSub`.
  4. `eff_quality_upper_bound`: For all `qSub <= qReq` and all counts `mExact, mSub : Nat`,
     `effQualityBps qReq qSub mExact mSub <= qReq`.
  5. `strict_pin_restores_sla`: Whenever `strictPinRequired` fires (`effQ < minReq` and `minReq <= qReq`),
     enforcing `allow_fallbacks = false` restores exact model quality `>= minReq`.
  6. `shared_free_pool_sum_conservation`: Admitting a request across an arbitrary list of K `:free`
     model aliases under `admitSharedFreePool` guarantees `listSum usages + 1 <= cap`.
  7. `shared_free_pool_blocks_k_overcount`: For any two `:free` model aliases with `u1 < cap`,
     `u2 < cap`, and `cap <= u1 + u2`, naive per-model checks admit (`true`), whereas
     `admitSharedFreePool [u1, u2] cap = false`.
  8. `openrouter_9usd_cliff_monotone`: Monotonicity of `openrouterFreeRpdCap` across the
     9,000,000 micro-USD (9.00 USD) fee-absorption threshold.

  What this file does NOT prove:
  - Upstream OpenRouter or Groq server-side internal load-balancer weights or future policy changes.
  - Subjective semantic benchmark scores of individual LLMs beyond their declared integer bps ratings.
-/

namespace DriftWatchSubstitutionOverflowPool

def evaluate24hOverflow (s f thresholdBps minSamples : Nat) : Bool :=
  decide (minSamples <= s + f ∧ thresholdBps * (s + f) < f * 10000)

def effQualityBps (qReq qSub mExact mSub : Nat) : Nat :=
  ((1 + mExact) * qReq + (1 + mSub) * qSub) / (2 + mExact + mSub)

def strictPinRequired (qReq qSub mExact mSub minReq : Nat) : Bool :=
  decide (effQualityBps qReq qSub mExact mSub < minReq ∧ minReq <= qReq)

def listSum : List Nat -> Nat
  | [] => 0
  | x :: xs => x + listSum xs

def admitSharedFreePool (usages : List Nat) (cap : Nat) : Bool :=
  decide (listSum usages + 1 <= cap)

def naivePerModelAdmitTwo (u1 u2 cap : Nat) : Bool :=
  decide (u1 + 1 <= cap ∧ u2 + 1 <= cap)

def openrouterFreeRpdCap (creditsMicroUsd : Nat) : Nat :=
  if 9000000 <= creditsMicroUsd then 1000 else 50

theorem overflow_gate_iff_cross_mul (s f thresholdBps minSamples : Nat) :
    evaluate24hOverflow s f thresholdBps minSamples = true ↔
      (minSamples <= s + f ∧ thresholdBps * (s + f) < f * 10000) := by
  simp [evaluate24hOverflow]

theorem overflow_monotone_in_failures (s f thresholdBps minSamples : Nat)
    (hThresh : thresholdBps <= 10000)
    (hTrig : evaluate24hOverflow s f thresholdBps minSamples = true) :
    evaluate24hOverflow s (f + 1) thresholdBps minSamples = true := by
  rw [overflow_gate_iff_cross_mul] at hTrig ⊢
  rcases hTrig with ⟨hMin, hCross⟩
  refine ⟨by omega, ?_⟩
  have hStep : thresholdBps * (s + (f + 1)) = thresholdBps * (s + f) + thresholdBps := by
    rw [← Nat.add_assoc, Nat.mul_add, Nat.mul_one]
  have hRhs : (f + 1) * 10000 = f * 10000 + 10000 := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

theorem eff_quality_lower_bound (qReq qSub mExact mSub : Nat)
    (hLe : qSub <= qReq) :
    qSub <= effQualityBps qReq qSub mExact mSub := by
  unfold effQualityBps
  have hPos : 0 < 2 + mExact + mSub := by omega
  have hMul1 : (1 + mExact) * qSub <= (1 + mExact) * qReq := Nat.mul_le_mul_left (1 + mExact) hLe
  have hEq : qSub * (2 + mExact + mSub) = (1 + mExact) * qSub + (1 + mSub) * qSub := by
    have hSplit : 2 + mExact + mSub = (1 + mExact) + (1 + mSub) := by omega
    rw [hSplit, Nat.mul_add, Nat.mul_comm qSub (1 + mExact), Nat.mul_comm qSub (1 + mSub)]
  have hNum : qSub * (2 + mExact + mSub) <= (1 + mExact) * qReq + (1 + mSub) * qSub := by omega
  exact (Nat.le_div_iff_mul_le hPos).mpr hNum

theorem eff_quality_upper_bound (qReq qSub mExact mSub : Nat)
    (hLe : qSub <= qReq) :
    effQualityBps qReq qSub mExact mSub <= qReq := by
  unfold effQualityBps
  have hPos : 0 < 2 + mExact + mSub := by omega
  have hMul2 : (1 + mSub) * qSub <= (1 + mSub) * qReq := Nat.mul_le_mul_left (1 + mSub) hLe
  have hEq : (1 + mExact) * qReq + (1 + mSub) * qReq = qReq * (2 + mExact + mSub) := by
    have hSplit : 2 + mExact + mSub = (1 + mExact) + (1 + mSub) := by omega
    rw [hSplit, Nat.mul_add, Nat.mul_comm qReq (1 + mExact), Nat.mul_comm qReq (1 + mSub)]
  have hR : (qReq + 1) * (2 + mExact + mSub) = qReq * (2 + mExact + mSub) + (2 + mExact + mSub) := by
    rw [Nat.add_mul, Nat.one_mul]
  have hBound : (1 + mExact) * qReq + (1 + mSub) * qSub < (qReq + 1) * (2 + mExact + mSub) := by omega
  have hLt : ((1 + mExact) * qReq + (1 + mSub) * qSub) / (2 + mExact + mSub) < qReq + 1 :=
    (Nat.div_lt_iff_lt_mul hPos).mpr hBound
  omega

theorem strict_pin_restores_sla (qReq qSub mExact mSub minReq : Nat)
    (hPin : strictPinRequired qReq qSub mExact mSub minReq = true) :
    effQualityBps qReq qSub mExact mSub < minReq ∧ minReq <= qReq := by
  simpa [strictPinRequired] using hPin

theorem shared_free_pool_sum_conservation (usages : List Nat) (cap : Nat)
    (hAdmit : admitSharedFreePool usages cap = true) :
    listSum usages + 1 <= cap := by
  simpa [admitSharedFreePool] using hAdmit

theorem shared_free_pool_blocks_k_overcount (u1 u2 cap : Nat)
    (h1 : u1 + 1 <= cap)
    (h2 : u2 + 1 <= cap)
    (hOver : cap <= u1 + u2) :
    naivePerModelAdmitTwo u1 u2 cap = true ∧ admitSharedFreePool [u1, u2] cap = false := by
  refine ⟨?_, ?_⟩
  · simp [naivePerModelAdmitTwo, h1, h2]
  · have hSum : listSum [u1, u2] = u1 + u2 := by simp [listSum]
    unfold admitSharedFreePool
    rw [hSum, decide_eq_false_iff_not]
    omega

theorem openrouter_9usd_cliff_monotone (c1 c2 : Nat)
    (hLe : c1 <= c2) :
    openrouterFreeRpdCap c1 <= openrouterFreeRpdCap c2 := by
  unfold openrouterFreeRpdCap
  split <;> split <;> omega

#print axioms overflow_gate_iff_cross_mul
#print axioms overflow_monotone_in_failures
#print axioms eff_quality_lower_bound
#print axioms eff_quality_upper_bound
#print axioms strict_pin_restores_sla
#print axioms shared_free_pool_sum_conservation
#print axioms shared_free_pool_blocks_k_overcount
#print axioms openrouter_9usd_cliff_monotone

end DriftWatchSubstitutionOverflowPool
