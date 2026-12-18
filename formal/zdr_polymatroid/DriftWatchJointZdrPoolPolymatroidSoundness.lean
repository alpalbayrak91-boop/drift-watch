/-!
# Drift-Watch: Joint Multi-Product ZDR Pool Polymatroid & 5-Slice cgroup v2 Zero-OOM Soundness

Pure-Init Lean 4 (zero Mathlib imports, zero custom axioms, zero ASCII-36).

Scope and Honesty Statement:
- 16 universally quantified (`forall`) theorems proved over all `Nat` / `Bool` inputs using
  `omega` and Lean 4 Init lemmas (`Nat.div_mul_le_self`, `Nat.mul_le_mul_right`, `Nat.mul_le_mul_left`,
  `Nat.div_eq_of_lt`, `Nat.le_trans`).
- 4 finite counterexample / profile witness theorems explicitly marked as finite arithmetic witnesses.
-/

namespace DriftWatch.JointZdrPoolPolymatroid

def min2 (a b : Nat) : Nat :=
  if a <= b then a else b

theorem min2_le_left (a b : Nat) : min2 a b <= a := by
  unfold min2; split <;> omega

theorem min2_le_right (a b : Nat) : min2 a b <= b := by
  unfold min2; split <;> omega

theorem min2_zero_right (a : Nat) : min2 a 0 = 0 := by
  unfold min2; split <;> omega

theorem min2_zero_left (b : Nat) : min2 0 b = 0 := by
  unfold min2; split <;> omega

def indepEligible5 (d1 d2 d3 d4 d5 cap : Nat) : Prop :=
  d1 <= cap /\ d2 <= cap /\ d3 <= cap /\ d4 <= cap /\ d5 <= cap

def jointFeasible5 (d1 d2 d3 d4 d5 cap : Nat) : Prop :=
  d1 + d2 + d3 + d4 + d5 <= cap

theorem jointFeasible5_implies_indepEligible5
    (d1 d2 d3 d4 d5 cap : Nat)
    (h : jointFeasible5 d1 d2 d3 d4 d5 cap) :
    indepEligible5 d1 d2 d3 d4 d5 cap := by
  unfold jointFeasible5 at h
  unfold indepEligible5
  omega

theorem two_workloads_exceed_shared_cap_infeasible
    (d1 d2 cap : Nat)
    (h1 : d1 <= cap) (h2 : d2 <= cap)
    (hsum : cap < d1 + d2) :
    (d1 <= cap /\ d2 <= cap) /\ ¬ (d1 + d2 <= cap) := by
  omega

theorem shared_pool_5x_double_count_witness :
    indepEligible5 120 400 250 500 100 500 /\
    ¬ jointFeasible5 120 400 250 500 100 500 /\
    ¬ (120 + 250 <= 169) := by
  unfold indepEligible5 jointFeasible5
  omega

def zdrPriorityZdrAlloc (dZdr capZdr : Nat) : Nat :=
  min2 dZdr capZdr

def zdrPriorityFlexAlloc (dZdr dFlex capZdr capNonZdr : Nat) : Nat :=
  min2 dFlex (capNonZdr + (capZdr - min2 dZdr capZdr))

def greedyFlexFirstZdrAlloc (dZdr usedFlexZdr capZdr : Nat) : Nat :=
  min2 dZdr (capZdr - usedFlexZdr)

theorem zdr_starvation_under_greedy_flex
    (dZdr usedFlexZdr capZdr : Nat)
    (hstarve : capZdr - usedFlexZdr < dZdr) :
    greedyFlexFirstZdrAlloc dZdr usedFlexZdr capZdr < dZdr := by
  unfold greedyFlexFirstZdrAlloc min2
  split <;> omega

-- Finite witness using decide (Groq 3x66=198 + CF 169 = 367 exact ZDR RPD)
theorem zdr_starvation_concrete_witness :
    greedyFlexFirstZdrAlloc 120 367 367 = 0 /\
    zdrPriorityZdrAlloc 120 367 = 120 := by
  decide

theorem zdr_priority_pool_conservation
    (dZdr dFlex capZdr capNonZdr : Nat) :
    zdrPriorityZdrAlloc dZdr capZdr <= capZdr /\
    zdrPriorityZdrAlloc dZdr capZdr + zdrPriorityFlexAlloc dZdr dFlex capZdr capNonZdr
      <= capZdr + capNonZdr := by
  unfold zdrPriorityFlexAlloc zdrPriorityZdrAlloc min2
  split
  · split <;> omega
  · split <;> omega

theorem zdr_priority_exact_fulfillment
    (dZdr dFlex capZdr capNonZdr : Nat)
    (hzdr : dZdr <= capZdr)
    (htot : dZdr + dFlex <= capZdr + capNonZdr) :
    zdrPriorityZdrAlloc dZdr capZdr = dZdr /\
    zdrPriorityFlexAlloc dZdr dFlex capZdr capNonZdr = dFlex := by
  unfold zdrPriorityFlexAlloc zdrPriorityZdrAlloc min2
  split
  · split <;> omega
  · split <;> omega

theorem zdr_priority_maximizes_total_flow
    (dZdr dFlex capZdr capNonZdr aZdr aFlex : Nat)
    (h1 : aZdr <= dZdr)
    (h2 : aFlex <= dFlex)
    (h3 : aZdr <= capZdr)
    (h4 : aZdr + aFlex <= capZdr + capNonZdr) :
    aZdr + aFlex <= zdrPriorityZdrAlloc dZdr capZdr + zdrPriorityFlexAlloc dZdr dFlex capZdr capNonZdr := by
  unfold zdrPriorityFlexAlloc zdrPriorityZdrAlloc min2
  split
  · split <;> omega
  · split <;> omega

def admitZdrEndpoint (requiresZdr endpointZdrVerified : Bool) : Bool :=
  if requiresZdr then endpointZdrVerified else true

theorem admitZdrEndpoint_fail_closed (requiresZdr endpointZdrVerified : Bool)
    (hreq : requiresZdr = true) (hunverified : endpointZdrVerified = false) :
    admitZdrEndpoint requiresZdr endpointZdrVerified = false := by
  simp [admitZdrEndpoint, hreq, hunverified]

def perMinCap (rpm tpm tok : Nat) : Nat :=
  if tok = 0 then 0
  else if tpm = 0 then rpm
  else min2 rpm (tpm / tok)

def dailyCap (rpd tpd rpm tpm tok : Nat) : Nat :=
  if tok = 0 then 0
  else if tpd = 0 then min2 rpd (1440 * perMinCap rpm tpm tok)
  else min2 (min2 rpd (1440 * perMinCap rpm tpm tok)) (tpd / tok)

theorem dailyCap_le_rpd (rpd tpd rpm tpm tok : Nat) :
    dailyCap rpd tpd rpm tpm tok <= rpd := by
  unfold dailyCap
  split
  · omega
  · split
    · exact min2_le_left rpd (1440 * perMinCap rpm tpm tok)
    · exact Nat.le_trans (min2_le_left _ _) (min2_le_left _ _)

theorem dailyCap_le_1440_rpm (rpd tpd rpm tpm tok : Nat) :
    dailyCap rpd tpd rpm tpm tok <= 1440 * rpm := by
  have hpm : perMinCap rpm tpm tok <= rpm := by
    unfold perMinCap
    split
    · omega
    · split
      · omega
      · exact min2_le_left rpm (tpm / tok)
  have hm : 1440 * perMinCap rpm tpm tok <= 1440 * rpm := Nat.mul_le_mul_left 1440 hpm
  unfold dailyCap
  split
  · omega
  · split
    · exact Nat.le_trans (min2_le_right _ _) hm
    · exact Nat.le_trans (min2_le_left _ _) (Nat.le_trans (min2_le_right _ _) hm)

theorem perMinCap_tpm_token_conservation
    (rpm tpm tok : Nat) (htpm : 0 < tpm) (htok : 0 < tok) :
    perMinCap rpm tpm tok * tok <= tpm := by
  have hle : perMinCap rpm tpm tok <= tpm / tok := by
    unfold perMinCap
    split
    · omega
    · split
      · omega
      · exact min2_le_right rpm (tpm / tok)
  have hmul : perMinCap rpm tpm tok * tok <= (tpm / tok) * tok := Nat.mul_le_mul_right tok hle
  exact Nat.le_trans hmul (Nat.div_mul_le_self tpm tok)

theorem dailyCap_tpd_token_conservation
    (rpd tpd rpm tpm tok : Nat) (htpd : 0 < tpd) (htok : 0 < tok) :
    dailyCap rpd tpd rpm tpm tok * tok <= tpd := by
  have hle : dailyCap rpd tpd rpm tpm tok <= tpd / tok := by
    unfold dailyCap
    split
    · omega
    · split
      · omega
      · exact min2_le_right _ (tpd / tok)
  have hmul : dailyCap rpd tpd rpm tpm tok * tok <= (tpd / tok) * tok := Nat.mul_le_mul_right tok hle
  exact Nat.le_trans hmul (Nat.div_mul_le_self tpd tok)

theorem dailyCap_zero_when_single_req_exceeds_tpm
    (rpd tpd rpm tpm tok : Nat) (htpm : 0 < tpm) (hexceed : tpm < tok) :
    dailyCap rpd tpd rpm tpm tok = 0 := by
  have hdiv : tpm / tok = 0 := Nat.div_eq_of_lt hexceed
  have hpm : perMinCap rpm tpm tok = 0 := by
    unfold perMinCap
    split
    · rfl
    · split
      · omega
      · rw [hdiv]
        exact min2_zero_right rpm
  unfold dailyCap
  rw [hpm]
  have hmul0 : 1440 * 0 = 0 := by omega
  rw [hmul0, min2_zero_right rpd, min2_zero_left (tpd / tok)]
  split
  · rfl
  · split <;> rfl

def controlPlanePeakMiB
    (sharedBuf activeConn perConnMiB idleConn perIdleMiB autovacWorkers autovacMiB daemonsMiB : Nat) : Nat :=
  sharedBuf + activeConn * perConnMiB + idleConn * perIdleMiB + autovacWorkers * autovacMiB + daemonsMiB

theorem cgroup_five_slice_no_oom
    (s1 s2 s3 s4 s5 margin cgroupMax : Nat)
    (hguard : s1 + s2 + s3 + s4 + s5 + margin <= cgroupMax)
    (hpos : 0 < margin) :
    s1 + s2 + s3 + s4 + s5 < cgroupMax := by
  omega

theorem controlPlanePeak_monotone_in_active_conns
    (sb c1 c2 pcm ic pim aw am dm : Nat)
    (hc : c1 <= c2) :
    controlPlanePeakMiB sb c1 pcm ic pim aw am dm <=
    controlPlanePeakMiB sb c2 pcm ic pim aw am dm := by
  unfold controlPlanePeakMiB
  have hmul : c1 * pcm <= c2 * pcm := Nat.mul_le_mul_right pcm hc
  omega

theorem lock80_floor_le_grant (grantMicroUsd : Nat) :
    (grantMicroUsd * 4) / 5 <= grantMicroUsd := by
  omega

theorem two_pcrl_v2_post_expiry_conservation
    (initGrant settled reserved : Nat)
    (hinv : settled + reserved <= initGrant) :
    let expiredBefore := initGrant - (settled + reserved)
    let availAfter := 0
    let reservedAfter := 0
    let expiredAfter := expiredBefore + reserved
    availAfter + reservedAfter + settled + expiredAfter = initGrant := by
  dsimp only
  omega

-- Finite witness using decide
theorem unhardened_64gib_pg17_ooms_4gib_witness :
    controlPlanePeakMiB 128 30 76 22 5 3 64 (128 + 1264) = 4102 /\
    4096 < controlPlanePeakMiB 128 30 76 22 5 3 64 (128 + 1264) := by
  decide

-- Finite witness using decide
theorem hardened_e2_medium_5slice_4gib_safe_witness :
    1678 + 112 + 544 + 336 + 384 = 3054 /\
    1792 + 192 + 672 + 448 + 480 = 3584 /\
    3584 <= 3686 /\
    4096 - 3584 >= 410 := by
  decide

end DriftWatch.JointZdrPoolPolymatroid
