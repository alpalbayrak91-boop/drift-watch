/-!
# DriftWatchBigQueryDryRunByteGuardSoundness.lean

## What This File Proves (Pure-Init Lean 4, zero sorry, zero Classical.choice, zero finite decide)
Universal soundness theorems over arbitrary natural numbers (`Nat`) and flags (`Bool`) for
`drift_watch.bigquery_dryrun_byte_guard`:
1. `effectiveBilled_ge_dryRun`: BigQuery's `10 MiB` (`minQueryBytes`) minimum per-query billing
   floor when `0 < dryRunEst` never underestimates `dryRunEst`.
2. `bq_admissible_zero_overage`: Whenever `bqAdmissible = true`, `lock80Cap <= freeTierBytes`,
   and server-enforced `maximumBytesBilled := effectiveBilledBytes dryRunEst minQueryBytes`
   bounds `actualBilled`, cumulative usage stays within `freeTierBytes` and `bqOverageMicroUsd = 0`.
3. `bq_lock80_preserves_20pct_headroom`: Under `5 * lock80Cap <= 4 * freeTierBytes`, every admitted
   query preserves at least `20%` untouched monthly free-tier byte headroom.
4. `bq_heavy_blob_unconditionally_rejected`: Unprojected heavy text/blob queries (`hasHeavyBlob = true`)
   are unconditionally rejected (`false`) even when `usedBytes = 0`.
5. `bq_per_query_cap_enforced`: Any query whose effective billed bytes exceed `queryCap` is rejected.
6. `bq_admissible_monotone_used`: Admissibility is monotone non-increasing in cumulative `usedBytes`.

## What This File Does NOT Prove
- It models BigQuery's server-side `maximumBytesBilled` contract as the explicit hypothesis
  `h_billed : actualBilled <= effectiveBilledBytes dryRunEst minQueryBytes`.
- SQL AST completeness beyond the modeled `hasHeavyBlob : Bool` detector is outside scope.
-/

namespace DriftWatchBigQueryDryRunByteGuard

def ceilDiv (a b : Nat) : Nat :=
  (a + b - 1) / b

def effectiveBilledBytes (dryRunEst minQueryBytes : Nat) : Nat :=
  if Nat.beq dryRunEst 0 then
    0
  else if Nat.ble minQueryBytes dryRunEst then
    dryRunEst
  else
    minQueryBytes

def bqOverageMicroUsd (totalBytes freeTierBytes tibBytes pricePerTibMicroUsd : Nat) : Nat :=
  if Nat.ble totalBytes freeTierBytes then
    0
  else
    ceilDiv ((totalBytes - freeTierBytes) * pricePerTibMicroUsd) tibBytes

def bqAdmissible
    (usedBytes dryRunEst minQueryBytes lock80Cap queryCap : Nat)
    (hasHeavyBlob : Bool) : Bool :=
  let eff := effectiveBilledBytes dryRunEst minQueryBytes
  (!hasHeavyBlob) && Nat.ble eff queryCap && Nat.ble (usedBytes + eff) lock80Cap

theorem effectiveBilled_ge_dryRun
    (dryRunEst minQueryBytes : Nat) :
    dryRunEst <= effectiveBilledBytes dryRunEst minQueryBytes := by
  unfold effectiveBilledBytes
  cases h0 : Nat.beq dryRunEst 0 with
  | true =>
      rw [Nat.beq_eq] at h0
      omega
  | false =>
      cases hm : Nat.ble minQueryBytes dryRunEst with
      | true =>
          simp
      | false =>
          rw [Bool.eq_false_iff, Ne, Nat.ble_eq] at hm
          simp
          omega

theorem bq_admissible_zero_overage
    (usedBytes dryRunEst minQueryBytes actualBilled freeTierBytes lock80Cap queryCap tibBytes priceMicro : Nat)
    (hasHeavyBlob : Bool)
    (h_adm : bqAdmissible usedBytes dryRunEst minQueryBytes lock80Cap queryCap hasHeavyBlob = true)
    (h_lock : lock80Cap <= freeTierBytes)
    (h_billed : actualBilled <= effectiveBilledBytes dryRunEst minQueryBytes) :
    bqOverageMicroUsd (usedBytes + actualBilled) freeTierBytes tibBytes priceMicro = 0 := by
  unfold bqAdmissible at h_adm
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at h_adm
  have h_sum : Nat.ble (usedBytes + actualBilled) freeTierBytes = true := by
    rw [Nat.ble_eq]
    omega
  unfold bqOverageMicroUsd
  simp [h_sum]

theorem bq_lock80_preserves_20pct_headroom
    (usedBytes dryRunEst minQueryBytes actualBilled freeTierBytes lock80Cap queryCap : Nat)
    (hasHeavyBlob : Bool)
    (h_adm : bqAdmissible usedBytes dryRunEst minQueryBytes lock80Cap queryCap hasHeavyBlob = true)
    (h_lock80 : 5 * lock80Cap <= 4 * freeTierBytes)
    (h_billed : actualBilled <= effectiveBilledBytes dryRunEst minQueryBytes) :
    5 * (usedBytes + actualBilled) <= 4 * freeTierBytes := by
  unfold bqAdmissible at h_adm
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at h_adm
  omega

theorem bq_heavy_blob_unconditionally_rejected
    (usedBytes dryRunEst minQueryBytes lock80Cap queryCap : Nat) :
    bqAdmissible usedBytes dryRunEst minQueryBytes lock80Cap queryCap true = false := by
  unfold bqAdmissible
  simp

theorem bq_per_query_cap_enforced
    (usedBytes dryRunEst minQueryBytes lock80Cap queryCap : Nat)
    (hasHeavyBlob : Bool)
    (h_over : queryCap < effectiveBilledBytes dryRunEst minQueryBytes) :
    bqAdmissible usedBytes dryRunEst minQueryBytes lock80Cap queryCap hasHeavyBlob = false := by
  unfold bqAdmissible
  have h_not : Nat.ble (effectiveBilledBytes dryRunEst minQueryBytes) queryCap = false := by
    rw [Bool.eq_false_iff, Ne, Nat.ble_eq]
    omega
  simp [h_not]

theorem bq_admissible_monotone_used
    (u1 u2 dryRunEst minQueryBytes lock80Cap queryCap : Nat)
    (hasHeavyBlob : Bool)
    (h_le : u1 <= u2)
    (h_adm : bqAdmissible u2 dryRunEst minQueryBytes lock80Cap queryCap hasHeavyBlob = true) :
    bqAdmissible u1 dryRunEst minQueryBytes lock80Cap queryCap hasHeavyBlob = true := by
  unfold bqAdmissible at *
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at *
  rcases h_adm with ⟨⟨hb, hq⟩, hu⟩
  exact ⟨⟨hb, hq⟩, by omega⟩

#print axioms effectiveBilled_ge_dryRun
#print axioms bq_admissible_zero_overage
#print axioms bq_lock80_preserves_20pct_headroom
#print axioms bq_heavy_blob_unconditionally_rejected
#print axioms bq_per_query_cap_enforced
#print axioms bq_admissible_monotone_used

end DriftWatchBigQueryDryRunByteGuard
