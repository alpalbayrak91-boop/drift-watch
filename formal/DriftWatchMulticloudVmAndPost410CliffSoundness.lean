/-
SPDX-License-Identifier: Apache-2.0
Module: DriftWatchMulticloudVmAndPost410CliffSoundness.lean

Scope Statement (Honest Verification Boundary):
Pure-Init Lean 4.36.0 formal verification (--trust=0 -DwarningAsError=true, zero Mathlib
dependencies) for the integer arithmetic and boolean state-machine core of
`drift_watch.multicloud_vm_and_post410_cliff_guard`:
1. Universal proofs (forall-quantified over Nat/Bool via structural algebraic lemmas,
   omega on small bounds, and simp):
   - OCI Ampere A1 monthly PAYG overage exact zero-overage characterization
     (`ocpus * hours <= 1500` and `ramGb * hours <= 9000`), and strict positivity / lower
     bound of overage (`>= 7,320,000` micro-USD for `ocpus >= 3`, `>= 1,008,000` micro-USD
     for `ramGb >= 13`) across any 744-hour (31-day) month.
   - OCI topology zero-USD admissibility rejects prepaid/virtual cards and unlocked PAYG
     compartments.
   - GPU developer cloud powered-off billing equivalence: `poweredOffHours > 0` burns
     strictly positive micro-USD at the full hourly rate (`rate > 0`), whereas arbitrary
     `destroyedHours` adds zero burn; patent-analysis workloads and power-off teardown
     policies are unconditionally rejected.
   - AWS 6-month credit Free Plan rejects permanent zero-USD hosting requests and any
     month `>= 6`.
   - Post-sunset HTTP 410 endpoint transition never permits retries (`retryAllowed = false`)
     on HTTP 410 or post-sunset `/v1/*` paths.
2. Concrete arithmetic boundary sanity check (explicitly proved by kernel definitional
   equality `rfl`):
   - `(2 OCPU, 12 GB, 744 h)` yields `0` micro-USD overage, whereas the stale `(4 OCPU,
     24 GB, 744 h)` target yields `28,044,000` micro-USD (`28.044000` USD/31-day month).
3. Not proved in Lean (covered in Python unittest under `-O`):
   - String parsing of raw URLs/query strings, live HTTP transport status codes, and
     external provider REST headers.
-/

namespace DriftWatch.MulticloudVmAndPost410Cliff

def ociFreeOcpuHours : Nat := 1500
def ociFreeGbHours : Nat := 9000
def ociOcpuRateMicroUsd : Nat := 10000
def ociGbRateMicroUsd : Nat := 1500
def hoursIn31DayMonth : Nat := 744

def ociMonthlyOverageMicroUsd (ocpus ramGb hours : Nat) : Nat :=
  (ocpus * hours - ociFreeOcpuHours) * ociOcpuRateMicroUsd +
    (ramGb * hours - ociFreeGbHours) * ociGbRateMicroUsd

def ociTopologyZeroUsdAdmissible
    (ocpus ramGb hours e2MicroCount minBootGb totalBlockGb objectGb : Nat)
    (paygUpgraded cardPrepaidOrVirtual compartmentQuotaLocked : Bool) : Bool :=
  decide (ocpus * hours <= ociFreeOcpuHours) &&
  decide (ramGb * hours <= ociFreeGbHours) &&
  decide (e2MicroCount <= 2) &&
  decide (47 <= minBootGb) &&
  decide (totalBlockGb <= 200) &&
  decide (objectGb <= 20) &&
  !cardPrepaidOrVirtual &&
  (!paygUpgraded || compartmentQuotaLocked)

inductive GpuWorkloadKind where
  | patentAnalysis
  | leanFormalVerification
  | openDataConnectomics
  | combinatoricsSearch
  deriving Repr, DecidableEq

inductive GpuTeardownAction where
  | destroy
  | powerOff
  deriving Repr, DecidableEq

def gpuWorkloadAllowed : GpuWorkloadKind -> Bool
  | .patentAnalysis => false
  | .leanFormalVerification => true
  | .openDataConnectomics => true
  | .combinatoricsSearch => true

def gpuCreditBurnMicroUsd (activeHours poweredOffHours destroyedHours rateMicroUsd : Nat) : Nat :=
  (activeHours + poweredOffHours + 0 * destroyedHours) * rateMicroUsd

def gpuDispatchAllowed
    (kind : GpuWorkloadKind)
    (teardown : GpuTeardownAction)
    (activeHours poweredOffHours elapsedHours rateMicroUsd poolMicroUsd : Nat) : Bool :=
  gpuWorkloadAllowed kind &&
  decide (teardown = .destroy) &&
  decide (poweredOffHours = 0) &&
  decide (elapsedHours <= 720) &&
  decide ((activeHours + poweredOffHours) * rateMicroUsd <= poolMicroUsd)

def awsBridgeAdmissible
    (monthsElapsed earnedMicroUsd computeEbsMicroUsd ipv4Hours : Nat)
    (requiresPermanentZeroUsd : Bool) : Bool :=
  !requiresPermanentZeroUsd &&
  decide (monthsElapsed < 6) &&
  decide (earnedMicroUsd <= 200000000) &&
  decide (computeEbsMicroUsd + ipv4Hours * 5000 <= earnedMicroUsd)

inductive EndpointGeneration where
  | v1Legacy
  | v2ExtractLegacy
  | v2Active
  deriving Repr, DecidableEq

def post410RetryAllowed
    (gen : EndpointGeneration)
    (nowEpoch sunsetEpoch httpStatus : Nat) : Bool :=
  if decide (httpStatus = 410) then
    false
  else
    match gen with
    | .v1Legacy =>
        if decide (sunsetEpoch <= nowEpoch) then
          false
        else
          decide (httpStatus = 429 || httpStatus = 503)
    | .v2ExtractLegacy => false
    | .v2Active => decide (httpStatus = 429 || httpStatus = 503)

-- Universal Theorem 1: OCI Ampere A1 monthly overage is zero iff both OCPU-hours and GB-hours
-- stay within the post-June-2026 caps (1500 and 9000).
theorem oci_overage_eq_zero_iff
    (ocpus ramGb hours : Nat) :
    ociMonthlyOverageMicroUsd ocpus ramGb hours = 0 ↔
      ocpus * hours <= 1500 ∧ ramGb * hours <= 9000 := by
  unfold ociMonthlyOverageMicroUsd ociFreeOcpuHours ociFreeGbHours
  unfold ociOcpuRateMicroUsd ociGbRateMicroUsd
  simp [Nat.add_eq_zero_iff, Nat.mul_eq_zero, Nat.sub_eq_zero_iff_le]

-- Universal Theorem 2: In any 31-day (744-hour) month, every A1 configuration with ocpus >= 3
-- incurs >= 7,320,000 micro-USD (7.320000 USD) monthly PAYG overage.
theorem oci_31d_three_or_more_ocpus_strict_overage
    (ocpus ramGb : Nat)
    (hOcpu : 3 <= ocpus) :
    7320000 <= ociMonthlyOverageMicroUsd ocpus ramGb hoursIn31DayMonth := by
  unfold ociMonthlyOverageMicroUsd ociFreeOcpuHours ociFreeGbHours
  unfold ociOcpuRateMicroUsd ociGbRateMicroUsd hoursIn31DayMonth
  have hMul : 2232 <= ocpus * 744 := by
    have h0 : 3 * 744 <= ocpus * 744 := Nat.mul_le_mul_right 744 hOcpu
    exact h0
  have hSub : 732 <= ocpus * 744 - 1500 := Nat.le_sub_of_add_le (by omega)
  have hCost : 732 * 10000 <= (ocpus * 744 - 1500) * 10000 :=
    Nat.mul_le_mul_right 10000 hSub
  exact Nat.le_trans hCost (Nat.le_add_right _ _)

-- Universal Theorem 3: In any 31-day (744-hour) month, every A1 configuration with ramGb >= 13
-- incurs >= 1,008,000 micro-USD (1.008000 USD) monthly PAYG overage.
theorem oci_31d_thirteen_or_more_gb_strict_overage
    (ocpus ramGb : Nat)
    (hRam : 13 <= ramGb) :
    1008000 <= ociMonthlyOverageMicroUsd ocpus ramGb hoursIn31DayMonth := by
  unfold ociMonthlyOverageMicroUsd ociFreeOcpuHours ociFreeGbHours
  unfold ociOcpuRateMicroUsd ociGbRateMicroUsd hoursIn31DayMonth
  have hMul : 9672 <= ramGb * 744 := by
    have h0 : 13 * 744 <= ramGb * 744 := Nat.mul_le_mul_right 744 hRam
    exact h0
  have hSub : 672 <= ramGb * 744 - 9000 := Nat.le_sub_of_add_le (by omega)
  have hCost : 672 * 1500 <= (ramGb * 744 - 9000) * 1500 :=
    Nat.mul_le_mul_right 1500 hSub
  exact Nat.le_trans hCost (Nat.le_add_left _ _)

-- Concrete Boundary Sanity Check (explicitly labeled rfl): (2 OCPU, 12 GB, 744 h) = 0 micro-USD,
-- whereas stale (4 OCPU, 24 GB, 744 h) = 28,044,000 micro-USD (28.044000 USD/31d month).
theorem oci_31d_safe_2x12_vs_stale_4x24_exact :
    ociMonthlyOverageMicroUsd 2 12 hoursIn31DayMonth = 0 ∧
      ociMonthlyOverageMicroUsd 4 24 hoursIn31DayMonth = 28044000 :=
  ⟨rfl, rfl⟩

-- Universal Theorem 4: OCI zero-USD admissibility unconditionally rejects prepaid/virtual cards
-- and unlocked PAYG compartments.
theorem oci_admissibility_rejects_prepaid_and_unlocked_payg
    (ocpus ramGb hours e2Micro minBoot totalBlock objectGb : Nat)
    (payg lock : Bool) :
    ociTopologyZeroUsdAdmissible ocpus ramGb hours e2Micro minBoot totalBlock objectGb payg true lock = false ∧
      ociTopologyZeroUsdAdmissible ocpus ramGb hours e2Micro minBoot totalBlock objectGb true false false = false := by
  unfold ociTopologyZeroUsdAdmissible
  simp

-- Universal Theorem 5: GPU powered-off hours burn strictly positive credits at the full hourly
-- rate, whereas arbitrary destroyed hours add zero burn.
theorem gpu_powered_off_burns_full_rate_while_destroyed_burns_zero
    (activeHours poweredOffHours d1 d2 rate : Nat)
    (hOff : 0 < poweredOffHours)
    (hRate : 0 < rate) :
    gpuCreditBurnMicroUsd activeHours 0 d1 rate <
      gpuCreditBurnMicroUsd activeHours poweredOffHours d2 rate ∧
    gpuCreditBurnMicroUsd activeHours poweredOffHours d1 rate =
      gpuCreditBurnMicroUsd activeHours poweredOffHours d2 rate := by
  unfold gpuCreditBurnMicroUsd
  simp only [Nat.zero_mul, Nat.add_zero, Nat.add_mul]
  have hPos : 0 < poweredOffHours * rate := Nat.mul_pos hOff hRate
  simp [Nat.lt_add_of_pos_right hPos]

-- Universal Theorem 6: Patent analysis workloads and power-off teardown policies are
-- unconditionally blocked by GPU cloud dispatch.
theorem gpu_dispatch_blocks_patent_and_poweroff
    (kind : GpuWorkloadKind)
    (teardown : GpuTeardownAction)
    (a p e r pool : Nat) :
    gpuDispatchAllowed .patentAnalysis teardown a p e r pool = false ∧
      gpuDispatchAllowed kind .powerOff a p e r pool = false := by
  unfold gpuDispatchAllowed gpuWorkloadAllowed
  simp

-- Universal Theorem 7: AWS 6-month Free Plan never admits permanent zero-USD workloads or
-- monthsElapsed >= 6.
theorem aws_bridge_rejects_permanent_or_expired
    (months earned compute ipv4 : Nat)
    (perm : Bool)
    (hExpired : 6 <= months) :
    awsBridgeAdmissible months earned compute ipv4 true = false ∧
      awsBridgeAdmissible months earned compute ipv4 perm = false := by
  unfold awsBridgeAdmissible
  have hNotLt : ¬ (months < 6) := by omega
  simp [hNotLt]

-- Universal Theorem 8: HTTP 410 responses and post-sunset /v1/* endpoints never allow retries.
theorem post410_and_post_sunset_v1_never_retry
    (gen : EndpointGeneration)
    (nowEpoch sunsetEpoch status : Nat)
    (hPost : sunsetEpoch <= nowEpoch) :
    post410RetryAllowed gen nowEpoch sunsetEpoch 410 = false ∧
      post410RetryAllowed .v1Legacy nowEpoch sunsetEpoch status = false := by
  unfold post410RetryAllowed
  by_cases h410 : status = 410
  · subst h410
    simp
  · simp [h410, hPost]

end DriftWatch.MulticloudVmAndPost410Cliff
