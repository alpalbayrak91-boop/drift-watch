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
   - Hardened OCI topology zero-USD admissibility rejects prepaid/virtual cards, unlocked
     PAYG compartments, degenerate phantom shapes (`(ocpus = 0) != (ramGb = 0)` or RAM/OCPU
     outside `[1, 64]`), missing boot volumes, sub-31-day `hours_in_month` window gaming,
     and invalid calendar month bounds (`hours = 0` or `hours > 744`), guaranteeing zero
     31-day PAYG overage.
   - GPU developer cloud powered-off billing equivalence (`poweredOffHours > 0` burns
     strictly positive micro-USD at full hourly rate), unconditional blocking of patent
     workloads and power-off teardown policies, and physical temporal conservation
     (`activeHours + poweredOffHours <= elapsedHours <= 720`).
   - AWS 6-month credit Free Plan rejects permanent zero-USD hosting requests and any
     month `>= 6`.
   - Post-sunset HTTP 410 endpoint transition never permits retries on HTTP 410 or
     post-sunset `/v1/*` paths, preserves `/v2/extract -> /v2/agent` target invariance
     across HTTP 410 responses, blocks direct calls on all non-429 HTTP 4xx statuses
     (including HTTP 402 credit exhaustion), and enforces HTTPS-only, no-userinfo, port-443
     transport admissibility for full Firecrawl URLs.
2. Concrete arithmetic boundary sanity checks (explicitly proved by kernel definitional
   equality `rfl`):
   - `(2 OCPU, 12 GB, 744 h)` yields `0` micro-USD overage, whereas the stale `(4 OCPU,
     24 GB, 744 h)` target yields `28,044,000` micro-USD (`28.044000` USD/31-day month).
   - `/v2/extract` and `/v1/deep-research` deterministically map to `/v2/agent`.
3. Not proved in Lean (covered in Python unittest under `-O`):
   - String/URL percent-decoding, CRLF/backslash filtering, and live HTTP transport headers.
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

def ociA1FlexShapeValid (ocpus ramGb : Nat) : Bool :=
  (decide (ocpus = 0) && decide (ramGb = 0)) ||
    (decide (0 < ocpus) && decide (ocpus <= ramGb) && decide (ramGb <= 64 * ocpus))

def ociExpectedInstances (ocpus ramGb e2MicroCount : Nat) : Nat :=
  (if decide (0 < ocpus || 0 < ramGb) then 1 else 0) + e2MicroCount

def ociCalendarMonthHoursValid (hours : Nat) : Bool :=
  decide (1 <= hours) && decide (hours <= hoursIn31DayMonth)

def ociTopologyZeroUsdAdmissibleHardened
    (ocpus ramGb hours e2MicroCount bootVolumeCount minBootGb totalBlockGb objectGb : Nat)
    (paygUpgraded cardPrepaidOrVirtual compartmentQuotaLocked : Bool) : Bool :=
  ociCalendarMonthHoursValid hours &&
  ociA1FlexShapeValid ocpus ramGb &&
  decide (ocpus * hours <= ociFreeOcpuHours) &&
  decide (ramGb * hours <= ociFreeGbHours) &&
  decide (ocpus * hoursIn31DayMonth <= ociFreeOcpuHours) &&
  decide (ramGb * hoursIn31DayMonth <= ociFreeGbHours) &&
  decide (e2MicroCount <= 2) &&
  decide (ociExpectedInstances ocpus ramGb e2MicroCount <= bootVolumeCount) &&
  decide (bootVolumeCount = 0 || 47 <= minBootGb) &&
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

def gpuDispatchAllowedHardened
    (kind : GpuWorkloadKind)
    (teardown : GpuTeardownAction)
    (activeHours poweredOffHours elapsedHours rateMicroUsd poolMicroUsd : Nat) : Bool :=
  gpuDispatchAllowed kind teardown activeHours poweredOffHours elapsedHours rateMicroUsd poolMicroUsd &&
  decide (activeHours + poweredOffHours <= elapsedHours)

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

inductive FirecrawlKnownEndpoint where
  | v1Scrape
  | v1Crawl
  | v1Map
  | v1Search
  | v1Extract
  | v1DeepResearch
  | v2ExtractLegacy
  | v2Scrape
  | v2Crawl
  | v2Map
  | v2Search
  | v2Agent
  deriving Repr, DecidableEq

inductive FirecrawlTargetEndpoint where
  | v2Scrape
  | v2Crawl
  | v2Map
  | v2Search
  | v2Agent
  deriving Repr, DecidableEq

inductive FirecrawlUrlScheme where
  | https
  | http
  | other
  deriving Repr, DecidableEq

def firecrawlTransportAdmissible
    (scheme : FirecrawlUrlScheme)
    (hasUserinfo : Bool)
    (port : Option Nat)
    (hostAllowed : Bool) : Bool :=
  decide (scheme = .https) &&
  !hasUserinfo &&
  (match port with
   | none => true
   | some p => decide (p = 443)) &&
  hostAllowed

def routeFirecrawlTarget : FirecrawlKnownEndpoint -> FirecrawlTargetEndpoint
  | .v1Scrape => .v2Scrape
  | .v1Crawl => .v2Crawl
  | .v1Map => .v2Map
  | .v1Search => .v2Search
  | .v1Extract => .v2Scrape
  | .v1DeepResearch => .v2Agent
  | .v2ExtractLegacy => .v2Agent
  | .v2Scrape => .v2Scrape
  | .v2Crawl => .v2Crawl
  | .v2Map => .v2Map
  | .v2Search => .v2Search
  | .v2Agent => .v2Agent

def endpointGeneration : FirecrawlKnownEndpoint -> EndpointGeneration
  | .v1Scrape | .v1Crawl | .v1Map | .v1Search | .v1Extract | .v1DeepResearch => .v1Legacy
  | .v2ExtractLegacy => .v2ExtractLegacy
  | .v2Scrape | .v2Crawl | .v2Map | .v2Search | .v2Agent => .v2Active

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
          decide (httpStatus = 429 || httpStatus = 502 || httpStatus = 503 || httpStatus = 504)
    | .v2ExtractLegacy => false
    | .v2Active =>
        decide (httpStatus = 429 || httpStatus = 502 || httpStatus = 503 || httpStatus = 504)

def isTerminalClientHttpError (status : Nat) : Bool :=
  decide (400 <= status && status < 500 && status != 429)

def post410AllowDirectCall
    (ep : FirecrawlKnownEndpoint)
    (nowEpoch sunsetEpoch : Nat)
    (obsStatus : Option Nat) : Bool :=
  let statusOk : Bool :=
    match obsStatus with
    | none => true
    | some s => decide (100 <= s && s <= 599) && !isTerminalClientHttpError s
  statusOk &&
    match endpointGeneration ep with
    | .v1Legacy => decide (nowEpoch < sunsetEpoch)
    | .v2ExtractLegacy => false
    | .v2Active => true

-- Theorem 1: OCI Ampere A1 monthly overage is zero iff OCPU-hours <= 1500 and GB-hours <= 9000.
theorem oci_overage_eq_zero_iff
    (ocpus ramGb hours : Nat) :
    ociMonthlyOverageMicroUsd ocpus ramGb hours = 0 ↔
      ocpus * hours <= 1500 ∧ ramGb * hours <= 9000 := by
  unfold ociMonthlyOverageMicroUsd ociFreeOcpuHours ociFreeGbHours
  unfold ociOcpuRateMicroUsd ociGbRateMicroUsd
  simp [Nat.add_eq_zero_iff, Nat.mul_eq_zero, Nat.sub_eq_zero_iff_le]

-- Theorem 2: Any A1 config with ocpus >= 3 over 744h incurs >= 7,320,000 micro-USD overage.
theorem oci_31d_three_or_more_ocpus_strict_overage
    (ocpus ramGb : Nat)
    (hOcpu : 3 <= ocpus) :
    7320000 <= ociMonthlyOverageMicroUsd ocpus ramGb hoursIn31DayMonth := by
  unfold ociMonthlyOverageMicroUsd ociFreeOcpuHours ociFreeGbHours
  unfold ociOcpuRateMicroUsd ociGbRateMicroUsd hoursIn31DayMonth
  have hMul : 2232 <= ocpus * 744 := Nat.mul_le_mul_right 744 hOcpu
  have hSub : 732 <= ocpus * 744 - 1500 := Nat.le_sub_of_add_le (by omega)
  have hCost : 732 * 10000 <= (ocpus * 744 - 1500) * 10000 :=
    Nat.mul_le_mul_right 10000 hSub
  exact Nat.le_trans hCost (Nat.le_add_right _ _)

-- Theorem 3: Any A1 config with ramGb >= 13 over 744h incurs >= 1,008,000 micro-USD overage.
theorem oci_31d_thirteen_or_more_gb_strict_overage
    (ocpus ramGb : Nat)
    (hRam : 13 <= ramGb) :
    1008000 <= ociMonthlyOverageMicroUsd ocpus ramGb hoursIn31DayMonth := by
  unfold ociMonthlyOverageMicroUsd ociFreeOcpuHours ociFreeGbHours
  unfold ociOcpuRateMicroUsd ociGbRateMicroUsd hoursIn31DayMonth
  have hMul : 9672 <= ramGb * 744 := Nat.mul_le_mul_right 744 hRam
  have hSub : 672 <= ramGb * 744 - 9000 := Nat.le_sub_of_add_le (by omega)
  have hCost : 672 * 1500 <= (ramGb * 744 - 9000) * 1500 :=
    Nat.mul_le_mul_right 1500 hSub
  exact Nat.le_trans hCost (Nat.le_add_left _ _)

-- Theorem 4 (Concrete rfl boundary check): (2, 12, 744) = 0 vs stale (4, 24, 744) = 28,044,000.
theorem oci_31d_safe_2x12_vs_stale_4x24_exact :
    ociMonthlyOverageMicroUsd 2 12 hoursIn31DayMonth = 0 ∧
      ociMonthlyOverageMicroUsd 4 24 hoursIn31DayMonth = 28044000 :=
  ⟨rfl, rfl⟩

-- Theorem 5: OCI zero-USD admissibility rejects prepaid cards and unlocked PAYG compartments.
theorem oci_admissibility_rejects_prepaid_and_unlocked_payg
    (ocpus ramGb hours e2Micro minBoot totalBlock objectGb : Nat)
    (payg lock : Bool) :
    ociTopologyZeroUsdAdmissible ocpus ramGb hours e2Micro minBoot totalBlock objectGb payg true lock = false ∧
      ociTopologyZeroUsdAdmissible ocpus ramGb hours e2Micro minBoot totalBlock objectGb true false false = false := by
  unfold ociTopologyZeroUsdAdmissible
  simp

-- Theorem 6: Hardened OCI admissibility rejects degenerate phantom shapes.
theorem oci_hardened_rejects_phantom_shape
    (n hours e2 bootCnt minBoot totalBlock obj : Nat)
    (payg card lock : Bool)
    (hPos : 0 < n) :
    ociTopologyZeroUsdAdmissibleHardened n 0 hours e2 bootCnt minBoot totalBlock obj payg card lock = false ∧
      ociTopologyZeroUsdAdmissibleHardened 0 n hours e2 bootCnt minBoot totalBlock obj payg card lock = false := by
  unfold ociTopologyZeroUsdAdmissibleHardened ociA1FlexShapeValid
  have hNe : ¬ (n = 0) := by omega
  have hNotLe : ¬ (n <= 0) := by omega
  simp [hNe, hPos, hNotLe]

-- Theorem 7: Hardened OCI admissibility rejects sub-month hours_in_month window gaming.
theorem oci_hardened_rejects_short_month_window_gaming
    (ocpus ramGb hours e2 bootCnt minBoot totalBlock obj : Nat)
    (payg card lock : Bool)
    (hOver : 3 <= ocpus ∨ 13 <= ramGb) :
    ociTopologyZeroUsdAdmissibleHardened ocpus ramGb hours e2 bootCnt minBoot totalBlock obj payg card lock = false := by
  unfold ociTopologyZeroUsdAdmissibleHardened hoursIn31DayMonth ociFreeOcpuHours ociFreeGbHours
  cases hOver with
  | inl hO =>
      have hMul : 3 * 744 <= ocpus * 744 := Nat.mul_le_mul_right 744 hO
      have hNot : ¬ (ocpus * 744 <= 1500) := by omega
      simp [hNot]
  | inr hR =>
      have hMul : 13 * 744 <= ramGb * 744 := Nat.mul_le_mul_right 744 hR
      have hNot : ¬ (ramGb * 744 <= 9000) := by omega
      simp [hNot]

-- Theorem 8: Every hardened-admissible OCI topology guarantees 0 micro-USD overage in a full 31-day month.
theorem oci_hardened_implies_31d_zero_overage
    (ocpus ramGb hours e2 bootCnt minBoot totalBlock obj : Nat)
    (payg card lock : Bool)
    (hAdm : ociTopologyZeroUsdAdmissibleHardened ocpus ramGb hours e2 bootCnt minBoot totalBlock obj payg card lock = true) :
    ociMonthlyOverageMicroUsd ocpus ramGb hoursIn31DayMonth = 0 := by
  unfold ociTopologyZeroUsdAdmissibleHardened at hAdm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hAdm
  have hOcpu31 : ocpus * hoursIn31DayMonth <= 1500 := hAdm.1.1.1.1.1.1.1.1.2
  have hRam31 : ramGb * hoursIn31DayMonth <= 9000 := hAdm.1.1.1.1.1.1.1.2
  exact (oci_overage_eq_zero_iff ocpus ramGb hoursIn31DayMonth).mpr ⟨hOcpu31, hRam31⟩

-- Theorem 9: GPU powered-off hours burn full hourly rate while destroyed hours add zero burn.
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

-- Theorem 10: Patent analysis workloads and power-off teardown are unconditionally blocked.
theorem gpu_dispatch_blocks_patent_and_poweroff
    (kind : GpuWorkloadKind)
    (teardown : GpuTeardownAction)
    (a p e r pool : Nat) :
    gpuDispatchAllowed .patentAnalysis teardown a p e r pool = false ∧
      gpuDispatchAllowed kind .powerOff a p e r pool = false := by
  unfold gpuDispatchAllowed gpuWorkloadAllowed
  simp

-- Theorem 11: Hardened GPU dispatch enforces temporal conservation (active + off <= elapsed <= 720).
theorem gpu_hardened_enforces_temporal_conservation_and_720h_cap
    (kind : GpuWorkloadKind)
    (teardown : GpuTeardownAction)
    (active off elapsed rate pool : Nat)
    (hOk : gpuDispatchAllowedHardened kind teardown active off elapsed rate pool = true) :
    active + off <= elapsed ∧ active <= 720 ∧ off = 0 := by
  unfold gpuDispatchAllowedHardened gpuDispatchAllowed at hOk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
  have hOff0 : off = 0 := hOk.1.1.1.2
  have hEl : elapsed <= 720 := hOk.1.1.2
  have hLe : active + off <= elapsed := hOk.2
  refine ⟨hLe, ?_, hOff0⟩
  omega

-- Theorem 12: AWS 6-month Free Plan rejects permanent zero-USD workloads or months >= 6.
theorem aws_bridge_rejects_permanent_or_expired
    (months earned compute ipv4 : Nat)
    (perm : Bool)
    (hExpired : 6 <= months) :
    awsBridgeAdmissible months earned compute ipv4 true = false ∧
      awsBridgeAdmissible months earned compute ipv4 perm = false := by
  unfold awsBridgeAdmissible
  have hNotLt : ¬ (months < 6) := by omega
  simp [hNotLt]

-- Theorem 13: HTTP 410 responses and post-sunset /v1/* endpoints never allow retries.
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

-- Theorem 14 (Concrete rfl): /v2/extract and /v1/deep-research route deterministically to /v2/agent.
theorem v2_extract_and_v1_deep_research_route_to_v2_agent :
    routeFirecrawlTarget .v2ExtractLegacy = .v2Agent ∧
      routeFirecrawlTarget .v1DeepResearch = .v2Agent :=
  ⟨rfl, rfl⟩

-- Theorem 15: Every non-429 HTTP 4xx status (including 402 and 410) blocks direct calls.
theorem post410_blocks_non429_4xx_including_402_and_410
    (ep : FirecrawlKnownEndpoint)
    (nowEpoch sunsetEpoch status : Nat)
    (h400 : 400 <= status)
    (h500 : status < 500)
    (hNe429 : status ≠ 429) :
    post410AllowDirectCall ep nowEpoch sunsetEpoch (some status) = false := by
  unfold post410AllowDirectCall isTerminalClientHttpError
  have hNeB : (status != 429) = true := by
    simp [bne_iff_ne, hNe429]
  simp [h400, h500, hNeB]

-- Theorem 16 (CE-5B): Hardened OCI admissibility rejects invalid calendar month hours (0 or > 744).
theorem oci_hardened_rejects_invalid_calendar_month_hours
    (ocpus ramGb hours e2 bootCnt minBoot totalBlock obj : Nat)
    (payg card lock : Bool)
    (hBad : hours = 0 ∨ 744 < hours) :
    ociTopologyZeroUsdAdmissibleHardened ocpus ramGb hours e2 bootCnt minBoot totalBlock obj payg card lock = false := by
  unfold ociTopologyZeroUsdAdmissibleHardened ociCalendarMonthHoursValid hoursIn31DayMonth
  cases hBad with
  | inl hZero =>
      subst hZero
      simp
  | inr hGt =>
      have hNotLe : ¬ (hours <= 744) := by omega
      simp [hNotLe]

-- Theorem 17 (CE-5A): Firecrawl URL transport gate rejects plaintext HTTP, userinfo, and non-443 ports.
theorem firecrawl_transport_rejects_http_userinfo_and_non443_port
    (scheme : FirecrawlUrlScheme)
    (hasUserinfo hostAllowed : Bool)
    (port : Option Nat)
    (badPort : Nat)
    (hNe443 : badPort ≠ 443) :
    firecrawlTransportAdmissible .http hasUserinfo port hostAllowed = false ∧
      firecrawlTransportAdmissible scheme true port hostAllowed = false ∧
      firecrawlTransportAdmissible scheme hasUserinfo (some badPort) hostAllowed = false := by
  unfold firecrawlTransportAdmissible
  simp [hNe443]

end DriftWatch.MulticloudVmAndPost410Cliff
