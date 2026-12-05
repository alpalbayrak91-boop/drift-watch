/-
  KONU-5-FIRSAT-KOTA-RADARI — CMRP-Guard, Atlassian Forge Pre-Dunning, Modal Model-API & OpenAlex Credit Soundness
  Pure Lean 4 Formalization (Init prelude only; zero imports, zero sorry, zero external axioms, zero ASCII-36).

  WHAT THIS FILE PROVES (Neyi Kanitlar):
  1. Exact rational equivalence of integer ceiling basis-point load (`ceilBps x q <= tau <-> 10000 * x <= q * tau` for all `q > 0`).
  2. Universal (`forall`) multi-resource zero-overage safety (`thm01`), single-invocation subrequest cliff rejection above `sMax`
     (e.g. Cloudflare Workers Free 50-subrequest cliff, `thm02`), componentwise consumption monotonicity (`thm03`), and
     EMSR-style nested reserve dominance & critical-class exclusivity (`thm04`, `thm04b`).
  3. Universal (`forall`) fail-closed circuit-breaking on HTTP 429/402/403/410 (`thm05`), Retry-After delta-s & epoch-ms clamping
     conservation & interior exactness (`thm06`, `thm06b`), idempotent ETag 304 zero-deduction (`thm07`), window reset full
     recovery (`thm08`), and two-phase `reserve -> commit/abort` additive quota conservation (`thm09`).
  4. Submodularity of the 3-resource symmetric polymatroid rank function and strict narrowing of effective admission thresholds
     above the coupling knee as bottleneck occupancy rises (`thm10a`..`thm10d`).
  5. Zero-card safety against Atlassian Forge monthly overage pre-dunning suspension and Modal 2026-09-01 Model-API direct card
     billing (`thm11`), plus strict credit dominance (`1 * k` vs `30 * k`, saving `29 * k` credits) of OpenAlex `group_by` +
     0-credit singleton `/works/W...` queries over naive `3 * k` `/works?search=` queries (`thm12`).

  WHAT THIS FILE DOES NOT PROVE (Neyi Kanitlamaz):
  - It does NOT prove stochastic arrival-process stationarity, empirical network latency distributions, or external provider
    uptime SLAs; it proves deterministic algebraic/combinatorial invariants of the admission-control and tariff state machine.
-/

namespace CMRPGuard

def BpsScale : Nat := 10000

structure ResourceVec where
  inv : Nat
  cpu : Nat
  sub : Nat
deriving Repr, DecidableEq

def zeroVec : ResourceVec :=
  { inv := 0, cpu := 0, sub := 0 }

def vecAdd (a b : ResourceVec) : ResourceVec :=
  { inv := a.inv + b.inv, cpu := a.cpu + b.cpu, sub := a.sub + b.sub }

def vecSub (a b : ResourceVec) : ResourceVec :=
  { inv := a.inv - b.inv, cpu := a.cpu - b.cpu, sub := a.sub - b.sub }

def vecLe (a b : ResourceVec) : Bool :=
  decide (a.inv <= b.inv) && decide (a.cpu <= b.cpu) && decide (a.sub <= b.sub)

structure QuotaConfig where
  qInv : Nat
  qCpu : Nat
  qSub : Nat
  sMax : Nat
  windowMs : Nat
deriving Repr, DecidableEq

def validConfig (cfg : QuotaConfig) : Bool :=
  decide (0 < cfg.qInv) && decide (0 < cfg.qCpu) && decide (0 < cfg.qSub) && decide (0 < cfg.windowMs)

structure ClassPolicy where
  tauBps : Nat
  deltaBps : Nat
deriving Repr, DecidableEq

inductive ReqClass where
  | critical : ReqClass
  | background : Nat -> Nat -> ReqClass
deriving Repr, DecidableEq

def policyOfClass (cls : ReqClass) : ClassPolicy :=
  match cls with
  | ReqClass.critical => { tauBps := 10000, deltaBps := 0 }
  | ReqClass.background tau delta =>
      { tauBps := min tau 10000, deltaBps := min delta (min tau 10000 / 2) }

structure GuardState where
  committed : ResourceVec
  reserved : ResourceVec
  tRem : Nat
  circuitClosed : Bool
  cooldownRemMs : Nat
deriving Repr, DecidableEq

def occupiedLoad (st : GuardState) : ResourceVec :=
  vecAdd st.committed st.reserved

def freeQuota (cfg : QuotaConfig) (st : GuardState) : ResourceVec :=
  { inv := cfg.qInv - (st.committed.inv + st.reserved.inv),
    cpu := cfg.qCpu - (st.committed.cpu + st.reserved.cpu),
    sub := cfg.qSub - (st.committed.sub + st.reserved.sub) }

def validState (cfg : QuotaConfig) (st : GuardState) : Prop :=
  st.committed.inv + st.reserved.inv <= cfg.qInv ∧
  st.committed.cpu + st.reserved.cpu <= cfg.qCpu ∧
  st.committed.sub + st.reserved.sub <= cfg.qSub

def ceilBps (used quota : Nat) : Nat :=
  (10000 * used + (quota - 1)) / quota

def max3 (a b c : Nat) : Nat :=
  max a (max b c)

def bottleneckBps (cfg : QuotaConfig) (st : GuardState) : Nat :=
  max3
    (ceilBps (st.committed.inv + st.reserved.inv) cfg.qInv)
    (ceilBps (st.committed.cpu + st.reserved.cpu) cfg.qCpu)
    (ceilBps (st.committed.sub + st.reserved.sub) cfg.qSub)

structure AxisMask where
  useInv : Bool
  useCpu : Bool
  useSub : Bool
deriving Repr, DecidableEq

def emptyMask : AxisMask :=
  { useInv := false, useCpu := false, useSub := false }

def maskCard (m : AxisMask) : Nat :=
  (if m.useInv then 1 else 0) + (if m.useCpu then 1 else 0) + (if m.useSub then 1 else 0)

def maskUnion (a b : AxisMask) : AxisMask :=
  { useInv := a.useInv || b.useInv, useCpu := a.useCpu || b.useCpu, useSub := a.useSub || b.useSub }

def maskInter (a b : AxisMask) : AxisMask :=
  { useInv := a.useInv && b.useInv, useCpu := a.useCpu && b.useCpu, useSub := a.useSub && b.useSub }

def maskSubset (a b : AxisMask) : Prop :=
  (a.useInv = true -> b.useInv = true) ∧
  (a.useCpu = true -> b.useCpu = true) ∧
  (a.useSub = true -> b.useSub = true)

def polymatroidRank (pol : ClassPolicy) (m : AxisMask) : Nat :=
  match maskCard m with
  | 0 => 0
  | 1 => pol.tauBps
  | 2 => 2 * pol.tauBps - pol.deltaBps
  | _ => 3 * pol.tauBps - 3 * pol.deltaBps

def effectiveThreshold (pol : ClassPolicy) (rhoMax : Nat) : Nat :=
  min pol.tauBps ((2 * pol.tauBps - pol.deltaBps) - rhoMax)

def inPolymatroid (pol : ClassPolicy) (rhoMax yInv yCpu ySub : Nat) : Bool :=
  decide (yInv <= effectiveThreshold pol rhoMax) &&
  decide (yCpu <= effectiveThreshold pol rhoMax) &&
  decide (ySub <= effectiveThreshold pol rhoMax) &&
  decide (yInv + yCpu <= 2 * pol.tauBps - pol.deltaBps) &&
  decide (yInv + ySub <= 2 * pol.tauBps - pol.deltaBps) &&
  decide (yCpu + ySub <= 2 * pol.tauBps - pol.deltaBps) &&
  decide (yInv + yCpu + ySub <= 3 * pol.tauBps - 3 * pol.deltaBps)

def checkAdmission (cfg : QuotaConfig) (pol : ClassPolicy) (st : GuardState) (req : ResourceVec) : Bool :=
  validConfig cfg &&
  st.circuitClosed &&
  decide (st.cooldownRemMs = 0) &&
  decide (0 < st.tRem) &&
  decide (req.sub <= cfg.sMax) &&
  decide (st.committed.inv + st.reserved.inv + req.inv <= cfg.qInv) &&
  decide (st.committed.cpu + st.reserved.cpu + req.cpu <= cfg.qCpu) &&
  decide (st.committed.sub + st.reserved.sub + req.sub <= cfg.qSub) &&
  inPolymatroid
    pol
    (bottleneckBps cfg st)
    (ceilBps (st.committed.inv + st.reserved.inv + req.inv) cfg.qInv)
    (ceilBps (st.committed.cpu + st.reserved.cpu + req.cpu) cfg.qCpu)
    (ceilBps (st.committed.sub + st.reserved.sub + req.sub) cfg.qSub)

def isFailClosedStatus (httpCode : Nat) : Bool :=
  decide (httpCode = 429) || decide (httpCode = 402) || decide (httpCode = 403) || decide (httpCode = 410)

def onHttpError (st : GuardState) (httpCode : Nat) (backoffMs : Nat) : GuardState :=
  if isFailClosedStatus httpCode then
    { st with circuitClosed := false, cooldownRemMs := max st.cooldownRemMs backoffMs }
  else
    st

inductive RetryAfterSpec where
  | deltaSeconds : Nat -> RetryAfterSpec
  | epochMs : Nat -> RetryAfterSpec
  | fallbackMs : Nat -> RetryAfterSpec
deriving Repr, DecidableEq

def clampMs (rawMs minMs maxMs : Nat) : Nat :=
  min maxMs (max minMs rawMs)

def parseRetryAfterMs (spec : RetryAfterSpec) (nowEpochMs minMs maxMs : Nat) : Nat :=
  match spec with
  | RetryAfterSpec.deltaSeconds sec => clampMs (sec * 1000) minMs maxMs
  | RetryAfterSpec.epochMs targetEpochMs => clampMs (targetEpochMs - nowEpochMs) minMs maxMs
  | RetryAfterSpec.fallbackMs defMs => clampMs defMs minMs maxMs

def reserveQuota (cfg : QuotaConfig) (pol : ClassPolicy) (st : GuardState) (hold : ResourceVec) : Bool × GuardState :=
  if checkAdmission cfg pol st hold then
    (true, { st with reserved := vecAdd st.reserved hold })
  else
    (false, st)

def abortReservation (st : GuardState) (hold : ResourceVec) : GuardState :=
  if vecLe hold st.reserved then
    { st with reserved := vecSub st.reserved hold }
  else
    st

def commitReservation (st : GuardState) (hold actual : ResourceVec) : GuardState :=
  if vecLe actual hold && vecLe hold st.reserved then
    { st with
      committed := vecAdd st.committed actual,
      reserved := vecSub st.reserved hold }
  else
    st

def applyDirectResponse (st : GuardState) (httpCode : Nat) (etagNotModified : Bool) (cost : ResourceVec) : GuardState :=
  if decide (httpCode = 304) && etagNotModified then
    st
  else
    { st with committed := vecAdd st.committed cost }

def settleHttpResponse (st : GuardState) (httpCode : Nat) (etagNotModified : Bool) (hold actual : ResourceVec) (backoffMs : Nat) : GuardState :=
  if decide (httpCode = 304) && etagNotModified then
    abortReservation st hold
  else if isFailClosedStatus httpCode then
    onHttpError (abortReservation st hold) httpCode backoffMs
  else
    commitReservation st hold actual

def resetWindow (cfg : QuotaConfig) (_st : GuardState) : GuardState :=
  { committed := zeroVec,
    reserved := zeroVec,
    tRem := cfg.windowMs,
    circuitClosed := true,
    cooldownRemMs := 0 }

def admitZeroCardCloudCall
    (usesForgeLlmOrContainer : Bool)
    (usesModalTokenModelApi : Bool)
    (hasAppRovoMetadata : Bool)
    (afterJan5Cutoff : Bool)
    (usedUnits reqUnits monthlyFreeAllowance : Nat) : Bool :=
  (!usesForgeLlmOrContainer) &&
  (!usesModalTokenModelApi) &&
  ((!afterJan5Cutoff) || hasAppRovoMetadata) &&
  decide (usedUnits + reqUnits <= monthlyFreeAllowance)

def openAlexNaiveSearchCredits (kPairs : Nat) : Nat :=
  30 * kPairs

def openAlexGroupBySingletonCredits (kPairs : Nat) : Nat :=
  1 * kPairs

theorem ceilBps_mono (x1 x2 q : Nat) (h : x1 <= x2) :
    ceilBps x1 q <= ceilBps x2 q := by
  unfold ceilBps
  apply Nat.div_le_div_right
  omega

theorem ceilBps_zero (q : Nat) (hq : 0 < q) :
    ceilBps 0 q = 0 := by
  unfold ceilBps
  have hlt : 10000 * 0 + (q - 1) < q := by omega
  exact Nat.div_eq_of_lt hlt

theorem ceilBps_le_exact_iff (x q tau : Nat) (hq : 0 < q) :
    ceilBps x q <= tau ↔ 10000 * x <= q * tau := by
  unfold ceilBps
  rw [Nat.div_le_iff_le_mul_add_pred hq]
  omega

theorem inPolymatroid_mono
    (p1 p2 : ClassPolicy) (rho1 rho2 x1 x2 y1 y2 z1 z2 : Nat)
    (hEff : effectiveThreshold p2 rho2 <= effectiveThreshold p1 rho1)
    (hCap2 : 2 * p2.tauBps - p2.deltaBps <= 2 * p1.tauBps - p1.deltaBps)
    (hCap3 : 3 * p2.tauBps - 3 * p2.deltaBps <= 3 * p1.tauBps - 3 * p1.deltaBps)
    (hx : x1 <= x2) (hy : y1 <= y2) (hz : z1 <= z2)
    (h : inPolymatroid p2 rho2 x2 y2 z2 = true) :
    inPolymatroid p1 rho1 x1 y1 z1 = true := by
  dsimp [inPolymatroid] at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  refine ⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩

theorem thm01_zero_overage_safety :
    ∀ (cfg : QuotaConfig) (pol : ClassPolicy) (st : GuardState) (req : ResourceVec),
      checkAdmission cfg pol st req = true ->
      st.committed.inv + st.reserved.inv + req.inv <= cfg.qInv ∧
      st.committed.cpu + st.reserved.cpu + req.cpu <= cfg.qCpu ∧
      st.committed.sub + st.reserved.sub + req.sub <= cfg.qSub ∧
      0 < cfg.qInv ∧ 0 < cfg.qCpu ∧ 0 < cfg.qSub ∧ 0 < st.tRem := by
  intro cfg pol st req h
  dsimp [checkAdmission, validConfig] at h
  simp only [Bool.and_eq_true] at h
  simp only [decide_eq_true_eq] at h
  omega

theorem thm02_subrequest_cliff_strict_reject :
    ∀ (cfg : QuotaConfig) (pol : ClassPolicy) (st : GuardState) (req : ResourceVec),
      cfg.sMax < req.sub ->
      checkAdmission cfg pol st req = false := by
  intro cfg pol st req hcliff
  cases h : checkAdmission cfg pol st req with
  | false => rfl
  | true =>
    dsimp [checkAdmission] at h
    simp only [Bool.and_eq_true] at h
    simp only [decide_eq_true_eq] at h
    omega

theorem thm03_consumption_monotonicity :
    ∀ (cfg : QuotaConfig) (pol : ClassPolicy) (st : GuardState) (c1 c2 : ResourceVec),
      c1.inv <= c2.inv ->
      c1.cpu <= c2.cpu ->
      c1.sub <= c2.sub ->
      checkAdmission cfg pol st c1 = false ->
      checkAdmission cfg pol st c2 = false := by
  intro cfg pol st c1 c2 hInv hCpu hSub hRej
  cases h2 : checkAdmission cfg pol st c2 with
  | false => rfl
  | true =>
    have h1 : checkAdmission cfg pol st c1 = true := by
      dsimp [checkAdmission] at h2 ⊢
      simp only [Bool.and_eq_true] at h2 ⊢
      simp only [decide_eq_true_eq] at h2 ⊢
      have mInv : ceilBps (st.committed.inv + st.reserved.inv + c1.inv) cfg.qInv <=
                  ceilBps (st.committed.inv + st.reserved.inv + c2.inv) cfg.qInv :=
        ceilBps_mono _ _ _ (by omega)
      have mCpu : ceilBps (st.committed.cpu + st.reserved.cpu + c1.cpu) cfg.qCpu <=
                  ceilBps (st.committed.cpu + st.reserved.cpu + c2.cpu) cfg.qCpu :=
        ceilBps_mono _ _ _ (by omega)
      have mSub : ceilBps (st.committed.sub + st.reserved.sub + c1.sub) cfg.qSub <=
                  ceilBps (st.committed.sub + st.reserved.sub + c2.sub) cfg.qSub :=
        ceilBps_mono _ _ _ (by omega)
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hc, hcl⟩, hcool⟩, htrem⟩, _⟩, _⟩, _⟩, _⟩, hpoly⟩ := h2
      refine ⟨⟨⟨⟨⟨⟨⟨⟨hc, hcl⟩, hcool⟩, htrem⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩, ?_⟩
      exact inPolymatroid_mono pol pol (bottleneckBps cfg st) (bottleneckBps cfg st)
        (ceilBps (st.committed.inv + st.reserved.inv + c1.inv) cfg.qInv)
        (ceilBps (st.committed.inv + st.reserved.inv + c2.inv) cfg.qInv)
        (ceilBps (st.committed.cpu + st.reserved.cpu + c1.cpu) cfg.qCpu)
        (ceilBps (st.committed.cpu + st.reserved.cpu + c2.cpu) cfg.qCpu)
        (ceilBps (st.committed.sub + st.reserved.sub + c1.sub) cfg.qSub)
        (ceilBps (st.committed.sub + st.reserved.sub + c2.sub) cfg.qSub)
        (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        mInv mCpu mSub hpoly
    rw [h1] at hRej
    contradiction

theorem thm04_emsr_nested_protection_dominance :
    ∀ (cfg : QuotaConfig) (pLow pHigh : ClassPolicy) (st : GuardState) (req : ResourceVec),
      pLow.tauBps <= pHigh.tauBps ->
      pHigh.deltaBps <= pLow.deltaBps ->
      2 * pLow.deltaBps <= pLow.tauBps ->
      checkAdmission cfg pLow st req = true ->
      checkAdmission cfg pHigh st req = true := by
  intro cfg pLow pHigh st req hTau hDelta hWell hLow
  cases pLow with
  | mk tauL deltaL =>
    cases pHigh with
    | mk tauH deltaH =>
      dsimp at hTau hDelta hWell
      dsimp [checkAdmission] at hLow ⊢
      simp only [Bool.and_eq_true] at hLow ⊢
      refine ⟨hLow.1, ?_⟩
      apply inPolymatroid_mono
        { tauBps := tauH, deltaBps := deltaH }
        { tauBps := tauL, deltaBps := deltaL }
        (bottleneckBps cfg st) (bottleneckBps cfg st)
        _ _ _ _ _ _
      · dsimp [effectiveThreshold]
        omega
      · dsimp
        omega
      · dsimp
        omega
      · exact Nat.le_refl _
      · exact Nat.le_refl _
      · exact Nat.le_refl _
      · exact hLow.2

theorem thm04b_emsr_critical_reserve_exclusivity :
    ∀ (cfg : QuotaConfig) (tauBg deltaBg : Nat) (st : GuardState) (req : ResourceVec),
      validConfig cfg = true ->
      st.circuitClosed = true ->
      st.cooldownRemMs = 0 ->
      0 < st.tRem ->
      req.sub <= cfg.sMax ->
      validState cfg st ->
      st.committed.inv + st.reserved.inv + req.inv <= cfg.qInv ->
      st.committed.cpu + st.reserved.cpu + req.cpu <= cfg.qCpu ->
      st.committed.sub + st.reserved.sub + req.sub <= cfg.qSub ->
      tauBg < ceilBps (st.committed.inv + st.reserved.inv + req.inv) cfg.qInv ->
      tauBg <= 10000 ->
      checkAdmission cfg (policyOfClass (ReqClass.background tauBg deltaBg)) st req = false ∧
      checkAdmission cfg (policyOfClass ReqClass.critical) st req = true := by
  intro cfg tauBg deltaBg st req hCfg hCirc hCool hTrem hCliff hVal hNInv hNCpu hNSub hBand hTauMax
  have hCfgCopy : validConfig cfg = true := hCfg
  dsimp [validConfig] at hCfg
  simp only [Bool.and_eq_true] at hCfg
  simp only [decide_eq_true_eq] at hCfg
  dsimp [validState] at hVal
  constructor
  · cases hBg : checkAdmission cfg (policyOfClass (ReqClass.background tauBg deltaBg)) st req with
    | false => rfl
    | true =>
      dsimp [checkAdmission, inPolymatroid, effectiveThreshold, policyOfClass] at hBg
      simp only [Bool.and_eq_true] at hBg
      have h1 : decide (ceilBps (st.committed.inv + st.reserved.inv + req.inv) cfg.qInv <=
                min (min tauBg 10000) (2 * min tauBg 10000 - min deltaBg (min tauBg 10000 / 2) - bottleneckBps cfg st)) = true :=
        hBg.2.1.1.1.1.1.1
      simp only [decide_eq_true_eq] at h1
      omega
  · dsimp [checkAdmission]
    simp only [Bool.and_eq_true]
    simp only [decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hCfgCopy, hCirc⟩, hCool⟩, hTrem⟩, hCliff⟩, hNInv⟩, hNCpu⟩, hNSub⟩, ?_⟩
    dsimp [inPolymatroid, effectiveThreshold, policyOfClass, bottleneckBps, max3]
    simp only [Bool.and_eq_true]
    simp only [decide_eq_true_eq]
    have hOccInv : ceilBps (st.committed.inv + st.reserved.inv) cfg.qInv <= 10000 := by
      rw [ceilBps_le_exact_iff _ _ _ hCfg.1.1.1]
      omega
    have hOccCpu : ceilBps (st.committed.cpu + st.reserved.cpu) cfg.qCpu <= 10000 := by
      rw [ceilBps_le_exact_iff _ _ _ hCfg.1.1.2]
      omega
    have hOccSub : ceilBps (st.committed.sub + st.reserved.sub) cfg.qSub <= 10000 := by
      rw [ceilBps_le_exact_iff _ _ _ hCfg.1.2]
      omega
    have hYInv : ceilBps (st.committed.inv + st.reserved.inv + req.inv) cfg.qInv <= 10000 := by
      rw [ceilBps_le_exact_iff _ _ _ hCfg.1.1.1]
      omega
    have hYCpu : ceilBps (st.committed.cpu + st.reserved.cpu + req.cpu) cfg.qCpu <= 10000 := by
      rw [ceilBps_le_exact_iff _ _ _ hCfg.1.1.2]
      omega
    have hYSub : ceilBps (st.committed.sub + st.reserved.sub + req.sub) cfg.qSub <= 10000 := by
      rw [ceilBps_le_exact_iff _ _ _ hCfg.1.2]
      omega
    refine ⟨⟨⟨⟨⟨⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩, decide_eq_true (by omega)⟩, by omega⟩, by omega⟩, by omega⟩, by omega⟩

theorem thm05_http_error_fail_closed :
    ∀ (cfg : QuotaConfig) (pol : ClassPolicy) (st : GuardState) (httpCode backoffMs : Nat) (req : ResourceVec),
      (httpCode = 429 ∨ httpCode = 402 ∨ httpCode = 403 ∨ httpCode = 410) ->
      checkAdmission cfg pol (onHttpError st httpCode backoffMs) req = false := by
  intro cfg pol st httpCode backoffMs req hErr
  have hFail : isFailClosedStatus httpCode = true := by
    dsimp [isFailClosedStatus]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  unfold onHttpError
  rw [hFail]
  simp [checkAdmission]

theorem thm06_retry_after_bounds_conservation :
    ∀ (spec : RetryAfterSpec) (nowEpochMs minMs maxMs : Nat),
      minMs <= maxMs ->
      minMs <= parseRetryAfterMs spec nowEpochMs minMs maxMs ∧
      parseRetryAfterMs spec nowEpochMs minMs maxMs <= maxMs := by
  intro spec nowEpochMs minMs maxMs hBounds
  cases spec with
  | deltaSeconds sec =>
    dsimp [parseRetryAfterMs, clampMs]
    omega
  | epochMs targetEpochMs =>
    dsimp [parseRetryAfterMs, clampMs]
    omega
  | fallbackMs defMs =>
    dsimp [parseRetryAfterMs, clampMs]
    omega

theorem thm06b_retry_after_interior_exactness :
    ∀ (sec targetEpochMs nowEpochMs minMs maxMs : Nat),
      minMs <= sec * 1000 -> sec * 1000 <= maxMs ->
      nowEpochMs + minMs <= targetEpochMs -> targetEpochMs <= nowEpochMs + maxMs ->
      parseRetryAfterMs (RetryAfterSpec.deltaSeconds sec) nowEpochMs minMs maxMs = sec * 1000 ∧
      parseRetryAfterMs (RetryAfterSpec.epochMs targetEpochMs) nowEpochMs minMs maxMs = targetEpochMs - nowEpochMs := by
  intro sec targetEpochMs nowEpochMs minMs maxMs hS1 hS2 hE1 hE2
  dsimp [parseRetryAfterMs, clampMs]
  omega

theorem thm07_etag_304_zero_deduction :
    ∀ (cfg : QuotaConfig) (pol : ClassPolicy) (st : GuardState) (hold actual : ResourceVec) (backoffMs : Nat),
      (applyDirectResponse st 304 true hold).committed = st.committed ∧
      (checkAdmission cfg pol st hold = true ->
        let stRes := (reserveQuota cfg pol st hold).2
        let stFin := settleHttpResponse stRes 304 true hold actual backoffMs
        stFin.committed = st.committed ∧ stFin.reserved = st.reserved) := by
  intro cfg pol st hold actual backoffMs
  constructor
  · dsimp [applyDirectResponse]
  · intro hAllow
    cases st with
    | mk comm res tRem circ cool =>
      cases res with
      | mk rInv rCpu rSub =>
        cases hold with
        | mk hInv hCpu hSub =>
          unfold reserveQuota
          rw [hAllow]
          dsimp [settleHttpResponse, abortReservation, vecLe, vecAdd, vecSub]
          have h1 : hInv <= rInv + hInv := by omega
          have h2 : hCpu <= rCpu + hCpu := by omega
          have h3 : hSub <= rSub + hSub := by omega
          simp only [decide_eq_true h1, decide_eq_true h2, decide_eq_true h3, Bool.and_self, ite_true]
          constructor
          · trivial
          · congr 1 <;> omega

theorem thm08_window_reset_full_recovery :
    ∀ (cfg : QuotaConfig) (st : GuardState),
      validConfig cfg = true ->
      let stReset := resetWindow cfg st
      freeQuota cfg stReset = { inv := cfg.qInv, cpu := cfg.qCpu, sub := cfg.qSub } ∧
      occupiedLoad stReset = zeroVec ∧
      bottleneckBps cfg stReset = 0 ∧
      stReset.tRem = cfg.windowMs ∧
      stReset.circuitClosed = true ∧
      stReset.cooldownRemMs = 0 := by
  intro cfg st hCfg
  dsimp [validConfig] at hCfg
  simp only [Bool.and_eq_true] at hCfg
  simp only [decide_eq_true_eq] at hCfg
  dsimp [resetWindow, freeQuota, occupiedLoad, bottleneckBps, max3, zeroVec, vecAdd]
  have zInv : ceilBps 0 cfg.qInv = 0 := ceilBps_zero cfg.qInv hCfg.1.1.1
  have zCpu : ceilBps 0 cfg.qCpu = 0 := ceilBps_zero cfg.qCpu hCfg.1.1.2
  have zSub : ceilBps 0 cfg.qSub = 0 := ceilBps_zero cfg.qSub hCfg.1.2
  rw [zInv, zCpu, zSub]
  refine ⟨?_, rfl, by omega, rfl, rfl, rfl⟩
  congr 1 <;> omega

theorem thm09_two_phase_reservation_conservation :
    ∀ (cfg : QuotaConfig) (pol : ClassPolicy) (st : GuardState) (hold actual : ResourceVec),
      validState cfg st ->
      actual.inv <= hold.inv -> actual.cpu <= hold.cpu -> actual.sub <= hold.sub ->
      checkAdmission cfg pol st hold = true ->
      let stRes := (reserveQuota cfg pol st hold).2
      let stAbort := abortReservation stRes hold
      let stCommit := commitReservation stRes hold actual
      (stRes.committed.inv + stRes.reserved.inv + (freeQuota cfg stRes).inv = cfg.qInv ∧
       stRes.committed.cpu + stRes.reserved.cpu + (freeQuota cfg stRes).cpu = cfg.qCpu ∧
       stRes.committed.sub + stRes.reserved.sub + (freeQuota cfg stRes).sub = cfg.qSub) ∧
      (stAbort = st) ∧
      (stCommit.committed.inv + stCommit.reserved.inv + (freeQuota cfg stCommit).inv = cfg.qInv ∧
       stCommit.committed.cpu + stCommit.reserved.cpu + (freeQuota cfg stCommit).cpu = cfg.qCpu ∧
       stCommit.committed.sub + stCommit.reserved.sub + (freeQuota cfg stCommit).sub = cfg.qSub ∧
       (freeQuota cfg stCommit).inv = (freeQuota cfg stRes).inv + (hold.inv - actual.inv) ∧
       (freeQuota cfg stCommit).cpu = (freeQuota cfg stRes).cpu + (hold.cpu - actual.cpu) ∧
       (freeQuota cfg stCommit).sub = (freeQuota cfg stRes).sub + (hold.sub - actual.sub)) := by
  intro cfg pol st hold actual hVal hAInv hACpu hASub hAdm
  have hSafe := thm01_zero_overage_safety cfg pol st hold hAdm
  cases cfg with
  | mk qInv qCpu qSub sMax winMs =>
    cases st with
    | mk comm res tRem circ cool =>
      cases comm with
      | mk uInv uCpu uSub =>
        cases res with
        | mk rInv rCpu rSub =>
          cases hold with
          | mk hInv hCpu hSub =>
            cases actual with
            | mk aInv aCpu aSub =>
              dsimp [validState] at hVal hSafe hAInv hACpu hASub
              unfold reserveQuota
              rw [hAdm]
              dsimp [abortReservation, commitReservation, freeQuota, vecLe, vecAdd, vecSub]
              have hH1 : hInv <= rInv + hInv := by omega
              have hH2 : hCpu <= rCpu + hCpu := by omega
              have h3 : hSub <= rSub + hSub := by omega
              simp only [
                decide_eq_true hAInv, decide_eq_true hACpu, decide_eq_true hASub,
                decide_eq_true hH1, decide_eq_true hH2, decide_eq_true h3,
                Bool.and_self, ite_true
              ]
              refine ⟨?_, ?_, ?_⟩
              · omega
              · congr 1
                congr 1 <;> omega
              · omega

theorem thm10a_polymatroid_submodularity :
    ∀ (pol : ClassPolicy) (a b : AxisMask),
      2 * pol.deltaBps <= pol.tauBps ->
      polymatroidRank pol emptyMask = 0 ∧
      (maskSubset a b -> polymatroidRank pol a <= polymatroidRank pol b) ∧
      polymatroidRank pol (maskUnion a b) + polymatroidRank pol (maskInter a b) <=
        polymatroidRank pol a + polymatroidRank pol b := by
  intro pol a b hWell
  cases a with
  | mk a1 a2 a3 =>
    cases b with
    | mk b1 b2 b3 =>
      cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;>
        dsimp [polymatroidRank, emptyMask, maskCard, maskUnion, maskInter, maskSubset] <;>
        simp <;> omega

theorem thm10b_bottleneck_narrows_threshold :
    ∀ (pol : ClassPolicy) (rho1 rho2 : Nat),
      rho1 <= rho2 ->
      effectiveThreshold pol rho2 <= effectiveThreshold pol rho1 := by
  intro pol rho1 rho2 hRho
  dsimp [effectiveThreshold]
  omega

theorem thm10c_bottleneck_strictly_narrows_above_knee :
    ∀ (pol : ClassPolicy) (rho1 rho2 : Nat),
      2 * pol.deltaBps <= pol.tauBps ->
      pol.tauBps - pol.deltaBps <= rho1 ->
      rho1 < rho2 ->
      rho1 < 2 * pol.tauBps - pol.deltaBps ->
      effectiveThreshold pol rho2 < effectiveThreshold pol rho1 := by
  intro pol rho1 rho2 hWell hKnee hLt hCap
  dsimp [effectiveThreshold]
  omega

theorem thm10d_rising_load_shrinks_admission :
    ∀ (cfg : QuotaConfig) (pol : ClassPolicy) (st1 st2 : GuardState) (req : ResourceVec),
      st1.committed.inv + st1.reserved.inv <= st2.committed.inv + st2.reserved.inv ->
      st1.committed.cpu + st1.reserved.cpu <= st2.committed.cpu + st2.reserved.cpu ->
      st1.committed.sub + st1.reserved.sub <= st2.committed.sub + st2.reserved.sub ->
      st1.circuitClosed = st2.circuitClosed ->
      st1.cooldownRemMs = st2.cooldownRemMs ->
      st2.tRem <= st1.tRem ->
      bottleneckBps cfg st1 <= bottleneckBps cfg st2 ∧
      effectiveThreshold pol (bottleneckBps cfg st2) <= effectiveThreshold pol (bottleneckBps cfg st1) ∧
      (checkAdmission cfg pol st2 req = true -> checkAdmission cfg pol st1 req = true) := by
  intro cfg pol st1 st2 req hOInv hOCpu hOSub hCirc hCool hTrem
  have bInv : ceilBps (st1.committed.inv + st1.reserved.inv) cfg.qInv <=
              ceilBps (st2.committed.inv + st2.reserved.inv) cfg.qInv :=
    ceilBps_mono _ _ _ hOInv
  have bCpu : ceilBps (st1.committed.cpu + st1.reserved.cpu) cfg.qCpu <=
              ceilBps (st2.committed.cpu + st2.reserved.cpu) cfg.qCpu :=
    ceilBps_mono _ _ _ hOCpu
  have bSub : ceilBps (st1.committed.sub + st1.reserved.sub) cfg.qSub <=
              ceilBps (st2.committed.sub + st2.reserved.sub) cfg.qSub :=
    ceilBps_mono _ _ _ hOSub
  have hBot : bottleneckBps cfg st1 <= bottleneckBps cfg st2 := by
    dsimp [bottleneckBps, max3]
    omega
  have hThr : effectiveThreshold pol (bottleneckBps cfg st2) <= effectiveThreshold pol (bottleneckBps cfg st1) :=
    thm10b_bottleneck_narrows_threshold pol _ _ hBot
  refine ⟨hBot, hThr, ?_⟩
  intro hAdm2
  dsimp [checkAdmission] at hAdm2 ⊢
  simp only [Bool.and_eq_true] at hAdm2 ⊢
  simp only [decide_eq_true_eq] at hAdm2 ⊢
  have nInv : ceilBps (st1.committed.inv + st1.reserved.inv + req.inv) cfg.qInv <=
              ceilBps (st2.committed.inv + st2.reserved.inv + req.inv) cfg.qInv :=
    ceilBps_mono _ _ _ (by omega)
  have nCpu : ceilBps (st1.committed.cpu + st1.reserved.cpu + req.cpu) cfg.qCpu <=
              ceilBps (st2.committed.cpu + st2.reserved.cpu + req.cpu) cfg.qCpu :=
    ceilBps_mono _ _ _ (by omega)
  have nSub : ceilBps (st1.committed.sub + st1.reserved.sub + req.sub) cfg.qSub <=
              ceilBps (st2.committed.sub + st2.reserved.sub + req.sub) cfg.qSub :=
    ceilBps_mono _ _ _ (by omega)
  rw [hCirc, hCool]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hAdm2.1.1.1.1.1.1.1.1, hAdm2.1.1.1.1.1.1.1.2⟩, hAdm2.1.1.1.1.1.1.2⟩, by omega⟩, hAdm2.1.1.1.1.2⟩, by omega⟩, by omega⟩, by omega⟩, ?_⟩
  exact inPolymatroid_mono pol pol (bottleneckBps cfg st1) (bottleneckBps cfg st2)
    (ceilBps (st1.committed.inv + st1.reserved.inv + req.inv) cfg.qInv)
    (ceilBps (st2.committed.inv + st2.reserved.inv + req.inv) cfg.qInv)
    (ceilBps (st1.committed.cpu + st1.reserved.cpu + req.cpu) cfg.qCpu)
    (ceilBps (st2.committed.cpu + st2.reserved.cpu + req.cpu) cfg.qCpu)
    (ceilBps (st1.committed.sub + st1.reserved.sub + req.sub) cfg.qSub)
    (ceilBps (st2.committed.sub + st2.reserved.sub + req.sub) cfg.qSub)
    hThr (Nat.le_refl _) (Nat.le_refl _)
    nInv nCpu nSub hAdm2.2

theorem thm11_forge_predunning_and_modal_zero_card_safety :
    ∀ (bForge bModal bRovo bJan5 : Bool) (u r a : Nat),
      admitZeroCardCloudCall bForge bModal bRovo bJan5 u r a = true ->
      bForge = false ∧ bModal = false ∧ (bJan5 = true -> bRovo = true) ∧ u + r <= a := by
  intro bForge bModal bRovo bJan5 u r a h
  cases bForge <;> cases bModal <;> cases bRovo <;> cases bJan5 <;>
    simp_all [admitZeroCardCloudCall]

theorem thm12_openalex_groupby_credit_dominance :
    ∀ (kPairs : Nat),
      0 < kPairs ->
      openAlexGroupBySingletonCredits kPairs < openAlexNaiveSearchCredits kPairs ∧
      openAlexNaiveSearchCredits kPairs - openAlexGroupBySingletonCredits kPairs = 29 * kPairs := by
  intro kPairs hk
  dsimp [openAlexGroupBySingletonCredits, openAlexNaiveSearchCredits]
  omega

end CMRPGuard

#print axioms CMRPGuard.ceilBps_le_exact_iff
#print axioms CMRPGuard.thm01_zero_overage_safety
#print axioms CMRPGuard.thm02_subrequest_cliff_strict_reject
#print axioms CMRPGuard.thm03_consumption_monotonicity
#print axioms CMRPGuard.thm04_emsr_nested_protection_dominance
#print axioms CMRPGuard.thm04b_emsr_critical_reserve_exclusivity
#print axioms CMRPGuard.thm05_http_error_fail_closed
#print axioms CMRPGuard.thm06_retry_after_bounds_conservation
#print axioms CMRPGuard.thm06b_retry_after_interior_exactness
#print axioms CMRPGuard.thm07_etag_304_zero_deduction
#print axioms CMRPGuard.thm08_window_reset_full_recovery
#print axioms CMRPGuard.thm09_two_phase_reservation_conservation
#print axioms CMRPGuard.thm10a_polymatroid_submodularity
#print axioms CMRPGuard.thm10b_bottleneck_narrows_threshold
#print axioms CMRPGuard.thm10c_bottleneck_strictly_narrows_above_knee
#print axioms CMRPGuard.thm10d_rising_load_shrinks_admission
#print axioms CMRPGuard.thm11_forge_predunning_and_modal_zero_card_safety
#print axioms CMRPGuard.thm12_openalex_groupby_credit_dominance
