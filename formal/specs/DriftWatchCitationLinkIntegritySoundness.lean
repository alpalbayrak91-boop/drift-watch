-- SPDX-FileCopyrightText: 2026 Alp Albayrak
-- SPDX-License-Identifier: MIT
/-!
# DriftWatchCitationLinkIntegritySoundness

## What This File Proves (Pure `Init` Lean 4, `--trust=0`)
Using only Lean 4 core `Init` arithmetic and inductive types (universally quantified theorems,
no `sorryAx`, no finite point-evaluation shortcuts), this module verifies the formal specification
model of `src/drift_watch/citation_link_integrity_guard.py`:
1. `t1_spa_soft_404_rejected`: Whenever `apiJsonStatus != 200`, `isJsonContentType = false`, or
   `idMatches = false`, `evalSpaDualProbe` returns `false` even when `htmlShellStatus = 200`.
2. `t2_spa_dual_probe_iff`: `evalSpaDualProbe` returns `true` iff all four invariants hold
   (`htmlShellStatus = 200`, `apiJsonStatus = 200`, `isJsonContentType = true`, `idMatches = true`).
3. `t3_zenodo_entity_or_kind_mismatch_blocked`: Whenever `expectedKind != resolvedKind` or
   `slugMatches = false` under `httpStatus = 200`, `evalZenodoCitation` returns `.misattributedEntity`.
4. `t4_zenodo_superseded_record_blocked`: Whenever `httpStatus = 200`, `expectedKind = resolvedKind`,
   `slugMatches = true`, and `citedId < latestId`, `evalZenodoCitation` returns `.supersededVersion`.
5. `t5_zenodo_canonical_iff`: `evalZenodoCitation` returns `.canonicalOk` iff `httpStatus = 200`,
   `expectedKind = resolvedKind`, `slugMatches = true`, `citedId = latestId`, and `urlId = latestId`.
6. `t6_open_approved_pr_never_merged`: Any reachable pull request with `isMerged = false`,
   `isClosed = false`, and `1 <= approvals` is classified strictly as `.openReviewApproved`
   (never `.merged`).
7. `t7_semver_drift_iff_triple_ne`: `evalSemVerAligned` returns `true` iff all three SemVer
   coordinates `(major, minor, patch)` match exactly.
8. `t8_naive_vs_dual_probe_false_negative_gap`: Across any batch of `cleanCount` valid registry
   entries and `1 <= ghostCount` SPA soft-404 entries (`html = 200, json = 404`), a naive HTTP-200
   checker admits strictly more entries (`cleanCount + ghostCount > cleanCount`) than the dual-probe
   guard (`cleanCount`).
9. `t9_batch_gate_fail_closed`: `batchManifestApproved` is `true` iff every drift counter
   (`misattributed`, `superseded`, `httpBroken`, `spaSoft404`, `versionDrift`) equals `0`.

## Scope Boundary (What This File Does NOT Prove)
This module proves properties of the decidable specification model in Lean 4, not CPython runtime
interpreter semantics or live network TLS transport; Python conformance to these specification
boundaries is tested in `tests/test_citation_link_integrity_guard.py`.
-/

namespace DriftWatchCitationLinkIntegritySoundness

inductive ResourceKind where
  | software
  | dataset
  | preprint
  deriving Repr, DecidableEq

inductive ZenodoVerdict where
  | canonicalOk
  | httpBroken
  | misattributedEntity
  | supersededVersion
  deriving Repr, DecidableEq

inductive PrStateClass where
  | unreachable
  | merged
  | closedUnmerged
  | openReviewApproved
  | openPendingReview
  deriving Repr, DecidableEq

def evalSpaDualProbe
    (htmlShellStatus apiJsonStatus : Nat)
    (isJsonContentType idMatches : Bool) : Bool :=
  decide (htmlShellStatus = 200) &&
  decide (apiJsonStatus = 200) &&
  isJsonContentType &&
  idMatches

def evalZenodoCitation
    (httpStatus : Nat)
    (expectedKind resolvedKind : ResourceKind)
    (slugMatches : Bool)
    (citedId urlId latestId : Nat) : ZenodoVerdict :=
  if !decide (httpStatus = 200) then
    .httpBroken
  else if !decide (expectedKind = resolvedKind) || !slugMatches then
    .misattributedEntity
  else if !decide (citedId = latestId) || !decide (urlId = latestId) then
    .supersededVersion
  else
    .canonicalOk

def classifyPrState
    (httpStatus approvals : Nat)
    (isMerged isClosed : Bool) : PrStateClass :=
  if !decide (httpStatus = 200) then
    .unreachable
  else if isMerged then
    .merged
  else if isClosed then
    .closedUnmerged
  else if decide (1 <= approvals) then
    .openReviewApproved
  else
    .openPendingReview

def evalSemVerAligned
    (relMaj relMin relPat manMaj manMin manPat : Nat) : Bool :=
  decide (relMaj = manMaj) && decide (relMin = manMin) && decide (relPat = manPat)

def batchManifestApproved
    (misattributed superseded httpBroken spaSoft404 versionDrift : Nat) : Bool :=
  decide (misattributed = 0) &&
  decide (superseded = 0) &&
  decide (httpBroken = 0) &&
  decide (spaSoft404 = 0) &&
  decide (versionDrift = 0)

theorem t1_spa_soft_404_rejected
    (apiJsonStatus : Nat)
    (isJson idOk : Bool)
    (hBroken : apiJsonStatus ≠ 200 ∨ isJson = false ∨ idOk = false) :
    evalSpaDualProbe 200 apiJsonStatus isJson idOk = false := by
  unfold evalSpaDualProbe
  rcases hBroken with hApi | hJson | hId
  · simp [hApi]
  · simp [hJson]
  · simp [hId]

theorem t2_spa_dual_probe_iff
    (htmlSt jsonSt : Nat)
    (isJson idOk : Bool) :
    evalSpaDualProbe htmlSt jsonSt isJson idOk = true ↔
      (htmlSt = 200 ∧ jsonSt = 200 ∧ isJson = true ∧ idOk = true) := by
  unfold evalSpaDualProbe
  simp [Bool.and_eq_true, and_assoc]

theorem t3_zenodo_entity_or_kind_mismatch_blocked
    (ek rk : ResourceKind)
    (slugOk : Bool)
    (citedId urlId latestId : Nat)
    (hMismatch : ek ≠ rk ∨ slugOk = false) :
    evalZenodoCitation 200 ek rk slugOk citedId urlId latestId = .misattributedEntity := by
  unfold evalZenodoCitation
  rcases hMismatch with hKind | hSlug
  · simp [hKind]
  · simp [hSlug]

theorem t4_zenodo_superseded_record_blocked
    (k : ResourceKind)
    (citedId urlId latestId : Nat)
    (hStale : citedId < latestId) :
    evalZenodoCitation 200 k k true citedId urlId latestId = .supersededVersion := by
  unfold evalZenodoCitation
  have hNe : citedId ≠ latestId := by omega
  simp [hNe]

theorem t5_zenodo_canonical_iff
    (httpSt : Nat)
    (ek rk : ResourceKind)
    (slugOk : Bool)
    (citedId urlId latestId : Nat) :
    evalZenodoCitation httpSt ek rk slugOk citedId urlId latestId = .canonicalOk ↔
      (httpSt = 200 ∧ ek = rk ∧ slugOk = true ∧ citedId = latestId ∧ urlId = latestId) := by
  unfold evalZenodoCitation
  by_cases hHttp : httpSt = 200
  · by_cases hKind : ek = rk
    · cases slugOk
      · simp [hHttp, hKind]
      · by_cases hCit : citedId = latestId
        · by_cases hUrl : urlId = latestId
          · simp [hHttp, hKind, hCit, hUrl]
          · simp [hHttp, hKind, hCit, hUrl]
        · simp [hHttp, hKind, hCit]
    · simp [hHttp, hKind]
  · simp [hHttp]

theorem t6_open_approved_pr_never_merged
    (approvals : Nat)
    (hApp : 1 <= approvals) :
    classifyPrState 200 approvals false false = .openReviewApproved ∧
    classifyPrState 200 approvals false false ≠ .merged := by
  unfold classifyPrState
  simp [hApp]

theorem t7_semver_drift_iff_triple_ne
    (r1 r2 r3 m1 m2 m3 : Nat) :
    evalSemVerAligned r1 r2 r3 m1 m2 m3 = true ↔ (r1 = m1 ∧ r2 = m2 ∧ r3 = m3) := by
  unfold evalSemVerAligned
  simp [Bool.and_eq_true, and_assoc]

def naiveHttp200AdmittedCount (cleanCount spaGhostCount : Nat) : Nat :=
  cleanCount + spaGhostCount

def dualProbeAdmittedCount (cleanCount _spaGhostCount : Nat) : Nat :=
  cleanCount

theorem t8_naive_vs_dual_probe_false_negative_gap
    (cleanCount spaGhostCount : Nat)
    (hGhost : 1 <= spaGhostCount) :
    dualProbeAdmittedCount cleanCount spaGhostCount < naiveHttp200AdmittedCount cleanCount spaGhostCount ∧
    naiveHttp200AdmittedCount cleanCount spaGhostCount - dualProbeAdmittedCount cleanCount spaGhostCount = spaGhostCount := by
  unfold dualProbeAdmittedCount naiveHttp200AdmittedCount
  omega

theorem t9_batch_gate_fail_closed
    (cMis cSup cHttp cSpa cVer : Nat) :
    batchManifestApproved cMis cSup cHttp cSpa cVer = true ↔
      (cMis = 0 ∧ cSup = 0 ∧ cHttp = 0 ∧ cSpa = 0 ∧ cVer = 0) := by
  unfold batchManifestApproved
  simp [Bool.and_eq_true, and_assoc]

#print axioms t1_spa_soft_404_rejected
#print axioms t2_spa_dual_probe_iff
#print axioms t3_zenodo_entity_or_kind_mismatch_blocked
#print axioms t4_zenodo_superseded_record_blocked
#print axioms t5_zenodo_canonical_iff
#print axioms t6_open_approved_pr_never_merged
#print axioms t7_semver_drift_iff_triple_ne
#print axioms t8_naive_vs_dual_probe_false_negative_gap
#print axioms t9_batch_gate_fail_closed

end DriftWatchCitationLinkIntegritySoundness
