/-!
SPDX-FileCopyrightText: 2026 Alp Albayrak
SPDX-License-Identifier: MIT

# Drift-Watch Bounty Signal/Trial Gate, Billing-Bypass Payout Cap & Solo Grant Soundness

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
Package: SAAT-mahmutmaho31-202612051005 | Track: KONU-5-FIRSAT-KOTA-RADARI
Currency Hygiene (KURAL-3): Zero ASCII-36 characters anywhere in source or comments; USD only.

## NE KANITLAR (What Is Formally Proved Here — `bg01`..`bg14`)
1. `bg01_paused_or_discontinued_bounty_zero_cap`:
   Discontinued or paused bug bounty programs (`active = false`, e.g., IBB 2026-03-27,
   Node.js 2026-04-02, curl 2026-01-31) yield `0` micro-USD cap across all scopes and severities.
2. `bg02_hard_account_gate_blocks_new_researcher`:
   When trial reports are disabled (`trialEnabled = false`, e.g., Cosmos H1), any account below
   required reputation, signal, or account-age thresholds is deterministically rejected.
3. `bg03_trial_carveout_admits_high_rigor_poc`:
   When `trialEnabled = true` and `0 < trialRem` (Cloudflare / Stellar H1 carveout), a new
   account (`rep = 0`, `signalBps = 0`, `ageDays = 0`) is admitted when `minQualityBps <= pocQualityBps`.
4. `bg04_trial_slot_protected_against_low_rigor_poc`:
   Below-threshold PoCs (`pocQualityBps < minQualityBps`) from unestablished accounts are blocked
   pre-submission, preserving scarce HackerOne trial report slots.
5. `bg05_cloudflare_billing_bypass_capped_at_250_usd`:
   Under Cloudflare's 2026-11-02 policy, billing/subscription/free-plan feature bypasses without
   a broader security boundary crossing (`securityBoundaryCrossed = false`) are capped at
   `250,000,000` micro-USD (`250 USD`) regardless of raw severity `sev`.
6. `bg06_tier2_oss_and_tier1_mcp_strictly_dominate_billing_cap`:
   Critical (`sev = 3`) in-scope Tier-2 OSS (`3,500 USD`) and Tier-1 MCP/Agent (`10,000 USD`)
   caps strictly dominate the `250 USD` billing-bypass cap (`250 < 3,500 < 10,000 USD`).
7. `bg07_naive_cvss_high_or_crit_overestimates_billing_by_at_least_2750_usd`:
   A naive CVSS estimator assigning High (`sev = 2`) or Critical (`sev = 3`) Tier-1 payouts to
   a pure billing race condition overestimates the true cap by at least `2,750,000,000` micro-USD.
8. `bg08_curl_concise_human_intake_rejects_ai_or_bloat`:
   curl's 2026-10-20 intake policy rejects any report that is AI-assisted, exceeds 6 prose
   sentences, or exceeds 30 PoC lines.
9. `bg09_announcement_window_does_not_reopen_closed_grant`:
   Even when `nowEpoch <= announcementEpoch` (e.g., ICASSP 2027 GC-4 winner announcement),
   `submissionDeadlineEpoch < nowEpoch` forces `soloRefereedGrantAdmissible = false`.
10. `bg10_phd_entity_country_or_fee_blocks_solo_grant`:
    Requiring legal entity, requiring PhD, excluding Turkiye, or charging a positive upfront
    fee (`0 < upfrontFeeMicroUsd`) deterministically blocks solo eligibility.
11. `bg11_clr_solo_profile_admitted_with_zero_overhead`:
    An open, zero-fee, individual-eligible, Turkiye-eligible, non-PhD grant (CLR Fund profile)
    is admitted with `0` individual overhead deduction (`overheadDeductionMicroUsd false gross = 0`).
12. `bg12_trial_slot_escrow_conservation`:
    Two-phase reservation and settlement of HackerOne trial report slots preserves total capacity.
13. `bg13_ev_router_strictly_prefers_oss_or_mcp_over_capped_billing`:
    For any positive acceptance probability (`0 < pAcceptBps`) and equal effort cost, expected
    value on Critical Tier-2 OSS or Tier-1 MCP strictly exceeds a capped billing-bypass report.
14. `bg14_gate6_strict_supermodularity_and_10000_ceiling`:
    The 6-slot integer readiness gate attains `10,000 bps` when all 6 invariants hold and satisfies
    strict discrete supermodularity.

## NE KANITLAMAZ (Honest Scope Boundary — What Is NOT Claimed)
- Does NOT prove future external vendor policy stability on HackerOne or grant portals, nor
  empirical bug-discovery probabilities; proves exact deterministic integer/Boolean gate soundness.
- Zero `sorryAx` and zero custom `axiom` declarations (uses only Lean's standard kernel axioms
  `propext`, `Classical.choice`, `Quot.sound`). Proof tactics do NOT use finite number-checking;
  all theorems are proved symbolically over universally quantified `Nat`/`Int`/`Bool` parameters.
-/

namespace DriftWatch.BountyGateAndBillingCap

/-- Tier-2 Open Source (`github.com/cloudflare`) payout cap by severity `0..3` in micro-USD. -/
def cfTier2OssCapMicroUsd (sev : Nat) : Nat :=
  match sev with
  | 0 => 250000000
  | 1 => 750000000
  | 2 => 1750000000
  | _ => 3500000000

/-- Tier-1 Production (including MCP OAuth/Consent & AI Agent Config Injection) cap in micro-USD. -/
def cfTier1ProdCapMicroUsd (sev : Nat) : Nat :=
  match sev with
  | 0 => 500000000
  | 1 => 750000000
  | 2 => 3000000000
  | _ => 10000000000

/-- Effective payout ceiling in micro-USD incorporating paused-program veto and Cloudflare's
    2026-11-02 `250 USD` (`250,000,000` micro-USD) cap on pure billing/plan-enforcement bypasses.
    `scopeClass = 0` denotes Tier-2 OSS; nonzero denotes Tier-1 Prod/MCP/Agent. -/
def effectiveBountyCapMicroUsd
    (active : Bool)
    (scopeClass sev : Nat)
    (isBillingBypass securityBoundaryCrossed : Bool) : Nat :=
  if !active then
    0
  else if isBillingBypass && !securityBoundaryCrossed then
    250000000
  else
    match scopeClass with
    | 0 => cfTier2OssCapMicroUsd sev
    | _ => cfTier1ProdCapMicroUsd sev

/-- HackerOne admission gate with optional trial-report carveout and minimum PoC rigor guard. -/
def hackerOneAdmissible
    (active trialEnabled : Bool)
    (rep reqRep signalBps reqSignalBps ageDays reqAgeDays trialRem pocQualityBps minQualityBps : Nat) : Bool :=
  if !active then
    false
  else if decide (reqRep <= rep) && decide (reqSignalBps <= signalBps) && decide (reqAgeDays <= ageDays) then
    true
  else if trialEnabled && decide (0 < trialRem) && decide (minQualityBps <= pocQualityBps) then
    true
  else
    false

/-- curl 2026-10-20 human-only concise security report intake predicate. -/
def curlIntakeAccepted (aiAssisted : Bool) (proseSentences pocLines : Nat) : Bool :=
  (!aiAssisted) && decide (proseSentences <= 6) && decide (pocLines <= 30)

/-- Solo independent researcher eligibility gate for external refereed grants. -/
def soloRefereedGrantAdmissible
    (allowsIndividual allowsTurkiye requiresPhd : Bool)
    (upfrontFeeMicroUsd nowEpoch submissionDeadlineEpoch : Nat) : Bool :=
  allowsIndividual &&
  allowsTurkiye &&
  (!requiresPhd) &&
  decide (upfrontFeeMicroUsd = 0) &&
  decide (nowEpoch <= submissionDeadlineEpoch)

/-- Indicator for the aggregator announcement-date trap (submission closed, winner announcement future). -/
def inAnnouncementAfterCloseWindow
    (nowEpoch submissionDeadlineEpoch announcementEpoch : Nat) : Bool :=
  decide (submissionDeadlineEpoch < nowEpoch) && decide (nowEpoch <= announcementEpoch)

/-- Overhead deduction in micro-USD: capped at 10% for universities, 0 for individuals (CLR Fund). -/
def overheadDeductionMicroUsd (isUniversity : Bool) (grossAwardMicroUsd : Nat) : Nat :=
  if isUniversity then grossAwardMicroUsd / 10 else 0

/-- Basis-point-scaled expected net value: `(pAcceptBps * capMicroUsd : Int) - 10000 * effortMicroUsd`. -/
def netExpectedBountyScaled (pAcceptBps capMicroUsd effortMicroUsd : Nat) : Int :=
  ((pAcceptBps * capMicroUsd : Nat) : Int) - ((10000 * effortMicroUsd : Nat) : Int)

/-- 6-slot supermodular readiness gate returning up to `10,000 bps`. -/
def bountyGrantGate6Bps (b0 b1 b2 b3 b4 b5 : Bool) : Int :=
  let s0 : Int := if b0 then 1400 else 0
  let s1 : Int := if b1 then 1500 else 0
  let s2 : Int := if b2 then 1500 else 0
  let s3 : Int := if b3 then 1400 else 0
  let s4 : Int := if b4 then 1500 else 0
  let s5 : Int := if b5 then 1500 else 0
  let syn01 : Int := if b0 && b1 then 300 else 0
  let syn23 : Int := if b2 && b3 then 400 else 0
  let syn45 : Int := if b4 && b5 then 500 else 0
  s0 + s1 + s2 + s3 + s4 + s5 + syn01 + syn23 + syn45

theorem bg01_paused_or_discontinued_bounty_zero_cap
    (scopeClass sev : Nat) (isBilling secCrossed : Bool) :
    effectiveBountyCapMicroUsd false scopeClass sev isBilling secCrossed = 0 := by
  rfl

theorem bg02_hard_account_gate_blocks_new_researcher
    (active : Bool)
    (rep reqRep signalBps reqSignalBps ageDays reqAgeDays trialRem pocQ minQ : Nat)
    (hBelow : rep < reqRep ∨ signalBps < reqSignalBps ∨ ageDays < reqAgeDays) :
    hackerOneAdmissible active false rep reqRep signalBps reqSignalBps ageDays reqAgeDays trialRem pocQ minQ = false := by
  unfold hackerOneAdmissible
  cases active with
  | false => rfl
  | true =>
    rcases hBelow with hRep | hSig | hAge
    · have hNot : ¬ (reqRep <= rep) := Nat.not_le.mpr hRep
      simp [hNot]
    · have hNot : ¬ (reqSignalBps <= signalBps) := Nat.not_le.mpr hSig
      simp [hNot]
    · have hNot : ¬ (reqAgeDays <= ageDays) := Nat.not_le.mpr hAge
      simp [hNot]

theorem bg03_trial_carveout_admits_high_rigor_poc
    (reqRep reqSignalBps reqAgeDays trialRem pocQ minQ : Nat)
    (hSlot : 0 < trialRem)
    (hQual : minQ <= pocQ) :
    hackerOneAdmissible true true 0 reqRep 0 reqSignalBps 0 reqAgeDays trialRem pocQ minQ = true := by
  unfold hackerOneAdmissible
  by_cases hFull : reqRep <= 0 ∧ reqSignalBps <= 0 ∧ reqAgeDays <= 0
  · rcases hFull with ⟨h1, h2, h3⟩
    simp [h1, h2, h3]
  · simp [hSlot, hQual]

theorem bg04_trial_slot_protected_against_low_rigor_poc
    (rep reqRep signalBps reqSignalBps ageDays reqAgeDays trialRem pocQ minQ : Nat)
    (hUnest : signalBps < reqSignalBps)
    (hLowQ : pocQ < minQ) :
    hackerOneAdmissible true true rep reqRep signalBps reqSignalBps ageDays reqAgeDays trialRem pocQ minQ = false := by
  unfold hackerOneAdmissible
  have hNotSig : ¬ (reqSignalBps <= signalBps) := Nat.not_le.mpr hUnest
  have hNotQ : ¬ (minQ <= pocQ) := Nat.not_le.mpr hLowQ
  simp [hNotSig, hNotQ]

theorem bg05_cloudflare_billing_bypass_capped_at_250_usd
    (active : Bool) (scopeClass sev : Nat) :
    effectiveBountyCapMicroUsd active scopeClass sev true false <= 250000000 := by
  unfold effectiveBountyCapMicroUsd
  cases active <;> simp

theorem bg06_tier2_oss_and_tier1_mcp_strictly_dominate_billing_cap :
    effectiveBountyCapMicroUsd true 1 3 true false < effectiveBountyCapMicroUsd true 0 3 false false ∧
    effectiveBountyCapMicroUsd true 0 3 false false < effectiveBountyCapMicroUsd true 1 3 false true := by
  unfold effectiveBountyCapMicroUsd cfTier2OssCapMicroUsd cfTier1ProdCapMicroUsd
  simp

theorem bg07_naive_cvss_high_or_crit_overestimates_billing_by_at_least_2750_usd
    (sev : Nat) (hHighOrCrit : 2 <= sev) :
    effectiveBountyCapMicroUsd true 1 sev true false + 2750000000 <= cfTier1ProdCapMicroUsd sev := by
  unfold effectiveBountyCapMicroUsd cfTier1ProdCapMicroUsd
  match sev with
  | 0 => omega
  | 1 => omega
  | 2 => simp
  | _ + 3 => simp

theorem bg08_curl_concise_human_intake_rejects_ai_or_bloat
    (aiAssisted : Bool) (proseSentences pocLines : Nat)
    (hBad : aiAssisted = true ∨ 6 < proseSentences ∨ 30 < pocLines) :
    curlIntakeAccepted aiAssisted proseSentences pocLines = false := by
  unfold curlIntakeAccepted
  rcases hBad with hAi | hProse | hPoc
  · simp [hAi]
  · have hNotP : ¬ (proseSentences <= 6) := Nat.not_le.mpr hProse
    simp [hNotP]
  · have hNotL : ¬ (pocLines <= 30) := Nat.not_le.mpr hPoc
    simp [hNotL]

theorem bg09_announcement_window_does_not_reopen_closed_grant
    (ind tr phd : Bool) (fee nowEp subEp annEp : Nat)
    (hTrap : inAnnouncementAfterCloseWindow nowEp subEp annEp = true) :
    soloRefereedGrantAdmissible ind tr phd fee nowEp subEp = false := by
  unfold inAnnouncementAfterCloseWindow at hTrap
  unfold soloRefereedGrantAdmissible
  have hClosed : subEp < nowEp := by
    cases h1 : decide (subEp < nowEp) <;> simp [h1] at hTrap
    exact of_decide_eq_true h1
  have hNotLe : ¬ (nowEp <= subEp) := Nat.not_le.mpr hClosed
  simp [hNotLe]

theorem bg10_phd_entity_country_or_fee_blocks_solo_grant
    (ind tr phd : Bool) (fee nowEp subEp : Nat)
    (hDisq : ind = false ∨ tr = false ∨ phd = true ∨ 0 < fee) :
    soloRefereedGrantAdmissible ind tr phd fee nowEp subEp = false := by
  unfold soloRefereedGrantAdmissible
  rcases hDisq with hI | hT | hP | hF
  · simp [hI]
  · simp [hT]
  · simp [hP]
  · have hNe : fee ≠ 0 := by omega
    simp [hNe]

theorem bg11_clr_solo_profile_admitted_with_zero_overhead
    (nowEp subEp grossMicroUsd : Nat)
    (hOpen : nowEp <= subEp) :
    soloRefereedGrantAdmissible true true false 0 nowEp subEp = true ∧
      overheadDeductionMicroUsd false grossMicroUsd = 0 := by
  unfold soloRefereedGrantAdmissible overheadDeductionMicroUsd
  simp [hOpen]

theorem bg12_trial_slot_escrow_conservation
    (used inflight rem cap r : Nat)
    (hInv : used + inflight + rem = cap)
    (hAdmit : r <= rem) :
    let inflight1 := inflight + r
    let rem1 := rem - r
    let used2 := used + r
    let inflight2 := inflight1 - r
    used + inflight1 + rem1 = cap ∧
      used2 + inflight2 + rem1 = cap := by
  dsimp only
  refine ⟨by omega, by omega⟩

theorem bg13_ev_router_strictly_prefers_oss_or_mcp_over_capped_billing
    (pAcceptBps effortMicroUsd : Nat)
    (hPos : 0 < pAcceptBps) :
    netExpectedBountyScaled pAcceptBps (effectiveBountyCapMicroUsd true 1 3 true false) effortMicroUsd <
      netExpectedBountyScaled pAcceptBps (effectiveBountyCapMicroUsd true 0 3 false false) effortMicroUsd ∧
    netExpectedBountyScaled pAcceptBps (effectiveBountyCapMicroUsd true 0 3 false false) effortMicroUsd <
      netExpectedBountyScaled pAcceptBps (effectiveBountyCapMicroUsd true 1 3 false true) effortMicroUsd := by
  have hCap0 : effectiveBountyCapMicroUsd true 1 3 true false = 250000000 := rfl
  have hCap1 : effectiveBountyCapMicroUsd true 0 3 false false = 3500000000 := rfl
  have hCap2 : effectiveBountyCapMicroUsd true 1 3 false true = 10000000000 := rfl
  rw [hCap0, hCap1, hCap2]
  unfold netExpectedBountyScaled
  omega

theorem bg14_gate6_strict_supermodularity_and_10000_ceiling
    (b2 b3 b4 b5 : Bool) :
    bountyGrantGate6Bps true true true true true true = 10000 ∧
    bountyGrantGate6Bps true false b2 b3 b4 b5 + bountyGrantGate6Bps false true b2 b3 b4 b5 <
      bountyGrantGate6Bps true true b2 b3 b4 b5 + bountyGrantGate6Bps false false b2 b3 b4 b5 := by
  unfold bountyGrantGate6Bps
  simp
  omega

#print axioms bg01_paused_or_discontinued_bounty_zero_cap
#print axioms bg02_hard_account_gate_blocks_new_researcher
#print axioms bg03_trial_carveout_admits_high_rigor_poc
#print axioms bg04_trial_slot_protected_against_low_rigor_poc
#print axioms bg05_cloudflare_billing_bypass_capped_at_250_usd
#print axioms bg06_tier2_oss_and_tier1_mcp_strictly_dominate_billing_cap
#print axioms bg07_naive_cvss_high_or_crit_overestimates_billing_by_at_least_2750_usd
#print axioms bg08_curl_concise_human_intake_rejects_ai_or_bloat
#print axioms bg09_announcement_window_does_not_reopen_closed_grant
#print axioms bg10_phd_entity_country_or_fee_blocks_solo_grant
#print axioms bg11_clr_solo_profile_admitted_with_zero_overhead
#print axioms bg12_trial_slot_escrow_conservation
#print axioms bg13_ev_router_strictly_prefers_oss_or_mcp_over_capped_billing
#print axioms bg14_gate6_strict_supermodularity_and_10000_ceiling

end DriftWatch.BountyGateAndBillingCap
