/-
  DriftWatchQuotaResetIndexCliffSoundness.lean
  Formal arithmetic & state-transition soundness proofs for `quota_reset_and_index_cliff_guard.py`
  and `sadw_obs_quota_guard.py` (CX-9, CX-10, CX-11, TRT-940FE6FA, TRT-AED6AF03, TRT-6D10AC4F).

  SCOPE DECLARATION (WHAT THIS FILE PROVES vs WHAT IT DOES NOT PROVE):
  - PROVED (`--trust=0 -DwarningAsError=true`, core Lean 4 without external axioms, zero `sorry`,
    zero `decide`, zero `native_decide`):
    1. Exact arithmetic positivity & PDF-parser reduction for Firecrawl `/v2/scrape` credit billing
       (`Q01`, `Q02`), and Lock-80 (`800 < 1000`) daily index admission invariants (`Q03`, `Q04`).
    2. Exact escrow conservation (`billed + refund = escrow`) and `credit_limit_reached` full-refund
       & `partialSchemaValid` gating for `/v2/agent` (`Q05`, `Q06`, `Q07`).
    3. Structural induction proof that arbitrary sequences of `KOTA_SINIR_DOLU` and
       `MODEL_REDDI_SOHBET` transitions preserve `infra_deneme` and never trigger false
       `ELLE_INCELEME` dead-lettering, while `+90s` buffered reset scheduling strictly exceeds
       minute-truncated reset timestamps (`Q08`, `Q09`, `Q10`, `Q11`).
    4. Deterministic classification priority mapping any HTTP status (`403` Jina, `429` Linkup,
       `402` Exa) carrying a verified billing-exhaustion token to `PAYMENT_REQUIRED_402` (`Q12`).
  - NOT PROVED:
    - Does not prove external SaaS vendor uptime SLAs, network transport delivery, or third-party
      clock synchronization beyond the modeled `<= 59s` minute-truncation + `>= 60s` safety buffer.
-/

namespace DriftWatch.QuotaResetIndexCliff

/-- Firecrawl `/v2/scrape` credit formula:
    `effectiveUnits = pdfPages` when `isPdf && pdfParserOn` else `pages`;
    `perUnit = 1 + 4 * jsonAddons + (if zdr then 1 else 0) + (if pii then 4 else 0)`. -/
def scrapeCredits (pages pdfPages jsonAddons : Nat) (isPdf pdfParserOn zdr pii : Bool) : Nat :=
  let units := if isPdf && pdfParserOn then pdfPages else pages
  let perUnit := 1 + 4 * jsonAddons + (if zdr then 1 else 0) + (if pii then 4 else 0)
  units * perUnit

/-- Research/Gov zero-credit index gate with Lock-80 (`800` of `1000` `INDEX_DAILY_LIMIT`). -/
def researchIndexAllowed (dailyUsed : Nat) : Bool :=
  dailyUsed < 800

/-- `/v2/agent` settlement `(billed, refunded)` on `credit_limit_reached` vs `completed`. -/
def settleAgentEscrow (escrow used : Nat) (creditLimitReached : Bool) : Nat × Nat :=
  if creditLimitReached then
    (0, escrow)
  else if used ≤ escrow then
    (used, escrow - used)
  else
    (escrow, 0)

/-- Partial JSON ingestion predicate for `/v2/agent`. -/
def acceptAgentPartial (hasPartial partialSchemaValid : Bool) : Bool :=
  hasPartial && partialSchemaValid

/-- Worker task counter state `(infraDeneme, kotaBekleme, sohbetReddi, argonMode)`. -/
structure WorkerState where
  infraDeneme : Nat
  kotaBekleme : Nat
  sohbetReddi : Nat
  argonMode   : Bool
  deriving Repr, DecidableEq

inductive NonInfraEvent where
  | kotaSinirDolu
  | modelReddiSohbet
  deriving Repr, DecidableEq

def stepNonInfra (s : WorkerState) (ev : NonInfraEvent) : WorkerState :=
  match ev with
  | .kotaSinirDolu =>
      { s with kotaBekleme := s.kotaBekleme + 1 }
  | .modelReddiSohbet =>
      let nextSohbet := s.sohbetReddi + 1
      { s with sohbetReddi := nextSohbet, argonMode := (2 ≤ nextSohbet) || s.argonMode }

def runNonInfraTrace : WorkerState → List NonInfraEvent → WorkerState
  | s, [] => s
  | s, ev :: rest => runNonInfraTrace (stepNonInfra s ev) rest

inductive UpstreamClass where
  | paymentRequired402
  | rateLimit429
  | otherHttp
  deriving Repr, DecidableEq

/-- CX-11 classifier priority: billing-exhaustion token takes precedence over status `403`/`429`. -/
def classifyWithBillingToken (httpStatus : Nat) (hasBillingToken : Bool) : UpstreamClass :=
  if httpStatus == 402 || httpStatus == 432 || httpStatus == 433 || hasBillingToken then
    .paymentRequired402
  else if httpStatus == 429 || httpStatus == 434 then
    .rateLimit429
  else
    .otherHttp

/-- Q01 (CX-9): `/v2/scrape` on any URL (including academic URLs) with `pages >= 1` and `pdfPages >= 1`
    always bills at least `1` credit (never `0`). -/
theorem Q01_scrape_academic_url_strictly_positive_credits
    (pages pdfPages jsonAddons : Nat) (isPdf pdfParserOn zdr pii : Bool)
    (hp : 1 ≤ pages) (hpdf : 1 ≤ pdfPages) :
    1 ≤ scrapeCredits pages pdfPages jsonAddons isPdf pdfParserOn zdr pii := by
  unfold scrapeCredits
  have hpu : 0 < 1 + 4 * jsonAddons + (if zdr then 1 else 0) + (if pii then 4 else 0) := by
    cases zdr <;> cases pii <;> omega
  have hu : 0 < (if isPdf && pdfParserOn then pdfPages else pages) := by
    cases isPdf <;> cases pdfParserOn <;> simp <;> omega
  exact Nat.mul_pos hu hpu

/-- Q02 (CX-9): For any multi-page PDF (`pdfPages >= 2`) with `pages = 1`, setting `parsers = []`
    (`pdfParserOn = false`) strictly saves at least `pdfPages - 1 >= 1` credits. -/
theorem Q02_pdf_parsers_empty_strictly_saves_credits
    (pdfPages jsonAddons : Nat) (zdr pii : Bool) (hpdf : 2 ≤ pdfPages) :
    scrapeCredits 1 pdfPages jsonAddons true false zdr pii + (pdfPages - 1) ≤
      scrapeCredits 1 pdfPages jsonAddons true true zdr pii := by
  dsimp [scrapeCredits]
  have hpu : 1 ≤ (1 + 4 * jsonAddons + if zdr = true then 1 else 0) + if pii = true then 4 else 0 := by
    cases zdr <;> cases pii <;> omega
  have hsplit : pdfPages = 1 + (pdfPages - 1) := by omega
  have hmul : (pdfPages - 1) * 1 ≤ (pdfPages - 1) * ((1 + 4 * jsonAddons + if zdr = true then 1 else 0) + if pii = true then 4 else 0) :=
    Nat.mul_le_mul_left (pdfPages - 1) hpu
  have hexp : pdfPages * ((1 + 4 * jsonAddons + if zdr = true then 1 else 0) + if pii = true then 4 else 0) =
      1 * ((1 + 4 * jsonAddons + if zdr = true then 1 else 0) + if pii = true then 4 else 0) +
      (pdfPages - 1) * ((1 + 4 * jsonAddons + if zdr = true then 1 else 0) + if pii = true then 4 else 0) := by
    conv => lhs; rw [hsplit]
    rw [Nat.add_mul]
  omega

/-- Q03 (CX-9): When `dailyUsed < 800`, Lock-80 Research/Gov Index admission succeeds and stays
    strictly below the `1000` `INDEX_DAILY_LIMIT` ceiling (`dailyUsed + 1 <= 800 < 1000`). -/
theorem Q03_research_index_zero_credit_below_lock80
    (dailyUsed : Nat) (h : dailyUsed < 800) :
    researchIndexAllowed dailyUsed = true ∧ dailyUsed + 1 ≤ 800 ∧ dailyUsed + 1 < 1000 := by
  unfold researchIndexAllowed
  refine ⟨by simp [h], by omega, by omega⟩

/-- Q04 (CX-9): At or above the `800` Lock-80 cap, Research/Gov Index calls are blocked before
    triggering upstream HTTP 429 `INDEX_DAILY_LIMIT` (`1000`). -/
theorem Q04_research_index_blocks_at_lock80
    (dailyUsed : Nat) (h : 800 ≤ dailyUsed) :
    researchIndexAllowed dailyUsed = false := by
  unfold researchIndexAllowed
  have hnot : ¬ (dailyUsed < 800) := by omega
  simp [hnot]

/-- Q05 (CX-10): When `/v2/agent` stops with `credit_limit_reached = true`, `billed = 0` and
    `100%` of `escrow` is refunded (`billed + refunded = escrow`). -/
theorem Q05_agent_credit_limit_reached_full_escrow_refund
    (escrow used : Nat) :
    settleAgentEscrow escrow used true = (0, escrow) ∧
      (settleAgentEscrow escrow used true).1 + (settleAgentEscrow escrow used true).2 = escrow := by
  unfold settleAgentEscrow
  simp

/-- Q06 (CX-10): On completed `/v2/agent` runs (`creditLimitReached = false`), escrow is conserved
    (`billed + refunded = escrow`) and `billed <= escrow` for all `used : Nat`. -/
theorem Q06_agent_completed_escrow_conservation_and_cap
    (escrow used : Nat) :
    (settleAgentEscrow escrow used false).1 + (settleAgentEscrow escrow used false).2 = escrow ∧
      (settleAgentEscrow escrow used false).1 ≤ escrow := by
  unfold settleAgentEscrow
  by_cases h : used ≤ escrow <;> simp [h] <;> omega

/-- Q07 (CX-10): `/v2/agent` partial payload is accepted iff both `hasPartial` and
    `partialSchemaValid` hold. -/
theorem Q07_agent_partial_accepted_iff_schema_valid
    (hasPartial partialSchemaValid : Bool) :
    acceptAgentPartial hasPartial partialSchemaValid = true ↔
      (hasPartial = true ∧ partialSchemaValid = true) := by
  unfold acceptAgentPartial
  cases hasPartial <;> cases partialSchemaValid <;> simp

/-- Q08 (TRT-AED6AF03): Every single non-infra event (`kotaSinirDolu` or `modelReddiSohbet`)
    strictly preserves `infraDeneme`. -/
theorem Q08_non_infra_step_preserves_infra_counter
    (s : WorkerState) (ev : NonInfraEvent) :
    (stepNonInfra s ev).infraDeneme = s.infraDeneme := by
  cases ev <;> rfl

/-- Q09 (TRT-AED6AF03): By induction over any arbitrary trace `evs : List NonInfraEvent`, if a task
    starts below `maxInfra` (`s.infraDeneme < maxInfra`), no sequence of quota deferrals or chat
    mode refusals can ever push it into `maxInfra <= infraDeneme` (`ELLE_INCELEME`). -/
theorem Q09_iterated_quota_burst_never_triggers_manual_review
    (s : WorkerState) (evs : List NonInfraEvent) (maxInfra : Nat)
    (hinit : s.infraDeneme < maxInfra) :
    (runNonInfraTrace s evs).infraDeneme < maxInfra := by
  induction evs generalizing s with
  | nil => exact hinit
  | cons ev rest ih =>
    unfold runNonInfraTrace
    apply ih
    rw [Q08_non_infra_step_preserves_infra_counter]
    exact hinit

/-- Q10 (TRT-6D10AC4F): Two consecutive `modelReddiSohbet` events deterministically activate
    `argonMode = true` while leaving `infraDeneme` unchanged. -/
theorem Q10_two_sohbet_refusals_activate_argon_without_infra_bump
    (s : WorkerState) :
    let s2 := stepNonInfra (stepNonInfra s .modelReddiSohbet) .modelReddiSohbet
    s2.argonMode = true ∧ s2.infraDeneme = s.infraDeneme := by
  have h2 : 2 ≤ s.sohbetReddi + 1 + 1 := by omega
  simp [stepNonInfra, h2]

/-- Q11 (TRT-940FE6FA): When `HH:MM UTC` truncates seconds within `[0, 59]` (`actualReset <= minuteFloor + 59`),
    any safety buffer `buf >= 60` (e.g., `buf = 90`) guarantees `minuteFloor + buf > actualReset`,
    preventing premature pre-reset wakeups. -/
theorem Q11_minute_floor_plus_90s_buffer_strictly_after_actual_reset
    (minuteFloor actualReset buf : Nat)
    (htrunc : actualReset ≤ minuteFloor + 59)
    (hbuf : 60 ≤ buf) :
    actualReset < minuteFloor + buf := by
  omega

/-- Q12 (CX-11): Any upstream HTTP status (`403` Jina `AUTHZ_INSUFFICIENT_BALANCE`, `429` Linkup
    `INSUFFICIENT_FUNDS`, `402` Exa `NO_MORE_CREDITS`) carrying a verified billing token maps
    deterministically to `.paymentRequired402` rather than `.rateLimit429`. -/
theorem Q12_cx11_non402_billing_exhaustion_quarantines_arm
    (httpStatus : Nat) :
    classifyWithBillingToken httpStatus true = .paymentRequired402 := by
  unfold classifyWithBillingToken
  simp

#print axioms Q01_scrape_academic_url_strictly_positive_credits
#print axioms Q02_pdf_parsers_empty_strictly_saves_credits
#print axioms Q03_research_index_zero_credit_below_lock80
#print axioms Q04_research_index_blocks_at_lock80
#print axioms Q05_agent_credit_limit_reached_full_escrow_refund
#print axioms Q06_agent_completed_escrow_conservation_and_cap
#print axioms Q07_agent_partial_accepted_iff_schema_valid
#print axioms Q08_non_infra_step_preserves_infra_counter
#print axioms Q09_iterated_quota_burst_never_triggers_manual_review
#print axioms Q10_two_sohbet_refusals_activate_argon_without_infra_bump
#print axioms Q11_minute_floor_plus_90s_buffer_strictly_after_actual_reset
#print axioms Q12_cx11_non402_billing_exhaustion_quarantines_arm

end DriftWatch.QuotaResetIndexCliff
