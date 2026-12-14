/-
SPDX-License-Identifier: Apache-2.0
Module: DriftWatchCardlessSearchParetoRouterSoundness.lean

Scope Statement (Honest Verification Boundary):
Pure-Init Lean 4 formal verification (--trust=0 -DwarningAsError=true, zero Mathlib
dependencies) for the integer arithmetic and boolean state-machine core of
`drift_watch.cardless_search_pareto_router`:

1. Universal proofs (forall-quantified over Nat via omega and simp):
   - Exa Lock-80 budget bound (`s * 4 <= 8000 -> s <= 2000`) and dynamic result-count
     monotonicity (`n1 <= n2 -> exaUnitMillis base n1 <= exaUnitMillis base n2`).
   - Tavily shared-pool trade-off (`s + (e + 4) / 5 <= 800 -> s <= 800 /\ e <= 4000 /\ 5 * s + e <= 4000`).
   - Firecrawl v2 shared-pool trade-off (`2 * s + e <= 800 -> s <= 400 /\ e <= 800`).
   - Universal Pareto impossibility of simultaneous max search and any extract:
     any Lock-80 feasible allocation reaching 3,200 monthly searches forces 0 extract URLs,
     and any Lock-80 feasible allocation reaching 4,800 extract URLs caps searches at 2,000.
   - Universal global optimality of comparative-advantage allocation at 2,600 searches:
     for any `sT + sF = 600` (`sT <= 800`, `sF <= 400`), total extract URLs `(800 - sT) * 5 + (800 - 2 * sF) <= 3000`,
     strictly dominating the legacy 50/50 split `(sT = 400, sF = 200)` yielding 2,400 by +600 URLs/mo.
   - Exact per-operation credit cost guard (`rem < cost -> canSpendCredits rem cost = false`).
   - CE-8327-3 remediation: `canRouteAgentV2` enforces `minCr >= 1 /\ res >= minCr`, so once
     the daily free slot cap is reached (`dUsed >= dCap`), zero remaining credits (`rem = 0`)
     can NEVER route an agent run (even if caller passes `res = 0` or `minCr = 0`).
   - Firecrawl /v2/agent 2-RPM cap enforcement (`rUsed >= 2 -> canRouteAgentV2 ... = false`).
   - Batch extract burst RPM guard (`rpmUsed + batchReqs > rpmCap -> canDispatchBurst = false`).

2. Concrete boundary sanity checks (explicitly proved by `decide`):
   - Simultaneous `(2000, 800, 4000, 400, 800)` claim is infeasible (`false`).
   - Comparative-advantage `(2000, 200, 3000, 400, 0)` is feasible (`true`) and attains 3,000 extracts.

3. Not proved in Lean (covered in Python unittest under `-O`):
   - Percent-decoding, URL host/userinfo/port-443 parsing, JSON canonicalization, and SHA-256 hashing.
-/

namespace DriftWatch.CardlessSearchParetoRouter

def exaLock80Millis : Nat := 8000
def tavilyLock80Credits : Nat := 800
def firecrawlLock80Credits : Nat := 800

def exaUnitMillis (baseMillis numResults : Nat) : Nat :=
  baseMillis + (numResults - 10)

def tavilyExtractCredits (urls : Nat) : Nat :=
  if urls = 0 then 0 else (urls + 4) / 5

def isParetoFeasibleLock80 (sExa sTav eTav sFc eFc : Nat) : Bool :=
  decide (sExa * 4 <= exaLock80Millis) &&
  decide (sTav + tavilyExtractCredits eTav <= tavilyLock80Credits) &&
  decide (2 * sFc + eFc <= firecrawlLock80Credits)

def canSpendCredits (rem cost : Nat) : Bool :=
  decide (cost > 0) && decide (rem >= cost)

def canRouteAgentV2 (dUsed dCap rem res minCr rUsed rCap : Nat) : Bool :=
  decide (minCr >= 1) &&
  decide (res >= minCr) &&
  decide (rUsed < rCap) &&
  (decide (dUsed < dCap) || decide (rem >= res))

def canDispatchBurst (rpmUsed batchReqs rpmCap : Nat) : Bool :=
  decide (batchReqs > 0) && decide (rpmUsed + batchReqs <= rpmCap)

-- 1. Universal Exa Lock-80 bound and dynamic result-count monotonicity
theorem exa_lock80_search_bound (s : Nat) (h : s * 4 <= exaLock80Millis) : s <= 2000 := by
  unfold exaLock80Millis at h
  omega

theorem exa_dynamic_cost_monotone (base n1 n2 : Nat) (h : n1 <= n2) :
    exaUnitMillis base n1 <= exaUnitMillis base n2 := by
  unfold exaUnitMillis
  omega

-- 2. Universal Tavily shared-pool trade-off
theorem tavily_shared_pool_tradeoff (s e : Nat)
    (h : s + tavilyExtractCredits e <= tavilyLock80Credits) :
    s <= 800 /\ e <= 4000 /\ 5 * s + e <= 4000 := by
  unfold tavilyExtractCredits tavilyLock80Credits at h
  split at h
  · subst_vars
    omega
  · omega

-- 3. Universal Firecrawl v2 shared-pool trade-off
theorem firecrawl_shared_pool_tradeoff (s e : Nat)
    (h : 2 * s + e <= firecrawlLock80Credits) :
    s <= 400 /\ e <= 800 := by
  unfold firecrawlLock80Credits at h
  omega

-- 4. Universal Pareto impossibility: hitting 3,200 searches forces 0 extract URLs
theorem max_searches_forces_zero_extracts (sExa sTav eTav sFc eFc : Nat)
    (hFeas : isParetoFeasibleLock80 sExa sTav eTav sFc eFc = true)
    (hSearch : sExa + sTav + sFc = 3200) :
    eTav + eFc = 0 := by
  unfold isParetoFeasibleLock80 exaLock80Millis tavilyLock80Credits firecrawlLock80Credits at hFeas
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hFeas
  rcases hFeas with ⟨⟨hExa, hTav⟩, hFc⟩
  unfold tavilyExtractCredits at hTav
  split at hTav
  · omega
  · omega

-- 5. Universal Pareto impossibility: hitting 4,800 extract URLs caps searches at 2,000
theorem max_extracts_caps_searches_2000 (sExa sTav eTav sFc eFc : Nat)
    (hFeas : isParetoFeasibleLock80 sExa sTav eTav sFc eFc = true)
    (hExt : eTav + eFc = 4800) :
    sExa + sTav + sFc <= 2000 := by
  unfold isParetoFeasibleLock80 exaLock80Millis tavilyLock80Credits firecrawlLock80Credits at hFeas
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hFeas
  rcases hFeas with ⟨⟨hExa, hTav⟩, hFc⟩
  unfold tavilyExtractCredits at hTav
  split at hTav
  · omega
  · omega

-- 6. Universal global optimality of comparative-advantage split at 2,600 searches
theorem comparative_advantage_optimal_2600 (sTav sFc : Nat)
    (hSum : sTav + sFc = 600) (hFcCap : sFc <= 400) :
    (800 - sTav) * 5 + (800 - 2 * sFc) <= 3000 := by
  omega

-- 7. Universal exact credit cost guard (CE-2)
theorem exact_credit_cost_guard_sound (rem cost : Nat) (hShort : rem < cost) :
    canSpendCredits rem cost = false := by
  unfold canSpendCredits
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right
  omega

-- 8. Universal CE-8327-3 remediation: zero credits never escape once daily cap reached
theorem firecrawl_agent_v2_blocks_zero_credit_escape
    (dUsed dCap res minCr rUsed rCap : Nat) (hDaily : dUsed >= dCap) :
    canRouteAgentV2 dUsed dCap 0 res minCr rUsed rCap = false := by
  unfold canRouteAgentV2
  by_cases hMin : minCr >= 1
  · by_cases hRes : res >= minCr
    · simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      right
      constructor <;> omega
    · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      left; left; right; exact hRes
  · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    left; left; left; exact hMin

-- 9. Universal Firecrawl /v2/agent 2-RPM cap enforcement (CE-3 & CE-4)
theorem firecrawl_agent_v2_enforces_2rpm_cap
    (dUsed dCap rem res minCr rUsed : Nat) (hRpm : rUsed >= 2) :
    canRouteAgentV2 dUsed dCap rem res minCr rUsed 2 = false := by
  unfold canRouteAgentV2
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  left; right
  omega

-- 10. Universal batch extract burst RPM guard (CE-8327-6)
theorem batch_extract_burst_rpm_guard_sound (rpmUsed batchReqs rpmCap : Nat)
    (hBurst : rpmUsed + batchReqs > rpmCap) :
    canDispatchBurst rpmUsed batchReqs rpmCap = false := by
  unfold canDispatchBurst
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right
  omega

-- Concrete boundary sanity checks (explicitly via decide)
theorem simultaneous_3200_4800_concrete_false :
    isParetoFeasibleLock80 2000 800 4000 400 800 = false := by
  decide

theorem comparative_2600_concrete_feasible :
    isParetoFeasibleLock80 2000 200 3000 400 0 = true := by
  decide

end DriftWatch.CardlessSearchParetoRouter
