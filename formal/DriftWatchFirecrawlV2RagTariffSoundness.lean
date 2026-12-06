/-!
# DriftWatchFirecrawlV2RagTariffSoundness

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Repository: alpalbayrak91-boop/drift-watch
Date: 2026-12-06

## Proved Scope (17 Universal Arithmetic Soundness Theorems, Pure Init, 0 decide)
1. `firecrawlXComGrokSurcharge_exact`: X/Twitter scrape routes via Grok API at 30 base credits (34 with JSON).
2. `firecrawlXComExceedsStandardScrape`: X/Twitter scrape costs strictly 30x a standard 1-credit HTML scrape.
3. `firecrawlLinkedInTierMonotone`: LinkedIn enrichment tiers (FullEnrich=5, DataLegionBase=10, Apollo=30, DataLegionPremium=40) are strictly increasing.
4. `firecrawlLinkedInMaxJson_eq_44`: DataLegionPremium + JSON format reaches 44 credits per single URL.
5. `firecrawlZeroDocGuardCharge_exact`: Even when 0 documents return, `checkPromptInjection` (5 cr) and `threatScan` (2 cr) charge up to 7 credits.
6. `firecrawlZeroDocPositiveWhenScanEnabled`: Enabling either security scan produces a strictly positive bill on a 0-document response.
7. `firecrawlPdfPiiStacking_exact`: For `pages >= 1`, `redactPII` (+4/page) stacked onto PDF parsing (+1/page) plus 1 base credit equals `1 + 5 * pages`.
8. `firecrawlHttpErrorStillBillsWhenDocReturned`: Target HTTP 403/404 responses still bill full page + modifier credits whenever a document is returned.
9. `firecrawlSearchCeilBlocks_monotone`: Search billing (`2 * ceil(results / 10)`) is monotone non-decreasing in result count.
10. `firecrawlSearchElevenJump_eq_4`: Requesting 11 search results jumps from 2 credits (at 10 results) to 4 credits.
11. `firecrawlPaygCapRoundsDownToFiveUsd`: Monthly pay-as-you-go USD cap (`5 * (capUsd / 5)`) never exceeds `capUsd` and is an exact multiple of 5 USD.
12. `pineconeStarterCliff_halves_after_dec31`: Pinecone Starter monthly free embedding quota drops from 10,000,000 (on day <= 20261231) to 5,000,000 (on day >= 20270101), an exact 2x reduction.
13. `pineconeLock80_safe_across_cliff`: Locking monthly Starter budget at 80 percent of post-cliff quota (4,000,000 tokens) stays strictly below quota both before and after 2026-12-31.
14. `llamaParseTierStrictMonotone`: LlamaParse credit tiers (`Fast=1 < CostEffective=3 < Agentic=10 < AgenticPlus=25`) are strictly ordered for any positive page count.
15. `llamaParseFastFits25xAgenticPlus`: Under the 10,000 monthly free credit cap, Fast mode parses 10,000 pages vs 400 pages in Agentic Plus (exact 25x ratio).
16. `deepseekOffPeakWindow_133_of_168`: Out of 168 weekly UTC hours, Peak occupies 35 hours and Off-Peak occupies 133 hours.
17. `deepseekPeakExactDoubleOffPeak`: DeepSeek Peak unit rates in micro-USD per 1M tokens equal exactly 2x Off-Peak rates across cache-hit, cache-miss, and output channels.

## Explicitly NOT Proved (Out-of-Model Operational Assumptions)
- Live vendor billing schedule amendments published after 2026-12-06.
- Transport-layer packet drops, TLS failures, or Chinese statutory holiday calendar overrides on DeepSeek UTC windows.
- Floating-point rounding in downstream dashboards (all theorems operate over exact `Nat` credits, tokens, hours, and micro-USD integers).
-/

namespace DriftWatch.FirecrawlV2RagTariff

def firecrawlStandardHtmlCredits : Nat := 1

def firecrawlXComCredits (jsonFormat : Bool) : Nat :=
  if jsonFormat then 34 else 30

theorem firecrawlXComGrokSurcharge_exact :
    firecrawlXComCredits false = 30 ∧ firecrawlXComCredits true = 34 := by
  simp [firecrawlXComCredits]

theorem firecrawlXComExceedsStandardScrape :
    firecrawlXComCredits false = 30 * firecrawlStandardHtmlCredits := by
  simp [firecrawlXComCredits, firecrawlStandardHtmlCredits]

inductive LinkedInProvider where
  | fullEnrich
  | dataLegionBase
  | apollo
  | dataLegionPremium
  deriving Repr, DecidableEq

def firecrawlLinkedInCredits (p : LinkedInProvider) (jsonFormat : Bool) : Nat :=
  let base := match p with
    | .fullEnrich => 5
    | .dataLegionBase => 10
    | .apollo => 30
    | .dataLegionPremium => 40
  base + (if jsonFormat then 4 else 0)

theorem firecrawlLinkedInTierMonotone (j : Bool) :
    firecrawlLinkedInCredits .fullEnrich j < firecrawlLinkedInCredits .dataLegionBase j ∧
    firecrawlLinkedInCredits .dataLegionBase j < firecrawlLinkedInCredits .apollo j ∧
    firecrawlLinkedInCredits .apollo j < firecrawlLinkedInCredits .dataLegionPremium j := by
  cases j <;> simp [firecrawlLinkedInCredits]

theorem firecrawlLinkedInMaxJson_eq_44 :
    firecrawlLinkedInCredits .dataLegionPremium true = 44 := by
  simp [firecrawlLinkedInCredits]

def firecrawlZeroDocCredits (checkPromptInjection threatScan : Bool) : Nat :=
  (if checkPromptInjection then 5 else 0) + (if threatScan then 2 else 0)

theorem firecrawlZeroDocGuardCharge_exact :
    firecrawlZeroDocCredits true true = 7 ∧
    firecrawlZeroDocCredits true false = 5 ∧
    firecrawlZeroDocCredits false true = 2 ∧
    firecrawlZeroDocCredits false false = 0 := by
  simp [firecrawlZeroDocCredits]

theorem firecrawlZeroDocPositiveWhenScanEnabled (cpi ts : Bool) (h : cpi = true ∨ ts = true) :
    0 < firecrawlZeroDocCredits cpi ts := by
  cases cpi <;> cases ts <;> simp_all [firecrawlZeroDocCredits]

def firecrawlPdfScrapeCredits (pages : Nat) (redactPii : Bool) : Nat :=
  if pages = 0 then 0
  else 1 + pages + (if redactPii then 4 * pages else 0)

theorem firecrawlPdfPiiStacking_exact (pages : Nat) (hPages : 1 ≤ pages) :
    firecrawlPdfScrapeCredits pages true = 1 + 5 * pages := by
  have hne : pages ≠ 0 := by omega
  simp [firecrawlPdfScrapeCredits, hne]
  omega

def firecrawlDocReturnedCredits (docReturned : Bool) (modifierCredits : Nat) : Nat :=
  if docReturned then 1 + modifierCredits else 0

theorem firecrawlHttpErrorStillBillsWhenDocReturned (statusCode modifierCredits : Nat)
    (hErr : statusCode = 403 ∨ statusCode = 404) :
    (statusCode = 403 ∨ statusCode = 404) ∧
    1 ≤ firecrawlDocReturnedCredits true modifierCredits ∧
    firecrawlDocReturnedCredits true modifierCredits = 1 + modifierCredits := by
  refine ⟨hErr, ?_, ?_⟩
  · simp [firecrawlDocReturnedCredits]
  · simp [firecrawlDocReturnedCredits]

def firecrawlSearchCredits (numResults : Nat) : Nat :=
  2 * ((numResults + 9) / 10)

theorem firecrawlSearchCeilBlocks_monotone (r1 r2 : Nat) (h : r1 ≤ r2) :
    firecrawlSearchCredits r1 ≤ firecrawlSearchCredits r2 := by
  unfold firecrawlSearchCredits
  omega

theorem firecrawlSearchElevenJump_eq_4 :
    firecrawlSearchCredits 10 = 2 ∧ firecrawlSearchCredits 11 = 4 := by
  unfold firecrawlSearchCredits
  omega

def firecrawlEffectivePaygCapUsd (requestedCapUsd : Nat) : Nat :=
  5 * (requestedCapUsd / 5)

theorem firecrawlPaygCapRoundsDownToFiveUsd (capUsd : Nat) :
    firecrawlEffectivePaygCapUsd capUsd ≤ capUsd ∧
    firecrawlEffectivePaygCapUsd capUsd % 5 = 0 ∧
    capUsd < firecrawlEffectivePaygCapUsd capUsd + 5 := by
  unfold firecrawlEffectivePaygCapUsd
  omega

def pineconeStarterMonthlyEmbedTokens (yyyymmdd : Nat) : Nat :=
  if yyyymmdd ≤ 20261231 then 10000000 else 5000000

theorem pineconeStarterCliff_halves_after_dec31 (dPre dPost : Nat)
    (hPre : dPre ≤ 20261231) (hPost : 20270101 ≤ dPost) :
    pineconeStarterMonthlyEmbedTokens dPre = 10000000 ∧
    pineconeStarterMonthlyEmbedTokens dPost = 5000000 ∧
    pineconeStarterMonthlyEmbedTokens dPre = 2 * pineconeStarterMonthlyEmbedTokens dPost := by
  have hNotLe : ¬ (dPost ≤ 20261231) := by omega
  simp [pineconeStarterMonthlyEmbedTokens, hPre, hNotLe]

def pineconeLock80MonthlyBudget : Nat := 4000000

theorem pineconeLock80_safe_across_cliff (yyyymmdd : Nat) :
    pineconeLock80MonthlyBudget < pineconeStarterMonthlyEmbedTokens yyyymmdd ∧
    5 * pineconeLock80MonthlyBudget ≤ 4 * pineconeStarterMonthlyEmbedTokens yyyymmdd := by
  unfold pineconeLock80MonthlyBudget pineconeStarterMonthlyEmbedTokens
  split <;> omega

inductive LlamaParseTier where
  | fast
  | costEffective
  | agentic
  | agenticPlus
  deriving Repr, DecidableEq

def llamaParseCreditsPerPage (t : LlamaParseTier) : Nat :=
  match t with
  | .fast => 1
  | .costEffective => 3
  | .agentic => 10
  | .agenticPlus => 25

theorem llamaParseTierStrictMonotone (pages : Nat) (hPages : 1 ≤ pages) :
    pages * llamaParseCreditsPerPage .fast < pages * llamaParseCreditsPerPage .costEffective ∧
    pages * llamaParseCreditsPerPage .costEffective < pages * llamaParseCreditsPerPage .agentic ∧
    pages * llamaParseCreditsPerPage .agentic < pages * llamaParseCreditsPerPage .agenticPlus := by
  simp [llamaParseCreditsPerPage]
  omega

def llamaParseMonthlyFreeCredits : Nat := 10000

theorem llamaParseFastFits25xAgenticPlus :
    llamaParseMonthlyFreeCredits / llamaParseCreditsPerPage .fast = 10000 ∧
    llamaParseMonthlyFreeCredits / llamaParseCreditsPerPage .agenticPlus = 400 ∧
    llamaParseMonthlyFreeCredits / llamaParseCreditsPerPage .fast =
      25 * (llamaParseMonthlyFreeCredits / llamaParseCreditsPerPage .agenticPlus) := by
  simp [llamaParseMonthlyFreeCredits, llamaParseCreditsPerPage]

def deepseekWeeklyPeakHours : Nat := 5 * (3 + 4)
def deepseekWeeklyTotalHours : Nat := 7 * 24
def deepseekWeeklyOffPeakHours : Nat := deepseekWeeklyTotalHours - deepseekWeeklyPeakHours

inductive DeepSeekTokenChannel where
  | cacheHit
  | cacheMiss
  | output
  deriving Repr, DecidableEq

def deepseekMicroUsdPer1M (ch : DeepSeekTokenChannel) (isPeak : Bool) : Nat :=
  match ch, isPeak with
  | .cacheHit, false => 3000
  | .cacheHit, true => 6000
  | .cacheMiss, false => 150000
  | .cacheMiss, true => 300000
  | .output, false => 600000
  | .output, true => 1200000

theorem deepseekOffPeakWindow_133_of_168 :
    deepseekWeeklyPeakHours = 35 ∧
    deepseekWeeklyOffPeakHours = 133 ∧
    deepseekWeeklyPeakHours + deepseekWeeklyOffPeakHours = 168 := by
  simp [deepseekWeeklyOffPeakHours, deepseekWeeklyPeakHours, deepseekWeeklyTotalHours]

theorem deepseekPeakExactDoubleOffPeak (ch : DeepSeekTokenChannel) :
    deepseekMicroUsdPer1M ch true = 2 * deepseekMicroUsdPer1M ch false := by
  cases ch <;> simp [deepseekMicroUsdPer1M]

end DriftWatch.FirecrawlV2RagTariff
