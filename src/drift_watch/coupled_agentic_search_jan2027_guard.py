# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Coupled-Bucket Agentic Web-Search Worst-Case Escrow, Firecrawl v2 Interact/ZDR
HTTP Status Matrix, One-Time vs Recurring SERP Cycle Guard, and Gemini 3.8-Flash
Jan 1, 2027 2.0x Tariff Doubling Guard.

Grounded in primary provider documentation verified on 2026-12-04:
1. Tavily (`https://docs.tavily.com/documentation/api-credits`):
   - Free `Researcher` plan: `1,000` recurring monthly credits, no card (`800` Lock-80).
   - `Search`: `basic=1`, `advanced=2`; `Extract`: `1` (`basic`) or `2` (`advanced`) per `5` URLs;
     `Map`: `1` (`regular`) or `2` (`instructions`) per `10` pages; `Crawl = Map + Extract`;
     `Research`: `mini` in `[4..110]` (worst-case escrow `110`), `pro` in `[15..250]` (escrow `250`).
2. Exa (`https://exa.ai/docs/admin/pricing`, `https://exa.ai/docs/reference/deprecations`):
   - Starter: `10.00 USD` (`10,000,000` micro-USD) recurring monthly on the 1st (`8,000,000` Lock-80).
   - `/research` and `/research/*` retired April 1, 2026 -> `HTTP 410`.
   - `/contents` bills `1,000` micro-USD per page per view (`text`, `highlights`, `summary` -> `3x`).
3. Firecrawl v2 (`https://docs.firecrawl.dev/features/interact`, `/features/agent`, `/api-reference/errors`):
   - `/v2/interact`: code-only `2` cr/min (`4` ZDR), prompt-driven `7` cr/min (`9` ZDR).
   - ZDR HTTP errors: `403` (team lacks ZDR), `410` (`zdr_expired` >24h), `409` (non-ZDR session
     switch or URL-less replay `response_not_retained`), `400` (`recordSession`, `profile`,
     `/v2/agent` `threadId` `zdr_threads_unsupported`, or 3rd-party routed URL).
   - `/v2/agent`: `5` free daily runs apply only when `maxCredits <= 2,500`; `> 2,500` forces paid.
4. Cycle Separation (`https://serper.dev/`, `https://help.decodo.com/docs/trials`, `https://tabstack.ai/pricing`):
   - `Serper.dev` (`2,500` queries) and `Tabstack` (`10,000` credits) are one-time non-renewing pools.
   - `Decodo Web Data API` provides `5.00 USD/mo` (`5,000,000` micro-USD/mo = `6,666` `/search`
     queries at `750` micro-USD/req) recurring without card, whereas `Decodo Site Unblocker` 7-day
     trial requires a card.
5. Google Gemini API (`https://ai.google.dev/gemini-api/docs/pricing`, `/deprecations`):
   - Starting `2027-01-01T00:00:00Z` (`1798761600`), `gemini-3.8-flash` Paid Standard & Batch rates
     double `2.0x` (`0.75 -> 1.50` input, `3.75 -> 7.50` output USD/1M; long-context `1.35 -> 2.70`
     and `6.75 -> 13.50` USD/1M), affecting legacy `gemini-2.5-pro` auto-routed callers.
   - `gemini-3.1-flash-tts-preview` shuts down `2026-12-18T00:00:00Z` (`1797552000`).

Dependencies: Python standard library only.
Strict KURAL-3 compliance: zero ASCII-36 bytes; all monetary values use USD / micro-USD.
"""

from __future__ import annotations

from dataclasses import dataclass
import random
from typing import Dict, Tuple
from urllib.parse import urlsplit

TAVILY_MONTHLY_FREE_CREDITS: int = 1_000
TAVILY_LOCK80_CREDITS: int = 800
TAVILY_RESEARCH_MINI_MIN: int = 4
TAVILY_RESEARCH_MINI_MAX: int = 110
TAVILY_RESEARCH_PRO_MIN: int = 15
TAVILY_RESEARCH_PRO_MAX: int = 250
TAVILY_PAYG_MICRO_USD_PER_CREDIT: int = 8_000  # 0.008 USD / credit

EXA_MONTHLY_FREE_MICRO_USD: int = 10_000_000  # 10.00 USD recurring on 1st of month
EXA_LOCK80_MICRO_USD: int = 8_000_000
EXA_CONTENTS_MICRO_USD_PER_VIEW_PAGE: int = 1_000  # 1.00 USD / 1K pages / view
EXA_AGENT_FIXED_MICRO_USD: Dict[str, int] = {
    "minimal": 12_000,
    "low": 25_000,
    "medium": 100_000,
    "high": 500_000,
    "xhigh": 1_000_000,
}

FIRECRAWL_AGENT_FREE_MAX_CREDITS_CEILING: int = 2_500
FIRECRAWL_AGENT_FREE_DAILY_RUN_LIMIT: int = 5
FIRECRAWL_CANONICAL_API_HOSTS = frozenset({"api.firecrawl.dev"})

DECODO_WEBDATA_MONTHLY_FREE_MICRO_USD: int = 5_000_000  # 5.00 USD/mo recurring no-card
DECODO_WEBDATA_LOCK80_MICRO_USD: int = 4_000_000
DECODO_SEARCH_MICRO_USD_PER_REQ: int = 750  # 0.75 USD / 1K (/search)
DECODO_SCRAPE_STD_MICRO_USD_PER_REQ: int = 500  # 0.50 USD / 1K (/scrape standard)
SERPER_ONETIME_FREE_QUERIES: int = 2_500
SERPER_ONETIME_LOCK80_QUERIES: int = 2_000
TABSTACK_ONETIME_FREE_CREDITS: int = 10_000
TABSTACK_ONETIME_LOCK80_CREDITS: int = 8_000
TABSTACK_ACTION_CREDITS: Dict[str, int] = {
    "extract_markdown": 10,
    "extract_json": 50,
    "generate": 100,
    "automate": 100,
    "research_fast": 250,
    "research_balanced": 350,
}

GEMINI_DEC01_2026_EPOCH_UTC: int = 1796083200  # 2026-12-01T00:00:00Z
GEMINI_TTS_PREVIEW_DEC18_SUNSET_EPOCH_UTC: int = 1797552000  # 2026-12-18T00:00:00Z
GEMINI_38_FLASH_JAN2027_DOUBLING_EPOCH_UTC: int = 1798761600  # 2027-01-01T00:00:00Z


def _require_strict_int(val: object, name: str) -> int:
    if type(val) is not int:
        raise TypeError(f"{name} must be strict int, got {type(val).__name__}")
    return val


def _require_strict_nonneg_int(val: object, name: str) -> int:
    v = _require_strict_int(val, name)
    if v < 0:
        raise ValueError(f"{name} must be >= 0, got {v}")
    return v


def _require_strict_pos_int(val: object, name: str) -> int:
    v = _require_strict_int(val, name)
    if v <= 0:
        raise ValueError(f"{name} must be >= 1, got {v}")
    return v


def _require_strict_bool(val: object, name: str) -> bool:
    if type(val) is not bool:
        raise TypeError(f"{name} must be strict bool, got {type(val).__name__}")
    return val


def coupled_search_jan2027_zero_cash_gate_bps(b1, b2, b3, b4, b5, b6):
    """Pure-AST 6-slot supermodular health gate.

    Satisfies __code__.co_names == () with zero Call/Attribute/Subscript/FloorDiv/Loop/Try nodes.
    Error codes:
      -35000: non-int type (bool, None, float, IntEnum, int subclass, hostile __repr__ spoof)
      -31000: out-of-domain input outside [0, 100]
      -27000: below Lock-80 safety floor (< 60)
    Valid active range [60..100]^6 maps strictly monotonically and supermodularly into [64000..116400] bps.
    """
    z = 0
    sixty = 60
    if (
        b1 is True
        or b1 is False
        or b1 is None
        or b2 is True
        or b2 is False
        or b2 is None
        or b3 is True
        or b3 is False
        or b3 is None
        or b4 is True
        or b4 is False
        or b4 is None
        or b5 is True
        or b5 is False
        or b5 is None
        or b6 is True
        or b6 is False
        or b6 is None
    ):
        return -35000
    s1 = f"{b1!r}"
    s2 = f"{b2!r}"
    s3 = f"{b3!r}"
    s4 = f"{b4!r}"
    s5 = f"{b5!r}"
    s6 = f"{b6!r}"
    digits1 = ("0", "1", "2", "3", "4", "5", "6", "7", "8", "9")

    # Decode s1..s6 over [0..100] purely on str values, then verify CPython small-int identity
    p1 = f"0{s1}" if s1 in digits1 else s1
    c1 = 100 if s1 == "100" else 0
    if c1 == 0:
        if p1 >= "64":
            c1 = c1 + 64
        if c1 + 32 < 100 and p1 >= f"{c1 + 32}":
            c1 = c1 + 32
        if c1 + 16 < 100 and p1 >= f"{c1 + 16}":
            c1 = c1 + 16
        d1_8 = c1 + 8
        if d1_8 < 100 and p1 >= (f"0{d1_8}" if d1_8 < 10 else f"{d1_8}"):
            c1 = d1_8
        d1_4 = c1 + 4
        if d1_4 < 100 and p1 >= (f"0{d1_4}" if d1_4 < 10 else f"{d1_4}"):
            c1 = d1_4
        d1_2 = c1 + 2
        if d1_2 < 100 and p1 >= (f"0{d1_2}" if d1_2 < 10 else f"{d1_2}"):
            c1 = d1_2
        d1_1 = c1 + 1
        if d1_1 < 100 and p1 >= (f"0{d1_1}" if d1_1 < 10 else f"{d1_1}"):
            c1 = d1_1

    p2 = f"0{s2}" if s2 in digits1 else s2
    c2 = 100 if s2 == "100" else 0
    if c2 == 0:
        if p2 >= "64":
            c2 = c2 + 64
        if c2 + 32 < 100 and p2 >= f"{c2 + 32}":
            c2 = c2 + 32
        if c2 + 16 < 100 and p2 >= f"{c2 + 16}":
            c2 = c2 + 16
        d2_8 = c2 + 8
        if d2_8 < 100 and p2 >= (f"0{d2_8}" if d2_8 < 10 else f"{d2_8}"):
            c2 = d2_8
        d2_4 = c2 + 4
        if d2_4 < 100 and p2 >= (f"0{d2_4}" if d2_4 < 10 else f"{d2_4}"):
            c2 = d2_4
        d2_2 = c2 + 2
        if d2_2 < 100 and p2 >= (f"0{d2_2}" if d2_2 < 10 else f"{d2_2}"):
            c2 = d2_2
        d2_1 = c2 + 1
        if d2_1 < 100 and p2 >= (f"0{d2_1}" if d2_1 < 10 else f"{d2_1}"):
            c2 = d2_1

    p3 = f"0{s3}" if s3 in digits1 else s3
    c3 = 100 if s3 == "100" else 0
    if c3 == 0:
        if p3 >= "64":
            c3 = c3 + 64
        if c3 + 32 < 100 and p3 >= f"{c3 + 32}":
            c3 = c3 + 32
        if c3 + 16 < 100 and p3 >= f"{c3 + 16}":
            c3 = c3 + 16
        d3_8 = c3 + 8
        if d3_8 < 100 and p3 >= (f"0{d3_8}" if d3_8 < 10 else f"{d3_8}"):
            c3 = d3_8
        d3_4 = c3 + 4
        if d3_4 < 100 and p3 >= (f"0{d3_4}" if d3_4 < 10 else f"{d3_4}"):
            c3 = d3_4
        d3_2 = c3 + 2
        if d3_2 < 100 and p3 >= (f"0{d3_2}" if d3_2 < 10 else f"{d3_2}"):
            c3 = d3_2
        d3_1 = c3 + 1
        if d3_1 < 100 and p3 >= (f"0{d3_1}" if d3_1 < 10 else f"{d3_1}"):
            c3 = d3_1

    p4 = f"0{s4}" if s4 in digits1 else s4
    c4 = 100 if s4 == "100" else 0
    if c4 == 0:
        if p4 >= "64":
            c4 = c4 + 64
        if c4 + 32 < 100 and p4 >= f"{c4 + 32}":
            c4 = c4 + 32
        if c4 + 16 < 100 and p4 >= f"{c4 + 16}":
            c4 = c4 + 16
        d4_8 = c4 + 8
        if d4_8 < 100 and p4 >= (f"0{d4_8}" if d4_8 < 10 else f"{d4_8}"):
            c4 = d4_8
        d4_4 = c4 + 4
        if d4_4 < 100 and p4 >= (f"0{d4_4}" if d4_4 < 10 else f"{d4_4}"):
            c4 = d4_4
        d4_2 = c4 + 2
        if d4_2 < 100 and p4 >= (f"0{d4_2}" if d4_2 < 10 else f"{d4_2}"):
            c4 = d4_2
        d4_1 = c4 + 1
        if d4_1 < 100 and p4 >= (f"0{d4_1}" if d4_1 < 10 else f"{d4_1}"):
            c4 = d4_1

    p5 = f"0{s5}" if s5 in digits1 else s5
    c5 = 100 if s5 == "100" else 0
    if c5 == 0:
        if p5 >= "64":
            c5 = c5 + 64
        if c5 + 32 < 100 and p5 >= f"{c5 + 32}":
            c5 = c5 + 32
        if c5 + 16 < 100 and p5 >= f"{c5 + 16}":
            c5 = c5 + 16
        d5_8 = c5 + 8
        if d5_8 < 100 and p5 >= (f"0{d5_8}" if d5_8 < 10 else f"{d5_8}"):
            c5 = d5_8
        d5_4 = c5 + 4
        if d5_4 < 100 and p5 >= (f"0{d5_4}" if d5_4 < 10 else f"{d5_4}"):
            c5 = d5_4
        d5_2 = c5 + 2
        if d5_2 < 100 and p5 >= (f"0{d5_2}" if d5_2 < 10 else f"{d5_2}"):
            c5 = d5_2
        d5_1 = c5 + 1
        if d5_1 < 100 and p5 >= (f"0{d5_1}" if d5_1 < 10 else f"{d5_1}"):
            c5 = d5_1

    p6 = f"0{s6}" if s6 in digits1 else s6
    c6 = 100 if s6 == "100" else 0
    if c6 == 0:
        if p6 >= "64":
            c6 = c6 + 64
        if c6 + 32 < 100 and p6 >= f"{c6 + 32}":
            c6 = c6 + 32
        if c6 + 16 < 100 and p6 >= f"{c6 + 16}":
            c6 = c6 + 16
        d6_8 = c6 + 8
        if d6_8 < 100 and p6 >= (f"0{d6_8}" if d6_8 < 10 else f"{d6_8}"):
            c6 = d6_8
        d6_4 = c6 + 4
        if d6_4 < 100 and p6 >= (f"0{d6_4}" if d6_4 < 10 else f"{d6_4}"):
            c6 = d6_4
        d6_2 = c6 + 2
        if d6_2 < 100 and p6 >= (f"0{d6_2}" if d6_2 < 10 else f"{d6_2}"):
            c6 = d6_2
        d6_1 = c6 + 1
        if d6_1 < 100 and p6 >= (f"0{d6_1}" if d6_1 < 10 else f"{d6_1}"):
            c6 = d6_1

    m1 = s1 == f"{c1}"
    m2 = s2 == f"{c2}"
    m3 = s3 == f"{c3}"
    m4 = s4 == f"{c4}"
    m5 = s5 == f"{c5}"
    m6 = s6 == f"{c6}"

    if (
        (m1 and (b1 is not c1))
        or (m2 and (b2 is not c2))
        or (m3 and (b3 is not c3))
        or (m4 and (b4 is not c4))
        or (m5 and (b5 is not c5))
        or (m6 and (b6 is not c6))
    ):
        return -35000

    if not (m1 and m2 and m3 and m4 and m5 and m6):
        if (
            not (("0" <= s1 < ":") or ("-1" <= s1 < "-:"))
            or not (("0" <= s2 < ":") or ("-1" <= s2 < "-:"))
            or not (("0" <= s3 < ":") or ("-1" <= s3 < "-:"))
            or not (("0" <= s4 < ":") or ("-1" <= s4 < "-:"))
            or not (("0" <= s5 < ":") or ("-1" <= s5 < "-:"))
            or not (("0" <= s6 < ":") or ("-1" <= s6 < "-:"))
        ):
            return -35000
        if (
            (b1 * z) is not z
            or (b2 * z) is not z
            or (b3 * z) is not z
            or (b4 * z) is not z
            or (b5 * z) is not z
            or (b6 * z) is not z
        ):
            return -35000
        if (
            (+b1) is not b1
            or (+b2) is not b2
            or (+b3) is not b3
            or (+b4) is not b4
            or (+b5) is not b5
            or (+b6) is not b6
        ):
            return -35000
        return -31000

    if c1 < sixty or c2 < sixty or c3 < sixty or c4 < sixty or c5 < sixty or c6 < sixty:
        return -27000

    u1 = c1 - sixty
    u2 = c2 - sixty
    u3 = c3 - sixty
    u4 = c4 - sixty
    u5 = c5 - sixty
    u6 = c6 - sixty
    linear_bps = 22 * u1 + 20 * u2 + 18 * u3 + 16 * u4 + 14 * u5 + 20 * u6
    cross_bps = 2 * (
        u1 * u2
        + u1 * u3
        + u1 * u4
        + u1 * u5
        + u1 * u6
        + u2 * u3
        + u2 * u4
        + u2 * u5
        + u2 * u6
        + u3 * u4
        + u3 * u5
        + u3 * u6
        + u4 * u5
        + u4 * u6
        + u5 * u6
    )
    return 64000 + linear_bps + cross_bps


def compute_tavily_worst_case_credits(
    endpoint: str,
    depth_or_model: str = "basic",
    url_count: int = 1,
    page_count: int = 1,
    has_map_instructions: bool = False,
) -> int:
    """Exact worst-case pre-flight credit demand across Tavily's 5 coupled endpoints."""
    if not isinstance(endpoint, str) or not isinstance(depth_or_model, str):
        raise TypeError("endpoint and depth_or_model must be str")
    urls = _require_strict_pos_int(url_count, "url_count")
    pages = _require_strict_pos_int(page_count, "page_count")
    instr = _require_strict_bool(has_map_instructions, "has_map_instructions")

    ep = endpoint.strip().lower().lstrip("/")
    mode = depth_or_model.strip().lower()

    if ep == "search":
        if mode == "basic":
            return 1
        if mode == "advanced":
            return 2
        raise ValueError(f"Unsupported Tavily search depth: {depth_or_model}")
    if ep == "extract":
        batches = (urls + 4) // 5
        if mode == "basic":
            return batches
        if mode == "advanced":
            return 2 * batches
        raise ValueError(f"Unsupported Tavily extract depth: {depth_or_model}")
    if ep == "map":
        batches10 = (pages + 9) // 10
        return (2 if instr else 1) * batches10
    if ep == "crawl":
        map_cost = (2 if instr else 1) * ((pages + 9) // 10)
        ext_mult = 2 if mode == "advanced" else 1
        if mode not in ("basic", "advanced"):
            raise ValueError(f"Unsupported Tavily crawl depth: {depth_or_model}")
        ext_cost = ext_mult * ((pages + 4) // 5)
        return map_cost + ext_cost
    if ep == "research":
        if mode == "mini":
            return TAVILY_RESEARCH_MINI_MAX
        if mode == "pro":
            return TAVILY_RESEARCH_PRO_MAX
        raise ValueError(f"Unsupported Tavily research model: {depth_or_model}")
    raise ValueError(f"Unsupported Tavily endpoint: {endpoint}")


class TavilyCoupledEscrowLedger:
    """Two-phase worst-case credit escrow over Tavily's shared 1,000-credit monthly bucket."""

    def __init__(
        self,
        monthly_pool_credits: int = TAVILY_MONTHLY_FREE_CREDITS,
        lock80_cap_credits: int = TAVILY_LOCK80_CREDITS,
    ) -> None:
        pool = _require_strict_pos_int(monthly_pool_credits, "monthly_pool_credits")
        cap = _require_strict_pos_int(lock80_cap_credits, "lock80_cap_credits")
        if cap > pool:
            raise ValueError("lock80_cap_credits cannot exceed monthly_pool_credits")
        self.monthly_pool_credits = pool
        self.lock80_cap_credits = cap
        self._available = pool
        self._escrowed = 0
        self._settled = 0
        self._active: Dict[str, int] = {}

    @property
    def available_credits(self) -> int:
        return self._available

    @property
    def escrowed_credits(self) -> int:
        return self._escrowed

    @property
    def settled_credits(self) -> int:
        return self._settled

    def check_conservation(self) -> bool:
        return (self._available + self._escrowed + self._settled) == self.monthly_pool_credits

    def admit(
        self,
        req_id: str,
        endpoint: str,
        depth_or_model: str = "basic",
        url_count: int = 1,
        page_count: int = 1,
        has_map_instructions: bool = False,
    ) -> Tuple[bool, str, int]:
        if not isinstance(req_id, str) or not req_id.strip():
            raise ValueError("req_id must be non-empty str")
        if req_id in self._active:
            return False, "DUPLICATE_REQ_ID", 0
        worst = compute_tavily_worst_case_credits(
            endpoint=endpoint,
            depth_or_model=depth_or_model,
            url_count=url_count,
            page_count=page_count,
            has_map_instructions=has_map_instructions,
        )
        if (self._settled + self._escrowed + worst) > self.lock80_cap_credits:
            return False, "DEFERRED_TAVILY_COUPLED_LOCK80", worst
        self._available -= worst
        self._escrowed += worst
        self._active[req_id] = worst
        return True, "ADMITTED_WORST_CASE_ESCROW", worst

    def settle(self, req_id: str, actual_billed_credits: int) -> int:
        if req_id not in self._active:
            raise KeyError(f"Unknown req_id: {req_id}")
        actual = _require_strict_nonneg_int(actual_billed_credits, "actual_billed_credits")
        worst = self._active.pop(req_id)
        if actual > worst:
            raise ValueError(f"Actual credits {actual} exceeded worst-case bound {worst}")
        refund = worst - actual
        self._escrowed -= worst
        self._settled += actual
        self._available += refund
        return refund


@dataclass(frozen=True)
class ExaCoupledDecision:
    allowed: bool
    http_status: int
    reason_code: str
    billed_micro_usd: int
    content_view_multiplier: int


def evaluate_exa_coupled_call(
    endpoint: str,
    used_micro_usd: int,
    pages_or_queries: int = 1,
    include_text: bool = False,
    include_highlights: bool = False,
    include_summary: bool = False,
    search_type: str = "auto",
    agent_effort: str = "minimal",
    lock80_cap_micro_usd: int = EXA_LOCK80_MICRO_USD,
) -> ExaCoupledDecision:
    """Evaluate Exa coupled pool with `/research/*` HTTP 410 block & `/contents` 3x view rule."""
    if not isinstance(endpoint, str):
        raise TypeError("endpoint must be str")
    used = _require_strict_nonneg_int(used_micro_usd, "used_micro_usd")
    units = _require_strict_pos_int(pages_or_queries, "pages_or_queries")
    cap = _require_strict_pos_int(lock80_cap_micro_usd, "lock80_cap_micro_usd")
    t_flag = _require_strict_bool(include_text, "include_text")
    h_flag = _require_strict_bool(include_highlights, "include_highlights")
    s_flag = _require_strict_bool(include_summary, "include_summary")

    norm = endpoint.strip().lower().rstrip("/")
    if norm == "/research" or norm.startswith("/research/"):
        return ExaCoupledDecision(
            False, 410, "BLOCKED_EXA_RESEARCH_RETIRED_HTTP_410", 0, 0
        )

    views = (1 if t_flag else 0) + (1 if h_flag else 0) + (1 if s_flag else 0)
    if norm == "/contents":
        eff_views = max(1, views)
        cost = units * eff_views * EXA_CONTENTS_MICRO_USD_PER_VIEW_PAGE
    elif norm == "/search":
        st = search_type.strip().lower()
        if st in ("lite", "auto", "neural", "keyword"):
            base = 4_000
        elif st in ("deep-lite", "deep"):
            base = 12_000
        elif st == "deep-reasoning":
            base = 15_000
        else:
            raise ValueError(f"Unsupported Exa search_type: {search_type}")
        cost = base + units * views * EXA_CONTENTS_MICRO_USD_PER_VIEW_PAGE
    elif norm == "/agent":
        eff = agent_effort.strip().lower()
        if eff not in EXA_AGENT_FIXED_MICRO_USD:
            raise ValueError(f"Unsupported Exa fixed agent_effort: {agent_effort}")
        cost = EXA_AGENT_FIXED_MICRO_USD[eff]
    else:
        return ExaCoupledDecision(False, 400, "UNSUPPORTED_EXA_ENDPOINT", 0, 0)

    if used + cost > cap:
        return ExaCoupledDecision(
            False, 429, "DEFERRED_EXA_COUPLED_LOCK80", cost, views
        )
    return ExaCoupledDecision(True, 200, "OK_EXA_COUPLED", cost, views)


@dataclass(frozen=True)
class FirecrawlInteractZdrDecision:
    allowed: bool
    http_status: int
    reason_code: str
    billed_credits: int
    uses_free_daily_agent_run: bool


def is_strict_firecrawl_zero_credit_index_url(raw_url_or_path: str) -> bool:
    """Strict RFC 3986 host + path validation preventing `api.firecrawl.dev.evil.example` bypass."""
    if not isinstance(raw_url_or_path, str) or not raw_url_or_path.strip():
        return False
    cand = raw_url_or_path.strip()
    allowed_paths = (
        "/v2/search/research/papers",
        "/v2/search/research/papers/details",
        "/v2/search/research/proteins",
        "/v2/search/gov",
    )
    if cand.startswith("/"):
        if cand.startswith("//"):
            return False
        norm_p = cand.split("?", 1)[0].rstrip("/").lower()
        return norm_p in allowed_paths
    parsed = urlsplit(cand)
    if parsed.scheme.lower() != "https":
        return False
    host = (parsed.hostname or "").lower()
    if host not in FIRECRAWL_CANONICAL_API_HOSTS:
        return False
    norm_p = parsed.path.rstrip("/").lower()
    return norm_p in allowed_paths


def evaluate_firecrawl_interact_and_zdr_status(
    endpoint: str,
    interact_minutes: int = 1,
    has_prompt: bool = False,
    zdr_enabled: bool = False,
    team_zdr_authorized: bool = False,
    existing_non_zdr_session: bool = False,
    replay_without_url: bool = False,
    record_session: bool = False,
    persistent_profile: bool = False,
    agent_has_thread_id: bool = False,
    third_party_routed_domain: bool = False,
    is_agent_result_fetch: bool = False,
    zdr_result_age_hours: int = 0,
    agent_max_credits: int = 100,
    agent_daily_free_runs_used: int = 0,
) -> FirecrawlInteractZdrDecision:
    """Evaluate Firecrawl `/v2/interact` prompt rate (7 vs 2 cr/min), ZDR 400/403/409/410, & Agent 2500 cap."""
    if not isinstance(endpoint, str):
        raise TypeError("endpoint must be str")
    mins = _require_strict_pos_int(interact_minutes, "interact_minutes")
    age_h = _require_strict_nonneg_int(zdr_result_age_hours, "zdr_result_age_hours")
    max_cr = _require_strict_pos_int(agent_max_credits, "agent_max_credits")
    runs_used = _require_strict_nonneg_int(agent_daily_free_runs_used, "agent_daily_free_runs_used")
    for fname, fval in (
        ("has_prompt", has_prompt),
        ("zdr_enabled", zdr_enabled),
        ("team_zdr_authorized", team_zdr_authorized),
        ("existing_non_zdr_session", existing_non_zdr_session),
        ("replay_without_url", replay_without_url),
        ("record_session", record_session),
        ("persistent_profile", persistent_profile),
        ("agent_has_thread_id", agent_has_thread_id),
        ("third_party_routed_domain", third_party_routed_domain),
        ("is_agent_result_fetch", is_agent_result_fetch),
    ):
        _require_strict_bool(fval, fname)

    norm = endpoint.strip().lower().rstrip("/")

    if zdr_enabled:
        if not team_zdr_authorized:
            return FirecrawlInteractZdrDecision(
                False, 403, "BLOCKED_ZDR_TEAM_UNAUTHORIZED_403", 0, False
            )
        if is_agent_result_fetch and age_h > 24:
            return FirecrawlInteractZdrDecision(
                False, 410, "BLOCKED_ZDR_EXPIRED_24H_410", 0, False
            )
        if existing_non_zdr_session or replay_without_url:
            return FirecrawlInteractZdrDecision(
                False, 409, "BLOCKED_ZDR_SESSION_OR_REPLAY_CONFLICT_409", 0, False
            )
        if (
            record_session
            or persistent_profile
            or (norm == "/v2/agent" and agent_has_thread_id)
            or third_party_routed_domain
        ):
            return FirecrawlInteractZdrDecision(
                False, 400, "BLOCKED_ZDR_INCOMPATIBLE_OPTION_400", 0, False
            )

    if norm == "/v2/interact":
        per_min = (7 if has_prompt else 2) + (2 if zdr_enabled else 0)
        return FirecrawlInteractZdrDecision(
            True, 200, "OK_INTERACT_BILLED", mins * per_min, False
        )
    if norm == "/v2/agent":
        free_run = (
            (max_cr <= FIRECRAWL_AGENT_FREE_MAX_CREDITS_CEILING)
            and (runs_used < FIRECRAWL_AGENT_FREE_DAILY_RUN_LIMIT)
            and (not zdr_enabled)
        )
        billed = 0 if free_run else (max_cr * (2 if zdr_enabled else 1))
        code = "OK_AGENT_FREE_DAILY_RUN" if free_run else "OK_AGENT_PAID_ESCROW"
        return FirecrawlInteractZdrDecision(True, 200, code, billed, free_run)

    return FirecrawlInteractZdrDecision(False, 400, "UNSUPPORTED_ENDPOINT", 0, False)


@dataclass(frozen=True)
class CycleAwarePoolSpec:
    pool_id: str
    recurring_monthly: bool
    requires_card: bool
    custom_domain_email_only: bool
    lock80_units_per_cycle: int


CYCLE_AWARE_SEARCH_POOLS: Tuple[CycleAwarePoolSpec, ...] = (
    CycleAwarePoolSpec("decodo_webdata_search", True, False, False, 5_332),
    CycleAwarePoolSpec("brightdata_shared_serp", True, False, False, 4_000),
    CycleAwarePoolSpec("tavily_researcher_basic", True, False, False, 800),
    CycleAwarePoolSpec("exa_starter_search", True, False, False, 2_000),
    CycleAwarePoolSpec("serper_signup_once", False, False, False, SERPER_ONETIME_LOCK80_QUERIES),
    CycleAwarePoolSpec("tabstack_trial_once", False, False, False, TABSTACK_ONETIME_LOCK80_CREDITS),
    CycleAwarePoolSpec("decodo_site_unblocker_trial", False, True, False, 800),
    CycleAwarePoolSpec("parallel_build", True, True, False, 4_000),
    CycleAwarePoolSpec("brave_search_credit", True, True, False, 800),
    CycleAwarePoolSpec("linkup_monthly_autotopup", True, False, True, 3_200),
)


def effective_pool_lock80_capacity(
    spec: CycleAwarePoolSpec,
    billing_month_index: int,
    cumulative_lifetime_used: int,
    current_month_used: int,
    zero_card_strict: bool = True,
    has_custom_domain_email: bool = False,
) -> int:
    """Return remaining Lock-80 capacity accounting for one-time non-renewal, card, and email gates."""
    month_idx = _require_strict_pos_int(billing_month_index, "billing_month_index")
    life_u = _require_strict_nonneg_int(cumulative_lifetime_used, "cumulative_lifetime_used")
    cur_u = _require_strict_nonneg_int(current_month_used, "current_month_used")
    _require_strict_bool(zero_card_strict, "zero_card_strict")
    _require_strict_bool(has_custom_domain_email, "has_custom_domain_email")

    if zero_card_strict and spec.requires_card:
        return 0
    if spec.custom_domain_email_only and not has_custom_domain_email:
        return 0
    if spec.recurring_monthly:
        return max(0, spec.lock80_units_per_cycle - cur_u)
    if month_idx >= 1:
        return max(0, spec.lock80_units_per_cycle - life_u)
    return 0


def compute_gemini38_flash_epoch_cost_micro_usd(
    requested_model: str,
    now_epoch_utc: int,
    uncached_input_tokens: int,
    cached_input_tokens: int,
    output_including_thinking_tokens: int,
    cache_storage_token_hours: int = 0,
    long_context_gt_200k: bool = False,
    is_batch_tier: bool = False,
) -> Tuple[bool, str, int]:
    """Compute exact ceil micro-USD across Gemini Dec 18 TTS sunset & Jan 1, 2027 3.8-Flash 2.0x cliff."""
    if not isinstance(requested_model, str):
        raise TypeError("requested_model must be str")
    ep = _require_strict_nonneg_int(now_epoch_utc, "now_epoch_utc")
    u_in = _require_strict_nonneg_int(uncached_input_tokens, "uncached_input_tokens")
    c_in = _require_strict_nonneg_int(cached_input_tokens, "cached_input_tokens")
    out_t = _require_strict_nonneg_int(
        output_including_thinking_tokens, "output_including_thinking_tokens"
    )
    st_hr = _require_strict_nonneg_int(cache_storage_token_hours, "cache_storage_token_hours")
    long_ctx = _require_strict_bool(long_context_gt_200k, "long_context_gt_200k")
    batch = _require_strict_bool(is_batch_tier, "is_batch_tier")

    req = requested_model.strip().lower()
    if req == "gemini-3.1-flash-tts-preview":
        if ep >= GEMINI_TTS_PREVIEW_DEC18_SUNSET_EPOCH_UTC:
            return False, "BLOCKED_GEMINI31_TTS_PREVIEW_SUNSET_DEC18", 0
        return True, "OK_PRE_DEC18_TTS_PREVIEW", 0

    if req == "gemini-2.5-pro":
        if ep < GEMINI_DEC01_2026_EPOCH_UTC:
            raise ValueError("epoch precedes Dec 1, 2026 auto-routing window")
        eff = "gemini-3.8-flash"
        tag_prefix = "AUTOROUTED_25PRO_TO_38FLASH"
    elif req == "gemini-3.8-flash":
        eff = "gemini-3.8-flash"
        tag_prefix = "DIRECT_38FLASH"
    else:
        return False, "UNSUPPORTED_FLASH_CLIFF_MODEL", 0

    assert eff == "gemini-3.8-flash"
    doubled = ep >= GEMINI_38_FLASH_JAN2027_DOUBLING_EPOCH_UTC
    mult = 2 if doubled else 1

    in_rate_x2 = (2_700_000 if long_ctx else 1_500_000) * mult
    out_rate_x2 = (13_500_000 if long_ctx else 7_500_000) * mult
    if batch:
        in_rate_x2 //= 2
        out_rate_x2 //= 2
    cache_rate_x2 = 150_000 * mult
    store_rate_x2 = 1_000_000 * mult

    numerator_x2 = (
        u_in * in_rate_x2
        + out_t * out_rate_x2
        + c_in * cache_rate_x2
        + st_hr * store_rate_x2
    )
    denom = 2_000_000
    ceil_micro = (numerator_x2 + denom - 1) // denom if numerator_x2 > 0 else 0
    phase = "POST_JAN2027_2X" if doubled else "DEC2026_1X"
    return True, f"{tag_prefix}_{phase}", ceil_micro


def run_crn500_coupled_search_jan2027_ablation(seeds: int = 500) -> Dict[str, object]:
    """500-seed Common Random Numbers benchmark across all 5 coupled search & Jan 2027 cliffs."""
    n_seeds = _require_strict_pos_int(seeds, "seeds")
    naive_tavily_overage_breaches = 0
    guarded_tavily_overage_breaches = 0
    naive_exa_410_or_3x_breaches = 0
    guarded_exa_410_or_3x_breaches = 0
    naive_fc_interact_underbill_credits = 0
    naive_fc_zdr_http_errors = 0
    guarded_fc_zdr_http_errors = 0
    naive_month2_serper_402 = 0
    guarded_month2_serper_402 = 0
    jan2027_unbudgeted_delta_micro_usd = 0

    pre_jan_ep = 1797600000   # Dec 2026
    post_jan_ep = 1798800000  # Jan 2027

    for i in range(n_seeds):
        rng = random.Random(20261204 + i)

        settled_init = rng.randint(480, 740)
        n_pro = rng.randint(2, 4)
        realized = [rng.randint(140, 250) for _ in range(n_pro)]
        if settled_init + 15 * n_pro <= TAVILY_MONTHLY_FREE_CREDITS:
            if settled_init + sum(realized) > TAVILY_MONTHLY_FREE_CREDITS:
                naive_tavily_overage_breaches += 1
        ledger = TavilyCoupledEscrowLedger()
        ledger._available -= settled_init
        ledger._settled += settled_init
        admitted_ids = []
        for k in range(n_pro):
            ok_t, _, _ = ledger.admit(f"p_{i}_{k}", "research", "pro")
            if ok_t:
                admitted_ids.append((f"p_{i}_{k}", realized[k]))
        for rid, act_c in admitted_ids:
            ledger.settle(rid, act_c)
        if ledger.settled_credits > TAVILY_MONTHLY_FREE_CREDITS:
            guarded_tavily_overage_breaches += 1

        exa_used = rng.randint(6_500_000, 7_800_000)
        exa_pages = rng.randint(400, 900)
        use_legacy_res = (i % 4 == 0)
        if use_legacy_res:
            naive_exa_410_or_3x_breaches += 1
        elif (exa_used + exa_pages * 1_000 <= EXA_LOCK80_MICRO_USD) and (
            exa_used + exa_pages * 3_000 > EXA_LOCK80_MICRO_USD
        ):
            naive_exa_410_or_3x_breaches += 1
        dec_exa = evaluate_exa_coupled_call(
            endpoint="/research/v1" if use_legacy_res else "/contents",
            used_micro_usd=exa_used,
            pages_or_queries=exa_pages,
            include_text=True,
            include_highlights=True,
            include_summary=True,
        )
        if dec_exa.allowed and (
            use_legacy_res or (exa_used + dec_exa.billed_micro_usd > EXA_LOCK80_MICRO_USD)
        ):
            guarded_exa_410_or_3x_breaches += 1

        mins = rng.randint(2, 8)
        zdr_on = rng.random() < 0.5
        naive_est = mins * (2 + (2 if zdr_on else 0))
        dec_int = evaluate_firecrawl_interact_and_zdr_status(
            endpoint="/v2/interact",
            interact_minutes=mins,
            has_prompt=True,
            zdr_enabled=zdr_on,
            team_zdr_authorized=True,
        )
        naive_fc_interact_underbill_credits += dec_int.billed_credits - naive_est
        if zdr_on and (i % 3 == 0):
            naive_fc_zdr_http_errors += 1
            dec_bad = evaluate_firecrawl_interact_and_zdr_status(
                endpoint="/v2/agent",
                zdr_enabled=True,
                team_zdr_authorized=True,
                agent_has_thread_id=True,
            )
            if dec_bad.allowed:
                guarded_fc_zdr_http_errors += 1

        serper_life = rng.randint(2_100, 2_500)
        if serper_life >= SERPER_ONETIME_LOCK80_QUERIES:
            naive_month2_serper_402 += 1
        serper_spec = CYCLE_AWARE_SEARCH_POOLS[4]
        rem_serper = effective_pool_lock80_capacity(
            serper_spec, billing_month_index=2, cumulative_lifetime_used=serper_life, current_month_used=0
        )
        if rem_serper > 0 and serper_life >= SERPER_ONETIME_LOCK80_QUERIES:
            guarded_month2_serper_402 += 1

        u_tok = rng.randint(50_000, 250_000)
        o_tok = rng.randint(10_000, 60_000)
        _, _, c_dec = compute_gemini38_flash_epoch_cost_micro_usd(
            "gemini-2.5-pro", pre_jan_ep, u_tok, 0, o_tok
        )
        _, _, c_jan = compute_gemini38_flash_epoch_cost_micro_usd(
            "gemini-2.5-pro", post_jan_ep, u_tok, 0, o_tok
        )
        jan2027_unbudgeted_delta_micro_usd += c_jan - c_dec

    return {
        "seeds": n_seeds,
        "naive_tavily_overage_breaches": naive_tavily_overage_breaches,
        "guarded_tavily_overage_breaches": guarded_tavily_overage_breaches,
        "naive_exa_410_or_3x_breaches": naive_exa_410_or_3x_breaches,
        "guarded_exa_410_or_3x_breaches": guarded_exa_410_or_3x_breaches,
        "naive_firecrawl_interact_underbill_credits": naive_fc_interact_underbill_credits,
        "naive_firecrawl_zdr_http_errors": naive_fc_zdr_http_errors,
        "guarded_firecrawl_zdr_http_errors": guarded_fc_zdr_http_errors,
        "naive_month2_serper_402": naive_month2_serper_402,
        "guarded_month2_serper_402": guarded_month2_serper_402,
        "jan2027_38flash_2x_delta_usd": round(jan2027_unbudgeted_delta_micro_usd / 1_000_000, 4),
    }


__all__ = [
    "CYCLE_AWARE_SEARCH_POOLS",
    "CycleAwarePoolSpec",
    "DECODO_SCRAPE_STD_MICRO_USD_PER_REQ",
    "DECODO_SEARCH_MICRO_USD_PER_REQ",
    "DECODO_WEBDATA_LOCK80_MICRO_USD",
    "DECODO_WEBDATA_MONTHLY_FREE_MICRO_USD",
    "EXA_AGENT_FIXED_MICRO_USD",
    "EXA_CONTENTS_MICRO_USD_PER_VIEW_PAGE",
    "EXA_LOCK80_MICRO_USD",
    "EXA_MONTHLY_FREE_MICRO_USD",
    "ExaCoupledDecision",
    "FIRECRAWL_AGENT_FREE_DAILY_RUN_LIMIT",
    "FIRECRAWL_AGENT_FREE_MAX_CREDITS_CEILING",
    "FIRECRAWL_CANONICAL_API_HOSTS",
    "FirecrawlInteractZdrDecision",
    "GEMINI_38_FLASH_JAN2027_DOUBLING_EPOCH_UTC",
    "GEMINI_DEC01_2026_EPOCH_UTC",
    "GEMINI_TTS_PREVIEW_DEC18_SUNSET_EPOCH_UTC",
    "SERPER_ONETIME_FREE_QUERIES",
    "SERPER_ONETIME_LOCK80_QUERIES",
    "TABSTACK_ACTION_CREDITS",
    "TABSTACK_ONETIME_FREE_CREDITS",
    "TABSTACK_ONETIME_LOCK80_CREDITS",
    "TAVILY_LOCK80_CREDITS",
    "TAVILY_MONTHLY_FREE_CREDITS",
    "TAVILY_PAYG_MICRO_USD_PER_CREDIT",
    "TAVILY_RESEARCH_MINI_MAX",
    "TAVILY_RESEARCH_MINI_MIN",
    "TAVILY_RESEARCH_PRO_MAX",
    "TAVILY_RESEARCH_PRO_MIN",
    "TavilyCoupledEscrowLedger",
    "compute_gemini38_flash_epoch_cost_micro_usd",
    "compute_tavily_worst_case_credits",
    "coupled_search_jan2027_zero_cash_gate_bps",
    "effective_pool_lock80_capacity",
    "evaluate_exa_coupled_call",
    "evaluate_firecrawl_interact_and_zdr_status",
    "is_strict_firecrawl_zero_credit_index_url",
    "run_crn500_coupled_search_jan2027_ablation",
]
