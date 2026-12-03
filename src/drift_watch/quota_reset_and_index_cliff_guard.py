# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Firecrawl v2 Alexandria/Agent Settlement Cliffs & Deterministic Quota-Reset State Guard.

Implements:
1. `evaluate_firecrawl_research_index_vs_scrape` (CX-9 fix): Enforces that zero-credit
   academic/government access applies strictly to `/v2/search/research/papers`,
   `/v2/search/research/papers/details`, `/v2/search/research/proteins`, `/v2/search/gov`,
   and `/v2/search` with `sources == ("alexandria",)` subject to the `1,000` calls/day
   `INDEX_DAILY_LIMIT` (`800` Lock-80 daily cap), whereas `/v2/scrape` and `/v2/crawl`
   always incur per-page + PDF-parser + ZDR/PII/JSON credit charges even on academic URLs.
2. `reconcile_firecrawl_v2_agent_settlement` (CX-10 fix): Reconciles pre-dispatch `maxCredits`
   escrow against post-run `/v2/agent` responses, releasing `100%` of escrowed credits when
   `status == "failed"` with `stop_reason == "credit_limit_reached"` (`creditsUsed == 0`)
   and gating partial JSON ingestion strictly on `partial_schema_valid is True`.
3. `parse_quota_reset_epoch_s` (TRT-940FE6FA): Regex-anchor-safe deterministic parser for
   7 live quota-reset text formats (`"15:07 UTC"`, `"Resets at 2:32 AM"`,
   `"Resets Dec 6 at 12:29 PM"`, `"08.12 11:07"`, ISO-8601 UTC, relative `"in Xh Ym"`,
   and integer epoch) with `+90s` clock-skew buffer and `3600s` fail-closed fallback.
4. `step_quota_vs_infra_state` (TRT-AED6AF03 / TRT-6D10AC4F): Deterministic worker transition
   keeping `KOTA_SINIR_DOLU` and `MODEL_REDDI_SOHBET` strictly disjoint from `infra_deneme`
   so quota bursts never cause false `8/8 ELLE_INCELEME` dead-lettering.

Dependencies: Python standard library only.
Currency rule: USD / micro-USD only; zero ASCII-36 characters.
"""

from __future__ import annotations

from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
import random
from typing import Dict, Optional, Sequence, Tuple

FIRECRAWL_INDEX_DAILY_LIMIT: int = 1000
FIRECRAWL_INDEX_LOCK80_DAILY: int = 800
FIRECRAWL_RESEARCH_RPM: int = 100
FIRECRAWL_GOV_RPM: int = 300
FIRECRAWL_AGENT_DEFAULT_PAID_CAP: int = 2500

FIRECRAWL_FREE_INDEX_ENDPOINTS = frozenset(
    {
        "/v2/search/research/papers",
        "/v2/search/research/papers/details",
        "/v2/search/research/proteins",
        "/v2/search/gov",
    }
)

_MONTH_ABBR_TO_NUM: Dict[str, int] = {
    "jan": 1,
    "feb": 2,
    "mar": 3,
    "apr": 4,
    "may": 5,
    "jun": 6,
    "jul": 7,
    "aug": 8,
    "sep": 9,
    "oct": 10,
    "nov": 11,
    "dec": 12,
}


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


@dataclass(frozen=True)
class FirecrawlIndexOrScrapeDecision:
    allowed: bool
    endpoint: str
    reason_code: str
    billed_credits: int
    index_call_counted: int
    rpm_ceiling: int


@dataclass(frozen=True)
class FirecrawlAgentSettlement:
    escrowed_credits: int
    billed_credits: int
    refunded_credits: int
    overbill_credits: int
    accept_partial: bool
    reason_code: str


@dataclass(frozen=True)
class ParsedQuotaReset:
    scheduled_epoch_s: int
    target_reset_epoch_s: int
    parsed_ok: bool
    format_tag: str


@dataclass(frozen=True)
class WorkerCounterState:
    status: str
    dispatch_mode: str
    infra_deneme: int
    kota_bekleme: int
    sohbet_reddi: int
    next_not_before_s: int


def compute_firecrawl_scrape_page_credits(
    pages: int = 1,
    is_pdf: bool = False,
    pdf_pages: int = 1,
    pdf_parser_enabled: bool = True,
    json_addons: int = 0,
    zero_data_retention: bool = False,
    redact_pii: bool = False,
) -> int:
    """Exact Firecrawl `/v2/scrape` credit formula including PDF parser & ZDR/PII surcharges."""
    p_count = _require_strict_pos_int(pages, "pages")
    pdf_flag = _require_strict_bool(is_pdf, "is_pdf")
    p_pdf = _require_strict_pos_int(pdf_pages, "pdf_pages")
    parser_on = _require_strict_bool(pdf_parser_enabled, "pdf_parser_enabled")
    j_cnt = _require_strict_nonneg_int(json_addons, "json_addons")
    zdr = _require_strict_bool(zero_data_retention, "zero_data_retention")
    pii = _require_strict_bool(redact_pii, "redact_pii")

    effective_units = p_pdf if (pdf_flag and parser_on) else p_count
    per_unit = 1 + 4 * j_cnt + (1 if zdr else 0) + (4 if pii else 0)
    return effective_units * per_unit


def evaluate_firecrawl_research_index_vs_scrape(
    endpoint: str,
    daily_index_calls_used: int,
    available_paid_credits: int,
    sources: Optional[Sequence[str]] = None,
    categories: Optional[Sequence[str]] = None,
    pages: int = 1,
    is_pdf: bool = False,
    pdf_pages: int = 1,
    pdf_parser_enabled: bool = True,
    json_addons: int = 0,
    zero_data_retention: bool = False,
    redact_pii: bool = False,
    enforce_lock80: bool = True,
) -> FirecrawlIndexOrScrapeDecision:
    """Evaluate Firecrawl Research/Gov/Alexandria zero-credit index vs billed `/v2/scrape` (CX-9)."""
    if not isinstance(endpoint, str) or not endpoint.strip():
        raise ValueError("endpoint must be a non-empty str")
    idx_used = _require_strict_nonneg_int(daily_index_calls_used, "daily_index_calls_used")
    avail_cr = _require_strict_nonneg_int(available_paid_credits, "available_paid_credits")
    lock80 = _require_strict_bool(enforce_lock80, "enforce_lock80")

    norm = endpoint.strip().lower().rstrip("/")
    src_tuple = tuple(s.strip().lower() for s in sources) if sources is not None else ()
    cat_tuple = tuple(c.strip().lower() for c in categories) if categories is not None else ()

    is_free_index = (norm in FIRECRAWL_FREE_INDEX_ENDPOINTS) or (
        norm == "/v2/search" and len(src_tuple) == 1 and src_tuple[0] == "alexandria" and len(cat_tuple) == 0
    )

    if is_free_index:
        daily_cap = FIRECRAWL_INDEX_LOCK80_DAILY if lock80 else FIRECRAWL_INDEX_DAILY_LIMIT
        rpm_cap = FIRECRAWL_GOV_RPM if norm == "/v2/search/gov" else FIRECRAWL_RESEARCH_RPM
        if idx_used >= daily_cap:
            code = "BLOCKED_INDEX_DAILY_LOCK80" if lock80 else "BLOCKED_INDEX_DAILY_LIMIT_1000"
            return FirecrawlIndexOrScrapeDecision(False, norm, code, 0, 0, rpm_cap)
        return FirecrawlIndexOrScrapeDecision(True, norm, "OK_ZERO_CREDIT_INDEX", 0, 1, rpm_cap)

    if norm in ("/v2/scrape", "/v2/crawl"):
        cost = compute_firecrawl_scrape_page_credits(
            pages=pages,
            is_pdf=is_pdf,
            pdf_pages=pdf_pages,
            pdf_parser_enabled=pdf_parser_enabled,
            json_addons=json_addons,
            zero_data_retention=zero_data_retention,
            redact_pii=redact_pii,
        )
        if cost > avail_cr:
            return FirecrawlIndexOrScrapeDecision(
                False, norm, "BLOCKED_SCRAPE_CREDITS_INSUFFICIENT", cost, 0, 100
            )
        return FirecrawlIndexOrScrapeDecision(True, norm, "OK_BILLED_SCRAPE", cost, 0, 100)

    if norm == "/v2/search":
        res_units = _require_strict_pos_int(pages, "pages")
        cost = 2 * ((res_units + 9) // 10)
        if cost > avail_cr:
            return FirecrawlIndexOrScrapeDecision(
                False, norm, "BLOCKED_SEARCH_CREDITS_INSUFFICIENT", cost, 0, 100
            )
        reason = (
            "OK_BILLED_RESEARCH_CATEGORY_SEARCH"
            if "research" in cat_tuple
            else "OK_BILLED_WEB_SEARCH"
        )
        return FirecrawlIndexOrScrapeDecision(True, norm, reason, cost, 0, 100)

    return FirecrawlIndexOrScrapeDecision(False, norm, "UNSUPPORTED_ENDPOINT", 0, 0, 0)


def reconcile_firecrawl_v2_agent_settlement(
    escrowed_credits: int,
    status: str,
    reported_credits_used: int,
    stop_reason: Optional[str] = None,
    has_partial: bool = False,
    partial_schema_valid: bool = False,
) -> FirecrawlAgentSettlement:
    """Reconcile `/v2/agent` pre-dispatch `maxCredits` escrow against final settlement (CX-10)."""
    escrow = _require_strict_pos_int(escrowed_credits, "escrowed_credits")
    used = _require_strict_nonneg_int(reported_credits_used, "reported_credits_used")
    has_p = _require_strict_bool(has_partial, "has_partial")
    valid_p = _require_strict_bool(partial_schema_valid, "partial_schema_valid")
    if not isinstance(status, str) or not status.strip():
        raise ValueError("status must be a non-empty str")

    st = status.strip().lower()
    sr = stop_reason.strip().lower() if isinstance(stop_reason, str) else ""

    if st == "failed" and sr == "credit_limit_reached":
        return FirecrawlAgentSettlement(
            escrowed_credits=escrow,
            billed_credits=0,
            refunded_credits=escrow,
            overbill_credits=used if used > 0 else 0,
            accept_partial=bool(has_p and valid_p),
            reason_code="REFUNDED_CREDIT_LIMIT_REACHED",
        )

    if st == "completed":
        if used > escrow:
            return FirecrawlAgentSettlement(
                escrowed_credits=escrow,
                billed_credits=escrow,
                refunded_credits=0,
                overbill_credits=used - escrow,
                accept_partial=True,
                reason_code="AGENT_OVERBILL_ANOMALY",
            )
        return FirecrawlAgentSettlement(
            escrowed_credits=escrow,
            billed_credits=used,
            refunded_credits=escrow - used,
            overbill_credits=0,
            accept_partial=True,
            reason_code="SETTLED_COMPLETED",
        )

    if used == 0:
        return FirecrawlAgentSettlement(
            escrowed_credits=escrow,
            billed_credits=0,
            refunded_credits=escrow,
            overbill_credits=0,
            accept_partial=bool(has_p and valid_p),
            reason_code="REFUNDED_FAILED_RUN",
        )

    capped = min(escrow, used)
    return FirecrawlAgentSettlement(
        escrowed_credits=escrow,
        billed_credits=capped,
        refunded_credits=escrow - capped,
        overbill_credits=max(0, used - escrow),
        accept_partial=bool(has_p and valid_p),
        reason_code="SETTLED_PARTIAL_FAILURE",
    )


def _parse_hhmm_24(token: str) -> Optional[Tuple[int, int]]:
    parts = token.strip().split(":")
    if len(parts) != 2 or not parts[0].isdigit() or not parts[1].isdigit():
        return None
    hh = int(parts[0])
    mm = int(parts[1])
    if 0 <= hh <= 23 and 0 <= mm <= 59:
        return hh, mm
    return None


def _parse_12h_clock(time_tok: str, ampm_tok: str) -> Optional[Tuple[int, int]]:
    hm = _parse_hhmm_24(time_tok)
    if hm is None:
        return None
    hh, mm = hm
    if hh < 1 or hh > 12:
        return None
    ap = ampm_tok.strip().upper()
    if ap == "AM":
        hh24 = 0 if hh == 12 else hh
    elif ap == "PM":
        hh24 = 12 if hh == 12 else hh + 12
    else:
        return None
    return hh24, mm


def parse_quota_reset_epoch_s(
    reset_text: Optional[str],
    now_epoch_s: int,
    tz_offset_minutes: int = 0,
    safety_buffer_s: int = 90,
    fallback_s: int = 3600,
) -> ParsedQuotaReset:
    """Parse `sifirlanma_metni` into UTC epoch seconds + safety buffer (TRT-940FE6FA)."""
    now_s = _require_strict_nonneg_int(now_epoch_s, "now_epoch_s")
    tz_min = _require_strict_int(tz_offset_minutes, "tz_offset_minutes")
    buf_s = _require_strict_nonneg_int(safety_buffer_s, "safety_buffer_s")
    fb_s = _require_strict_pos_int(fallback_s, "fallback_s")
    if tz_min < -840 or tz_min > 840:
        raise ValueError("tz_offset_minutes must lie in [-840, 840]")

    if not isinstance(reset_text, str) or not reset_text.strip():
        return ParsedQuotaReset(now_s + fb_s, now_s + fb_s, False, "FALLBACK_EMPTY")

    raw = " ".join(reset_text.strip().split())
    low = raw.lower()
    tz_obj = timezone(timedelta(minutes=tz_min))
    now_local = datetime.fromtimestamp(now_s, tz=tz_obj)
    now_utc = datetime.fromtimestamp(now_s, tz=timezone.utc)

    if raw.isdigit() and len(raw) >= 10:
        ep = int(raw)
        target = max(now_s, ep)
        return ParsedQuotaReset(target + buf_s, target, True, "UNIX_EPOCH")

    if len(raw) >= 19 and raw[4] == "-" and raw[7] == "-":
        iso_cand = raw
        if iso_cand.upper().endswith(" UTC"):
            iso_cand = iso_cand[:-4].strip() + "+00:00"
        elif iso_cand.endswith("Z") or iso_cand.endswith("z"):
            iso_cand = iso_cand[:-1] + "+00:00"
        try:
            dt_iso = datetime.fromisoformat(iso_cand)
            if dt_iso.tzinfo is None:
                dt_iso = dt_iso.replace(tzinfo=timezone.utc)
            ep_iso = int(dt_iso.timestamp())
            target = max(now_s, ep_iso)
            return ParsedQuotaReset(target + buf_s, target, True, "ISO8601_UTC")
        except ValueError:
            pass

    tokens = raw.split(" ")

    if len(tokens) == 2 and tokens[1].upper() == "UTC":
        hm = _parse_hhmm_24(tokens[0])
        if hm is not None:
            cand = now_utc.replace(hour=hm[0], minute=hm[1], second=0, microsecond=0)
            ep = int(cand.timestamp())
            if ep <= now_s:
                ep = int((cand + timedelta(days=1)).timestamp())
            return ParsedQuotaReset(ep + buf_s, ep, True, "HHMM_UTC")

    if len(tokens) == 4 and tokens[0].lower() == "resets" and tokens[1].lower() == "at":
        hm12 = _parse_12h_clock(tokens[2], tokens[3])
        if hm12 is not None:
            cand = now_local.replace(hour=hm12[0], minute=hm12[1], second=0, microsecond=0)
            ep = int(cand.timestamp())
            if ep <= now_s:
                ep = int((cand + timedelta(days=1)).timestamp())
            return ParsedQuotaReset(ep + buf_s, ep, True, "RESETS_AT_12H")

    if (
        len(tokens) == 6
        and tokens[0].lower() == "resets"
        and tokens[3].lower() == "at"
        and tokens[1][:3].lower() in _MONTH_ABBR_TO_NUM
        and tokens[2].rstrip(",").isdigit()
    ):
        mon = _MONTH_ABBR_TO_NUM[tokens[1][:3].lower()]
        day = int(tokens[2].rstrip(","))
        hm12 = _parse_12h_clock(tokens[4], tokens[5])
        if hm12 is not None:
            for yr in (now_local.year, now_local.year + 1):
                try:
                    cand = datetime(yr, mon, day, hm12[0], hm12[1], 0, tzinfo=tz_obj)
                except ValueError:
                    continue
                ep = int(cand.timestamp())
                if ep > now_s - 86400:
                    target = max(now_s, ep)
                    return ParsedQuotaReset(target + buf_s, target, True, "RESETS_MON_DAY_12H")

    if len(tokens) == 2 and "." in tokens[0]:
        dm = tokens[0].split(".")
        hm = _parse_hhmm_24(tokens[1])
        if len(dm) == 2 and dm[0].isdigit() and dm[1].isdigit() and hm is not None:
            day_i, mon_i = int(dm[0]), int(dm[1])
            for yr in (now_local.year, now_local.year + 1):
                try:
                    cand = datetime(yr, mon_i, day_i, hm[0], hm[1], 0, tzinfo=tz_obj)
                except ValueError:
                    continue
                ep = int(cand.timestamp())
                if ep > now_s - 86400:
                    target = max(now_s, ep)
                    return ParsedQuotaReset(target + buf_s, target, True, "DDMM_HHMM")

    rel_tokens = tokens[1:] if (len(tokens) >= 2 and low.startswith("in ")) else tokens
    if rel_tokens:
        total_rel = 0
        ok_rel = True
        for rt in rel_tokens:
            rl = rt.lower()
            if len(rl) >= 2 and rl[:-1].isdigit() and rl[-1] in ("h", "m", "s"):
                num = int(rl[:-1])
                mult = 3600 if rl[-1] == "h" else (60 if rl[-1] == "m" else 1)
                total_rel += num * mult
            else:
                ok_rel = False
                break
        if ok_rel and total_rel > 0:
            ep = now_s + total_rel
            return ParsedQuotaReset(ep + buf_s, ep, True, "RELATIVE_DURATION")

    return ParsedQuotaReset(now_s + fb_s, now_s + fb_s, False, "FALLBACK_UNPARSED")


def step_quota_vs_infra_state(
    state: WorkerCounterState,
    outcome_kind: str,
    now_epoch_s: int,
    reset_text: Optional[str] = None,
    tz_offset_minutes: int = 0,
    safety_buffer_s: int = 90,
    fallback_s: int = 3600,
    max_infra_deneme: int = 8,
    sohbet_reroute_threshold: int = 2,
) -> WorkerCounterState:
    """Advance worker task counters with strict Quota vs Infra separation (TRT-AED6AF03)."""
    if not isinstance(state, WorkerCounterState):
        raise TypeError("state must be WorkerCounterState")
    now_s = _require_strict_nonneg_int(now_epoch_s, "now_epoch_s")
    max_inf = _require_strict_pos_int(max_infra_deneme, "max_infra_deneme")
    reroute_th = _require_strict_pos_int(sohbet_reroute_threshold, "sohbet_reroute_threshold")
    if not isinstance(outcome_kind, str):
        raise TypeError("outcome_kind must be str")

    kind = outcome_kind.strip().upper()
    if kind == "KOTA_SINIR_DOLU":
        parsed = parse_quota_reset_epoch_s(
            reset_text=reset_text,
            now_epoch_s=now_s,
            tz_offset_minutes=tz_offset_minutes,
            safety_buffer_s=safety_buffer_s,
            fallback_s=fallback_s,
        )
        return WorkerCounterState(
            status="BEKLIYOR_KOTA",
            dispatch_mode=state.dispatch_mode,
            infra_deneme=state.infra_deneme,
            kota_bekleme=state.kota_bekleme + 1,
            sohbet_reddi=state.sohbet_reddi,
            next_not_before_s=parsed.scheduled_epoch_s,
        )

    if kind == "MODEL_REDDI_SOHBET":
        new_sohbet = state.sohbet_reddi + 1
        new_mode = "ARGON_TASK" if new_sohbet >= reroute_th else state.dispatch_mode
        return WorkerCounterState(
            status="BEKLIYOR",
            dispatch_mode=new_mode,
            infra_deneme=state.infra_deneme,
            kota_bekleme=state.kota_bekleme,
            sohbet_reddi=new_sohbet,
            next_not_before_s=now_s + 30,
        )

    if kind == "INFRA_HATA":
        new_inf = state.infra_deneme + 1
        new_status = "ELLE_INCELEME" if new_inf >= max_inf else "BEKLIYOR"
        backoff_s = min(3600, 60 * (1 << min(6, state.infra_deneme)))
        return WorkerCounterState(
            status=new_status,
            dispatch_mode=state.dispatch_mode,
            infra_deneme=new_inf,
            kota_bekleme=state.kota_bekleme,
            sohbet_reddi=state.sohbet_reddi,
            next_not_before_s=now_s + backoff_s,
        )

    if kind == "BASARILI":
        return WorkerCounterState(
            status="TAMAMLANDI",
            dispatch_mode=state.dispatch_mode,
            infra_deneme=0,
            kota_bekleme=state.kota_bekleme,
            sohbet_reddi=0,
            next_not_before_s=now_s,
        )

    raise ValueError(f"Unsupported outcome_kind: {outcome_kind!r}")


def run_quota_reset_and_index_cliff_crn(n_seeds: int = 200) -> Dict[str, object]:
    """Run paired 200-seed Common Random Numbers evaluation across CX-9, CX-10, and TRT fixes."""
    seeds = _require_strict_pos_int(n_seeds, "n_seeds")
    naive_false_manual_review = 0
    guarded_false_manual_review = 0
    naive_premature_polls = 0
    guarded_premature_polls = 0
    naive_academic_credits = 0
    guarded_academic_credits = 0
    naive_agent_locked_escrow = 0
    guarded_agent_locked_escrow = 0

    base_now = 1796306400  # 2026-12-03T14:00:00Z
    for s in range(seeds):
        rng = random.Random(20261203 + s)

        init_inf = rng.randint(1, 6)
        reset_delay_s = rng.randint(4200, 18000)
        actual_reset_s = base_now + reset_delay_s
        dt_reset = datetime.fromtimestamp(actual_reset_s, tz=timezone.utc)
        reset_str = f"{dt_reset.hour:02d}:{dt_reset.minute:02d} UTC"

        t_naive = base_now
        inf_naive = init_inf
        while t_naive < actual_reset_s and inf_naive < 8:
            inf_naive += 1
            t_naive += 3600
            if t_naive < actual_reset_s:
                naive_premature_polls += 1
        if inf_naive >= 8:
            naive_false_manual_review += 1

        st = WorkerCounterState("BEKLIYOR", "SOHBET", init_inf, 0, 0, base_now)
        st = step_quota_vs_infra_state(st, "KOTA_SINIR_DOLU", base_now, reset_text=reset_str)
        if st.next_not_before_s < actual_reset_s:
            guarded_premature_polls += 1
        if st.status == "ELLE_INCELEME":
            guarded_false_manual_review += 1

        pdf_len = rng.randint(8, 22)
        naive_academic_credits += 1 + compute_firecrawl_scrape_page_credits(
            pages=1, is_pdf=True, pdf_pages=pdf_len, pdf_parser_enabled=True
        )
        d_idx = evaluate_firecrawl_research_index_vs_scrape(
            endpoint="/v2/search/research/papers",
            daily_index_calls_used=rng.randint(0, 790),
            available_paid_credits=500,
        )
        d_pdf = evaluate_firecrawl_research_index_vs_scrape(
            endpoint="/v2/scrape",
            daily_index_calls_used=0,
            available_paid_credits=500,
            is_pdf=True,
            pdf_pages=pdf_len,
            pdf_parser_enabled=False,
        )
        guarded_academic_credits += d_idx.billed_credits + d_pdf.billed_credits

        cap = 80
        if rng.random() < 0.35:
            naive_agent_locked_escrow += cap
            sett = reconcile_firecrawl_v2_agent_settlement(
                escrowed_credits=cap,
                status="failed",
                reported_credits_used=0,
                stop_reason="credit_limit_reached",
                has_partial=True,
                partial_schema_valid=True,
            )
            guarded_agent_locked_escrow += sett.billed_credits

    return {
        "seeds": seeds,
        "naive_false_manual_review_tasks": naive_false_manual_review,
        "guarded_false_manual_review_tasks": guarded_false_manual_review,
        "naive_premature_polls": naive_premature_polls,
        "guarded_premature_polls": guarded_premature_polls,
        "naive_academic_credits_total": naive_academic_credits,
        "guarded_academic_credits_total": guarded_academic_credits,
        "naive_agent_phantom_billed_credits": naive_agent_locked_escrow,
        "guarded_agent_phantom_billed_credits": guarded_agent_locked_escrow,
    }
