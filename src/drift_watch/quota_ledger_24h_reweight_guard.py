# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""24-hour quota-ledger failure-cliff reweighter and missing-table PG17 fallback guard.

Prevents two production failure modes in multi-provider free-tier LLM routing:
1. `UndefinedTable` crashes when `public.alplab_konu5_kota_durum` DDL migration
   is still pending in queue: checks `SELECT to_regclass(...)` first and falls
   back deterministically to `alplab_runtime.quota_ledger` 24h/7d aggregates.
2. Stale 7-day Beta-posterior inertia when a provider's live 24-hour HTTP 429
   quota failure rate spikes above `30.00%` (`3 * (s24 + f24) < 10 * f24` with
   `s24 + f24 >= 10`): applies a deterministic `4,500 bps` hazard down-rank so
   healthy overflow arms (`0.00%` 24h error) strictly dominate degraded arms.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

from .openrouter_substitution_overflow_guard import openrouter_shared_free_rpd_cap

PENALTY_24H_CLIFF_BPS: int = 4500
MIN_24H_SAMPLE_FOR_CLIFF: int = 10


@dataclass(frozen=True)
class ProviderLedgerWindow:
    provider: str
    quality_bps: int
    headroom_bps: int
    successes_24h: int
    failures_24h: int
    successes_7d: int
    failures_7d: int
    billing_quarantined: bool = False

    def posterior_7d_bps(self) -> int:
        num = 1 + max(0, self.successes_7d)
        den = 2 + max(0, self.successes_7d) + max(0, self.failures_7d)
        return (num * 10000) // den

    def error_rate_24h_pct(self) -> float:
        tot = max(0, self.successes_24h) + max(0, self.failures_24h)
        if tot == 0:
            return 0.0
        return round((100.0 * max(0, self.failures_24h)) / tot, 4)


def resolve_pg17_quota_source(table_regclass: Optional[str]) -> str:
    """Return primary table mode when present, else `quota_ledger_24h_fallback`."""
    if table_regclass is not None and str(table_regclass).strip() != "":
        return "kota_durum_table"
    return "quota_ledger_24h_fallback"


def exceeds_30pct_24h_cliff(successes_24h: int, failures_24h: int) -> bool:
    """True iff `s24 + f24 >= 10` and `f24 / (s24 + f24) > 0.30`."""
    s24 = max(0, int(successes_24h))
    f24 = max(0, int(failures_24h))
    tot = s24 + f24
    return tot >= MIN_24H_SAMPLE_FOR_CLIFF and (3 * tot < 10 * f24)


def beta_posterior_healthy(successes_7d: int, failures_7d: int) -> bool:
    """True iff `Beta(1 + s7d, 1 + f7d)` posterior mean is at least `0.20`."""
    s7 = max(0, int(successes_7d))
    f7 = max(0, int(failures_7d))
    return (2 + s7 + f7) <= 5 * (1 + s7)


def base_whittle_score_bps(quality_bps: int, rel_7d_bps: int, headroom_bps: int) -> int:
    """Compute integer Whittle score in `[0, 10000]` bps."""
    q = max(0, int(quality_bps))
    r = max(0, int(rel_7d_bps))
    h = max(0, int(headroom_bps))
    return (3 * q + 3 * r + 4 * h) // 10


def score_window_with_24h_guard(arm: ProviderLedgerWindow) -> Tuple[bool, int, str]:
    """Evaluate eligibility and 24h-cliff-penalized Whittle score in bps."""
    if arm.billing_quarantined:
        return False, -100000, "BILLING_QUARANTINE_402"
    if not beta_posterior_healthy(arm.successes_7d, arm.failures_7d):
        return False, -100000, "BETA_POSTERIOR_QUARANTINE"
    base = base_whittle_score_bps(arm.quality_bps, arm.posterior_7d_bps(), arm.headroom_bps)
    if exceeds_30pct_24h_cliff(arm.successes_24h, arm.failures_24h):
        return True, max(0, base - PENALTY_24H_CLIFF_BPS), "DEGRADED_24H_OVER_30PCT"
    return True, base, "ELIGIBLE"


def rank_overflow_windows(arms: Sequence[ProviderLedgerWindow]) -> List[Dict[str, Any]]:
    """Rank provider arms descending by `(eligible, score_bps)`."""
    ranked: List[Dict[str, Any]] = []
    for arm in arms:
        ok, score, status = score_window_with_24h_guard(arm)
        ranked.append(
            {
                "provider": arm.provider,
                "eligible": ok,
                "score_bps": score,
                "status": status,
                "error_rate_24h_pct": arm.error_rate_24h_pct(),
                "posterior_7d_bps": arm.posterior_7d_bps(),
            }
        )
    ranked.sort(key=lambda r: (1 if r["eligible"] else 0, int(r["score_bps"])), reverse=True)
    return ranked


def load_windows_with_pg17_fallback(
    conn: Any,
    table_name: str = "public.alplab_konu5_kota_durum",
    default_meta: Optional[Mapping[str, Tuple[int, int]]] = None,
) -> Tuple[str, List[ProviderLedgerWindow]]:
    """Read primary state table when present, otherwise aggregate `alplab_runtime.quota_ledger`."""
    meta = dict(
        default_meta
        or {
            "groq": (8800, 9200),
            "openrouter": (8600, 9500),
            "sambanova": (8900, 10000),
            "claude": (9600, 8500),
        }
    )
    cur = conn.cursor()
    cur.execute("SELECT to_regclass(%s)", (table_name,))
    reg_row = cur.fetchone()
    reg_val = reg_row[0] if reg_row else None
    mode = resolve_pg17_quota_source(reg_val)

    if mode == "kota_durum_table":
        rows = None
        try:
            cur.execute("SAVEPOINT dw_kota_durum_11col")
            cur.execute(
                """
                SELECT provider, quality_bps, rpd_limit, rpd_used, successes_7d, failures_7d, billing_quarantined,
                       successes_24h, quota_429_24h, all_time_credits_micro_usd, model_id
                FROM public.alplab_konu5_kota_durum
                ORDER BY provider
                """
            )
            rows = cur.fetchall()
            cur.execute("RELEASE SAVEPOINT dw_kota_durum_11col")
        except Exception:
            try:
                cur.execute("ROLLBACK TO SAVEPOINT dw_kota_durum_11col")
            except Exception:
                pass
            cur.execute(
                """
                SELECT provider, quality_bps, rpd_limit, rpd_used, successes_7d, failures_7d, billing_quarantined
                FROM public.alplab_konu5_kota_durum
                ORDER BY provider
                """
            )
            rows = cur.fetchall()
        out: List[ProviderLedgerWindow] = []
        for r in rows:
            prov_name = str(r[0])
            raw_lim = 1 if r[2] is None else int(r[2])
            lim = max(1, raw_lim)
            if len(r) >= 10 and r[9] is not None and prov_name == "openrouter":
                model_tag = str(r[10]) if (len(r) >= 11 and r[10] is not None) else ":free"
                if model_tag.endswith(":free"):
                    lim = max(1, min(lim, openrouter_shared_free_rpd_cap(max(0, int(r[9])))))
            used = max(0, 0 if r[3] is None else int(r[3]))
            hr_bps = max(0, ((lim - min(lim, used)) * 10000) // lim)
            s7 = 0 if r[4] is None else int(r[4])
            f7 = 0 if r[5] is None else int(r[5])
            s24 = int(r[7]) if (len(r) >= 9 and r[7] is not None) else s7
            f24 = int(r[8]) if (len(r) >= 9 and r[8] is not None) else f7
            out.append(
                ProviderLedgerWindow(
                    provider=prov_name,
                    quality_bps=0 if r[1] is None else int(r[1]),
                    headroom_bps=hr_bps,
                    successes_24h=s24,
                    failures_24h=f24,
                    successes_7d=s7,
                    failures_7d=f7,
                    billing_quarantined=bool(r[6]),
                )
            )
        return mode, out

    cur.execute(
        """
        SELECT provider,
               COUNT(*) FILTER (WHERE status = 'complete' AND created_at >= NOW() - INTERVAL '24 hours') AS s24,
               COUNT(*) FILTER (WHERE status = 'failed' AND created_at >= NOW() - INTERVAL '24 hours') AS f24,
               COUNT(*) FILTER (WHERE status = 'complete' AND created_at >= NOW() - INTERVAL '7 days') AS s7,
               COUNT(*) FILTER (WHERE status = 'failed' AND created_at >= NOW() - INTERVAL '7 days') AS f7
        FROM alplab_runtime.quota_ledger
        WHERE provider IN ('groq', 'openrouter', 'sambanova', 'claude')
        GROUP BY provider
        ORDER BY provider
        """
    )
    out = []
    for r in cur.fetchall():
        prov = str(r[0])
        q_bps, hr_bps = meta.get(prov, (8500, 9000))
        out.append(
            ProviderLedgerWindow(
                provider=prov,
                quality_bps=q_bps,
                headroom_bps=hr_bps,
                successes_24h=int(r[1]),
                failures_24h=int(r[2]),
                successes_7d=int(r[3]),
                failures_7d=int(r[4]),
            )
        )
    return mode, out


__all__ = [
    "MIN_24H_SAMPLE_FOR_CLIFF",
    "PENALTY_24H_CLIFF_BPS",
    "ProviderLedgerWindow",
    "base_whittle_score_bps",
    "beta_posterior_healthy",
    "exceeds_30pct_24h_cliff",
    "load_windows_with_pg17_fallback",
    "rank_overflow_windows",
    "resolve_pg17_quota_source",
    "score_window_with_24h_guard",
]
