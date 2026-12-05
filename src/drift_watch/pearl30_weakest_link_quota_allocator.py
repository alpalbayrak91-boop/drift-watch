#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Series-System Weakest-Link Quota Allocator with Lock-80 Reserve Guard.

Models multi-factor external evaluation / submission pipelines (e.g., 30/month
chart generation quota with per-target 10-submission ceiling) where approval
probability factors multiplicatively across m independent requirements.

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye,
ORCID 0009-0008-9737-4477
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys


def allocate_pearl30_weakest_link(
    contests: tuple[tuple[str, int, int, int, tuple[int, ...], int], ...],
    monthly_cap: int,
    monthly_used: int,
    per_contest_cap: int,
    lock_pct: int,
) -> tuple[int, int, tuple[tuple[str, int, int, int, int], ...]]:
    """Pure-AST zero-global (`co_names == ()`) weakest-link quota allocator.

    Each contest tuple is:
        (contest_id, prize_usd, contest_used, hours_to_close, factor_bps, lift_bps)
    Returns:
        (active_ceiling, remaining_slots, selected_allocations)
    where each selected allocation is:
        (contest_id, weakest_idx, old_weakest_bps, new_weakest_bps, marginal_ev_millicents)
    """
    if monthly_cap <= 0 or lock_pct <= 0 or lock_pct > 100 or per_contest_cap <= 0:
        return (0, 0, ())

    active_ceiling = (monthly_cap * lock_pct) // 100
    if monthly_used >= active_ceiling:
        return (active_ceiling, 0, ())
    remaining_slots = active_ceiling - monthly_used

    sorted_cands = ()
    for cid, prize_usd, c_used, hrs_left, factors, lift_bps in contests:
        if prize_usd <= 0 or c_used < 0 or c_used >= per_contest_cap:
            continue
        if hrs_left <= 1 or lift_bps <= 0 or factors == ():
            continue

        weak_idx = 0
        weak_val = 10001
        valid = True
        j = 0
        for fv in factors:
            if fv < 0 or fv > 10000:
                valid = False
                break
            if fv < weak_val:
                weak_val = fv
                weak_idx = j
            j += 1
        if not valid or weak_val >= 10000:
            continue

        new_weak = weak_val + lift_bps
        if new_weak > 10000:
            new_weak = 10000
        eff_lift = new_weak - weak_val
        if eff_lift <= 0:
            continue

        rest_prod = 1
        scale_den = 10000
        j = 0
        for fv in factors:
            if j != weak_idx:
                rest_prod *= fv
                scale_den *= 10000
            j += 1

        marginal_millicents = (prize_usd * 100000 * eff_lift * rest_prod) // scale_den
        if marginal_millicents <= 0:
            continue

        entry = (-marginal_millicents, hrs_left, cid, weak_idx, weak_val, new_weak, marginal_millicents)
        pos = 0
        for existing in sorted_cands:
            if existing <= entry:
                pos += 1
            else:
                break
        sorted_cands = sorted_cands[:pos] + (entry,) + sorted_cands[pos:]

    chosen = ()
    for item in sorted_cands[:remaining_slots]:
        chosen = chosen + ((item[2], item[3], item[4], item[5], item[6]),)

    return (active_ceiling, remaining_slots, chosen)


def main() -> int:
    raw = Path(__file__).read_bytes()
    assert raw.count(bytes([36])) == 0
    assert allocate_pearl30_weakest_link.__code__.co_names == ()
    sample = (
        ("TARGET_A", 2000, 1, 337, (9600, 9500, 9200, 5500, 9000), 3100),
        ("TARGET_B", 2000, 1, 169, (9500, 9200, 9000, 5800, 8800), 2600),
        ("TARGET_HOLD", 2000, 1, 361, (9500, 6800, 9000, 6400, 6600), 400),
        ("TARGET_CLOSING", 2000, 1, 0, (9200, 7400, 9400, 9400), 1500),
    )
    cap, rem, sel = allocate_pearl30_weakest_link(sample, 30, 16, 10, 80)
    print(
        json.dumps(
            {
                "status": "PASS",
                "sha256": hashlib.sha256(raw).hexdigest(),
                "co_names": list(allocate_pearl30_weakest_link.__code__.co_names),
                "active_ceiling": cap,
                "remaining_slots": rem,
                "selected": sel,
            }
        )
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
