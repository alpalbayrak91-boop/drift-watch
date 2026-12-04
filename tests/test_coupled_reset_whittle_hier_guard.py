# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""IS-AMAHMUT-C22B7E: CoupledResetWhittle Hiyerarsik Kota Motoru Birim Testleri.

Hem izole dizinde (konu5/komutan_dalga_20261204_00) hem de drift-watch paketi icinde
(src/drift_watch/coupled_reset_whittle_hier_guard.py) sifir ek ayar ile calisir.
KURAL-3 ZORUNLU: Sifir ASCII-36 karakteri; tum parasal birimler yalniz USD / micro_usd.
"""

from __future__ import annotations

import importlib.util
import math
import pathlib
import sys
import types
import unittest

_HERE = pathlib.Path(__file__).resolve().parent
_CANDIDATE_SRC = _HERE.parent / 'src'

try:
    import drift_watch.coupled_reset_whittle_hier_guard as _crw_mod  # noqa: F401
except ModuleNotFoundError:
    if (_CANDIDATE_SRC / 'drift_watch' / 'coupled_reset_whittle_hier_guard.py').is_file():
        sys.path.insert(0, str(_CANDIDATE_SRC))
        import drift_watch.coupled_reset_whittle_hier_guard as _crw_mod  # noqa: F401
    else:
        _LOCAL_MOD = _HERE / 'coupled_reset_whittle_hier_guard.py'
        if 'drift_watch' not in sys.modules:
            _pkg = types.ModuleType('drift_watch')
            _pkg.__path__ = [str(_HERE)]  # type: ignore[attr-defined]
            sys.modules['drift_watch'] = _pkg
        _spec = importlib.util.spec_from_file_location(
            'drift_watch.coupled_reset_whittle_hier_guard',
            _LOCAL_MOD,
        )
        if _spec is None or _spec.loader is None:
            raise ImportError(f'Modul yuklenemedi: {_LOCAL_MOD}')
        _loaded = importlib.util.module_from_spec(_spec)
        sys.modules['drift_watch.coupled_reset_whittle_hier_guard'] = _loaded
        _spec.loader.exec_module(_loaded)

from drift_watch.coupled_reset_whittle_hier_guard import (
    CoupledResetWhittleEngine,
    DAY_WINDOW_MS,
    HARD_CAP_CIRCUIT_OPEN_BPS,
    MINUTE_WINDOW_MS,
    WEYL_DAY_STEP_MS,
    WEYL_MINUTE_STEP_MS,
    build_default_hierarchy,
    compute_weyl_phase_offset_ms,
    run_480h_coupled_reset_monte_carlo,
    verify_pr15_window_rollover_fix,
)


class TestCoupledResetWhittleHierGuard(unittest.TestCase):
    """CoupledResetWhittleEngine yapisal, KURAL-3, PR #15 ve 480s CRN dogrulama testleri."""

    def test_01_kural3_zero_ascii36_hygiene(self) -> None:
        candidate_paths = (
            _HERE / 'coupled_reset_whittle_hier_guard.py',
            _HERE.parent / 'src' / 'drift_watch' / 'coupled_reset_whittle_hier_guard.py',
            _HERE / 'DriftWatchCoupledResetWhittleSoundness.lean',
            _HERE.parent / 'formal' / 'DriftWatchCoupledResetWhittleSoundness.lean',
            _HERE / 'test_coupled_reset_whittle_hier_guard.py',
        )
        inspected = 0
        for fpath in candidate_paths:
            if fpath.is_file():
                raw = fpath.read_bytes()
                self.assertNotIn(36, raw, f'KURAL-3 ihlali (ASCII 36): {fpath.name}')
                inspected += 1
        self.assertGreaterEqual(inspected, 3)

    def test_02_weyl_phase_desynchronization_zero_collision(self) -> None:
        self.assertEqual(math.gcd(WEYL_MINUTE_STEP_MS, MINUTE_WINDOW_MS), 1)
        self.assertEqual(math.gcd(WEYL_DAY_STEP_MS, DAY_WINDOW_MS), 1)
        min_offsets = [compute_weyl_phase_offset_ms(i, MINUTE_WINDOW_MS) for i in range(64)]
        day_offsets = [compute_weyl_phase_offset_ms(i, DAY_WINDOW_MS) for i in range(64)]
        self.assertEqual(len(set(min_offsets)), 64)
        self.assertEqual(len(set(day_offsets)), 64)
        for probe_ms in (0, 15_000, 60_000, 3_600_000, 86_400_000):
            hits = sum(1 for off in min_offsets[:8] if (probe_ms + off) % MINUTE_WINDOW_MS == 0)
            self.assertLessEqual(hits, 1)

    def test_03_pr15_advance_ms_idempotent_minute_and_day_rollover(self) -> None:
        res = verify_pr15_window_rollover_fix()
        self.assertTrue(res['idempotent_zero_ms'])
        self.assertTrue(res['minute_60000ms_rollover_ok'])
        self.assertTrue(res['day_86400000ms_rollover_ok'])
        self.assertEqual(len(set(res['unique_weyl_minute_offsets_ms'])), 8)

        parents, slots = build_default_hierarchy()
        eng = CoupledResetWhittleEngine(parents, slots, now_ms=1_796_342_400_000)
        with self.assertRaises(ValueError):
            eng.advance_ms(-1)

    def test_04_marginal_spillover_monotonicity_and_parent_conservation(self) -> None:
        parents, slots = build_default_hierarchy()
        eng = CoupledResetWhittleEngine(parents, slots, lambda_parent_bps=800, mu_sync_bps=500)
        for sid in ('slot_a0', 'slot_a1', 'slot_a2'):
            eng.get_slot(sid).age_hours = 8.0

        ev0 = eng.evaluate_slot('slot_a1', estimated_tokens=1_000)
        l0 = eng.reserve('slot_a0', estimated_tokens=1_000)
        self.assertIsNotNone(l0)
        ev1 = eng.evaluate_slot('slot_a1', estimated_tokens=1_000)
        self.assertGreater(ev1.marginal_spillover_bps, ev0.marginal_spillover_bps)
        self.assertLess(ev1.w_coupled_bps, ev0.w_coupled_bps)

        l1 = eng.reserve('slot_a1', estimated_tokens=1_000)
        self.assertIsNotNone(l1)
        # shared_rpm_limit == 2 doldugunda 3. kardes ust-havuz tavan kilidine takilir
        ev2 = eng.evaluate_slot('slot_a2', estimated_tokens=1_000)
        self.assertFalse(ev2.admissible)
        self.assertEqual(ev2.status, 'PARENT_RPM_CEILING_GUARD')
        self.assertIsNone(eng.reserve('slot_a2', estimated_tokens=1_000))

    def test_05_hard_cap_circuit_open_zero_card_overage(self) -> None:
        parents, slots = build_default_hierarchy()
        parents[0].hard_cap_micro_usd = 30_000
        parents[0].net_spend_micro_usd = 12_000
        eng = CoupledResetWhittleEngine(parents, slots)

        # Ilk 12,000 micro_usd rezervasyonu: 12,000 + 12,000 = 24,000 <= 30,000 (kabul)
        lease1 = eng.reserve('slot_a0', estimated_tokens=1_000, reserve_micro_usd=12_000)
        self.assertIsNotNone(lease1)
        # Eszamanli 2. kardes 12,000 micro_usd ister: 12,000 + 12,000 + 12,000 = 36,000 > 30,000
        ev_blocked = eng.evaluate_slot('slot_a1', estimated_tokens=1_000, reserve_micro_usd=12_000)
        self.assertFalse(ev_blocked.admissible)
        self.assertEqual(ev_blocked.status, 'HARD_CAP_CIRCUIT_OPEN')
        self.assertEqual(ev_blocked.w_coupled_bps, HARD_CAP_CIRCUIT_OPEN_BPS)
        self.assertIsNone(eng.reserve('slot_a1', estimated_tokens=1_000, reserve_micro_usd=12_000))

        assert lease1 is not None
        settled = eng.settle(lease1.lease_id, actual_tokens=1_000, http_status=200, actual_spend_micro_usd=12_000)
        self.assertEqual(settled['card_overage_micro_usd'], 0)
        self.assertEqual(eng.get_parent('parent_nat_ip_alpha').net_spend_micro_usd, 24_000)

    def test_06_480h_crn200_monte_carlo_dominance(self) -> None:
        mc = run_480h_coupled_reset_monte_carlo(n_seeds=200, horizon_hours=480, wave_concurrency=4)
        p0 = mc['policies']['P0_NAIVE_GREEDY']
        p1 = mc['policies']['P1_UNCOUPLED_WHITTLE']
        p2 = mc['policies']['P2_COUPLED_RESET_WHITTLE']
        cmp_metrics = mc['comparisons']

        self.assertEqual(p2['card_overage_usd'], 0.0)
        self.assertEqual(cmp_metrics['p2_card_overage_usd'], 0.0)
        self.assertEqual(p2['sibling_contagion_events'], 0.0)
        self.assertGreater(p2['net_utility_usd'], p1['net_utility_usd'])
        self.assertGreater(p2['net_utility_usd'], p0['net_utility_usd'])
        self.assertGreater(cmp_metrics['p2_vs_p1_http_429_reduction_pct'], 90.0)
        self.assertEqual(cmp_metrics['p2_vs_p1_contagion_reduction_pct'], 100.0)


if __name__ == '__main__':
    unittest.main(verbosity=2)
