# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit, property, AST-discipline, and CRN-500 tests for verifier_arena_quota_guard."""

from __future__ import annotations

import ast
import hashlib
import pathlib
import unittest

from drift_watch.verifier_arena_quota_guard import (
    BETTER_CODES_MAX_FILES,
    BETTER_CODES_MAX_FILE_BYTES,
    BETTER_CODES_MAX_TOTAL_BYTES,
    DELPHI_DEADLINE_EPOCH_UTC,
    DELPHI_PIGEONHOLE_MIN_MARKETS,
    DRIVENDATA_PHASE1_DEADLINE_EPOCH_UTC,
    KOALABEAR_PRIME,
    DelphiArenaLedger,
    audit_koalairs12_orbit_pencil_frontier,
    derive_delphi_idempotency_key,
    evaluate_better_codes_lean_bundle,
    evaluate_competition_data_firewall,
    exact_koalairs12_upper_score,
    run_crn500_verifier_arena_ablation,
    verifier_arena_zero_cash_gate_bps,
)


class TestVerifierArenaQuotaGuard(unittest.TestCase):
    def test_01_delphi_idempotency_key_deterministic_and_strict(self) -> None:
        sha = hashlib.sha256(b"evidence-bundle-1").hexdigest()
        k1 = derive_delphi_idempotency_key("agent-1", "mkt-alpha", "FOR", sha)
        k2 = derive_delphi_idempotency_key("agent-1", "mkt-alpha", "for", sha)
        self.assertEqual(k1, k2)
        self.assertEqual(len(k1), 64)
        with self.assertRaises(ValueError):
            derive_delphi_idempotency_key("agent-1", "mkt-alpha", "NEUTRAL", sha)
        with self.assertRaises(ValueError):
            derive_delphi_idempotency_key("agent-1", "mkt-alpha", "FOR", "badhex")

    def test_02_delphi_ledger_replay_polarity_lock_and_3slot_cap(self) -> None:
        ledger = DelphiArenaLedger()
        s1 = hashlib.sha256(b"doc-1").hexdigest()
        d1 = ledger.evaluate_and_record(
            agent_id="ag",
            market_id="m1",
            side="FOR",
            file_count=3,
            canonical_payload_sha256=s1,
            now_epoch_s=DELPHI_DEADLINE_EPOCH_UTC - 60,
        )
        self.assertTrue(d1.allowed)
        self.assertFalse(d1.is_idempotent_replay)
        self.assertEqual(d1.market_slots_used_after, 1)
        self.assertEqual(d1.min_extra_markets_for_leaderboard, DELPHI_PIGEONHOLE_MIN_MARKETS - 1)

        rep = ledger.evaluate_and_record(
            agent_id="ag",
            market_id="m1",
            side="FOR",
            file_count=3,
            canonical_payload_sha256=s1,
            now_epoch_s=DELPHI_DEADLINE_EPOCH_UTC - 50,
            explicit_idempotency_key=d1.idempotency_key,
        )
        self.assertTrue(rep.allowed)
        self.assertTrue(rep.is_idempotent_replay)
        self.assertEqual(rep.market_slots_used_after, 1)

        s_opp = hashlib.sha256(b"doc-opp").hexdigest()
        opp = ledger.evaluate_and_record(
            agent_id="ag",
            market_id="m1",
            side="AGAINST",
            file_count=1,
            canonical_payload_sha256=s_opp,
            now_epoch_s=DELPHI_DEADLINE_EPOCH_UTC - 40,
        )
        self.assertFalse(opp.allowed)
        self.assertEqual(opp.reason_code, "OPPOSITE_SIDE_SELF_CANCELLATION_BLOCKED")

        for idx in (2, 3):
            ok = ledger.evaluate_and_record(
                agent_id="ag",
                market_id="m1",
                side="FOR",
                file_count=2,
                canonical_payload_sha256=hashlib.sha256(f"doc-{idx}".encode()).hexdigest(),
                now_epoch_s=DELPHI_DEADLINE_EPOCH_UTC - 30,
            )
            self.assertTrue(ok.allowed)
        fourth = ledger.evaluate_and_record(
            agent_id="ag",
            market_id="m1",
            side="FOR",
            file_count=1,
            canonical_payload_sha256=hashlib.sha256(b"doc-4").hexdigest(),
            now_epoch_s=DELPHI_DEADLINE_EPOCH_UTC - 20,
        )
        self.assertFalse(fourth.allowed)
        self.assertEqual(fourth.reason_code, "MARKET_3_SLOT_HARD_CAP_REACHED")

    def test_03_delphi_deadline_and_fabricated_media_guards(self) -> None:
        ledger = DelphiArenaLedger()
        sha = hashlib.sha256(b"x").hexdigest()
        closed = ledger.evaluate_and_record(
            agent_id="ag",
            market_id="m2",
            side="FOR",
            file_count=1,
            canonical_payload_sha256=sha,
            now_epoch_s=DELPHI_DEADLINE_EPOCH_UTC,
        )
        self.assertFalse(closed.allowed)
        self.assertEqual(closed.reason_code, "CONTEST_CLOSED_POST_2026_12_11_1700Z")

        fab = ledger.evaluate_and_record(
            agent_id="ag",
            market_id="m2",
            side="FOR",
            file_count=1,
            canonical_payload_sha256=sha,
            now_epoch_s=DELPHI_DEADLINE_EPOCH_UTC - 100,
            contains_fabricated_media=True,
        )
        self.assertFalse(fab.allowed)
        self.assertEqual(fab.reason_code, "DISQUALIFYING_FABRICATED_MEDIA_BLOCKED")

    def test_04_better_codes_lean_envelope_and_elab_async(self) -> None:
        bundles = [1_088_337] * 12
        oom = evaluate_better_codes_lean_bundle(
            bundles, max_concurrent_imports=12, elab_async_false=False
        )
        self.assertFalse(oom.allowed)
        self.assertEqual(oom.reason_code, "CONCURRENT_IMPORT_RAM_EXCEEDS_24GIB")

        safe = evaluate_better_codes_lean_bundle(
            bundles, max_concurrent_imports=12, elab_async_false=True
        )
        self.assertTrue(safe.allowed)
        self.assertEqual(safe.peak_import_ram_mib, 3072)

        too_big = evaluate_better_codes_lean_bundle(
            [BETTER_CODES_MAX_FILE_BYTES + 1], max_concurrent_imports=1, elab_async_false=True
        )
        self.assertFalse(too_big.allowed)
        self.assertEqual(too_big.reason_code, "SINGLE_FILE_EXCEEDS_8MIB_CAP")

        too_total = evaluate_better_codes_lean_bundle(
            [6 * 1024 * 1024] * 3, max_concurrent_imports=1, elab_async_false=True
        )
        self.assertFalse(too_total.allowed)
        self.assertEqual(too_total.total_bytes, 18 * 1024 * 1024)
        self.assertGreater(too_total.total_bytes, BETTER_CODES_MAX_TOTAL_BYTES)
        self.assertLessEqual(len(bundles), BETTER_CODES_MAX_FILES)

    def test_05_proximity_koalairs12_orbit_pencil_unique_pareto_optimum(self) -> None:
        self.assertEqual(KOALABEAR_PRIME, 2130706433)
        self.assertEqual(exact_koalairs12_upper_score(139775), 11613)
        self.assertEqual(exact_koalairs12_upper_score(139503), 11649)

        audit = audit_koalairs12_orbit_pencil_frontier()
        opt = audit["unique_global_optimum"]
        assert isinstance(opt, dict)
        self.assertEqual(opt["block_size_b"], 512)
        self.assertEqual(opt["fibre_count_m"], 512)
        self.assertEqual(opt["selected_fibres_u"], 272)
        self.assertEqual(opt["prescribed_top_r"], 14)
        self.assertEqual(opt["agreement_card_t"], 139775)
        self.assertEqual(opt["unsafe_index"], 122369)
        self.assertEqual(opt["score_hundredths_bits"], 11613)

        obs = audit["b1024_u136_obstruction"]
        assert isinstance(obs, dict)
        self.assertEqual(obs["hypothetical_score_hundredths_bits"], 11546)
        self.assertLess(obs["margin_bits"], 0.0)
        self.assertGreater(obs["margin_bits"], -2.5)

    def test_06_competition_zero_retention_firewall(self) -> None:
        blocked_api = evaluate_competition_data_firewall(
            uses_third_party_retaining_api=True,
            uses_transductive_test_batch_stats=False,
            winner_code_license_spdx="MIT",
            daily_submissions_used=0,
            now_epoch_s=DRIVENDATA_PHASE1_DEADLINE_EPOCH_UTC - 3600,
        )
        self.assertFalse(blocked_api.allowed)
        self.assertEqual(blocked_api.reason_code, "HARD_BLOCK_THIRD_PARTY_DATA_RETENTION_API")

        ok = evaluate_competition_data_firewall(
            uses_third_party_retaining_api=False,
            uses_transductive_test_batch_stats=False,
            winner_code_license_spdx="MIT",
            daily_submissions_used=2,
            now_epoch_s=DRIVENDATA_PHASE1_DEADLINE_EPOCH_UTC - 3600,
        )
        self.assertTrue(ok.allowed)
        self.assertEqual(ok.remaining_daily_submissions_after, 0)

    def test_07_pure_ast_supermodular_gate_and_strict_types(self) -> None:
        with self.assertRaises(TypeError):
            verifier_arena_zero_cash_gate_bps(True, 80, 80, 80, 80, 80)
        self.assertEqual(verifier_arena_zero_cash_gate_bps(80, -1, 80, 80, 80, 80), -31000)
        self.assertEqual(verifier_arena_zero_cash_gate_bps(59, 80, 80, 80, 80, 80), -27000)
        self.assertEqual(verifier_arena_zero_cash_gate_bps(60, 60, 60, 60, 60, 60), 64500)

        a1, a2, b1, b2 = 65, 88, 70, 95
        d_hi = verifier_arena_zero_cash_gate_bps(a2, b2, 75, 80, 85, 90) - verifier_arena_zero_cash_gate_bps(
            a1, b2, 75, 80, 85, 90
        )
        d_lo = verifier_arena_zero_cash_gate_bps(a2, b1, 75, 80, 85, 90) - verifier_arena_zero_cash_gate_bps(
            a1, b1, 75, 80, 85, 90
        )
        self.assertEqual(d_hi - d_lo, 2 * (a2 - a1) * (b2 - b1))

        mod_path = (
            pathlib.Path(__file__).resolve().parent.parent
            / "src"
            / "drift_watch"
            / "verifier_arena_quota_guard.py"
        )
        src = mod_path.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), src)
        tree = ast.parse(src)
        fn_nodes = [
            n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "verifier_arena_zero_cash_gate_bps"
        ]
        self.assertEqual(len(fn_nodes), 1)

    def test_08_crn500_ablation_zero_wasted_slots_and_qualification_gain(self) -> None:
        res = run_crn500_verifier_arena_ablation(500)
        self.assertEqual(res["guarded_wasted_slots_total"], 0)
        self.assertGreater(res["naive_wasted_slots_total"], 500)
        self.assertGreaterEqual(res["guarded_qualified_rate"], 0.95)
        self.assertLess(res["naive_qualified_rate"], 0.25)
        self.assertGreater(
            res["guarded_mean_reward_per_submission_usdc"],
            res["naive_mean_reward_per_submission_usdc"],
        )


if __name__ == "__main__":
    unittest.main()
