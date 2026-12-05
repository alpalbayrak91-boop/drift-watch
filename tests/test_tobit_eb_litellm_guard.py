# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit, regression, AST-purity, and CRN-500 tests for `drift_watch.tobit_eb_litellm_guard`."""

from __future__ import annotations

import ast
import itertools
from pathlib import Path
import unittest

from drift_watch import (
    GEMINI_DEFAULT_CACHE_TTL_SECONDS,
    clamp_complexity_router_input,
    compute_kelly_effective_bandwidth_tokens,
    evaluate_gemini_cached_contents_tobit_spend,
    evaluate_openalex_subquantum_guard,
    is_timestamp_in_utc_window,
    normalize_vertex_gemini_session_affinity,
    parse_iso8601_utc_window,
    resolve_provider_scoped_model_rate,
    run_crn500_tobit_eb_litellm_ablation,
    tobit_eb_litellm_gate6_bps,
    verify_openalex_work_subfield,
)
from drift_watch.tobit_eb_litellm_guard import REPAIRED_DEC05_OPENALEX_ANCHORS


class TestTobitEbLitellmGuard(unittest.TestCase):
    def test_01_litellm_56327_rfc3339_expire_delta_default_ttl_and_no_overflow(self) -> None:
        resp_rfc3339 = {
            "name": "cachedContents/abc123",
            "model": "models/gemini-3-flash-preview",
            "usageMetadata": {"totalTokenCount": 8_764},
            "createTime": "2026-12-04T19:56:42Z",
            "expireTime": "2026-12-04T20:01:42Z",
        }
        dec = evaluate_gemini_cached_contents_tobit_spend(resp_rfc3339)
        self.assertTrue(dec.admitted)
        self.assertEqual(dec.ttl_seconds, 300)
        self.assertEqual(dec.ttl_source, "RFC3339_EXPIRE_DELTA")
        self.assertEqual(dec.create_spend_micro_usd, 1_096)
        self.assertEqual(dec.storage_spend_micro_usd, 731)
        self.assertEqual(dec.total_spend_micro_usd, 1_827)

        bare_resp = {"name": "cachedContents/def3600", "usageMetadata": {"totalTokenCount": 8_764}}
        dec_def = evaluate_gemini_cached_contents_tobit_spend(bare_resp)
        self.assertTrue(dec_def.admitted)
        self.assertEqual(dec_def.ttl_seconds, GEMINI_DEFAULT_CACHE_TTL_SECONDS)
        self.assertEqual(dec_def.storage_spend_micro_usd, 8_764)

        huge_ttl = evaluate_gemini_cached_contents_tobit_spend(bare_resp, {"ttl": ("9" * 400) + ".5s"})
        self.assertTrue(huge_ttl.admitted)
        self.assertEqual(huge_ttl.ttl_seconds, int("9" * 400) + 1)

    def test_02_litellm_56214_iso2400_subminute_exactness_and_empty_reject(self) -> None:
        win = parse_iso8601_utc_window("16:30-24:00")
        self.assertTrue(win.used_iso_2400_end)
        self.assertFalse(win.wraps_midnight)
        self.assertTrue(is_timestamp_in_utc_window(win, 20, 0, 0))
        self.assertFalse(is_timestamp_in_utc_window(win, 16, 29, 59))

        sub = parse_iso8601_utc_window("16:30:30-16:30:45")
        self.assertFalse(is_timestamp_in_utc_window(sub, 16, 30, 5))
        self.assertTrue(is_timestamp_in_utc_window(sub, 16, 30, 30))
        self.assertFalse(is_timestamp_in_utc_window(sub, 16, 30, 45))

        with self.assertRaises(ValueError):
            parse_iso8601_utc_window("00:00-00:00")
        with self.assertRaises(ValueError):
            parse_iso8601_utc_window("24:00-08:00")

    def test_03_litellm_56210_provider_scoped_case_prefix_and_negative_guard(self) -> None:
        cat = {"deepseek/deepseek-reasoner": (280_000, 420_000)}
        leak = resolve_provider_scoped_model_rate("DeepSeek-Reasoner", "openai", cat)
        self.assertFalse(leak.admitted)
        self.assertTrue(leak.cross_provider_leak_blocked)

        ok_case = resolve_provider_scoped_model_rate("DeepSeek-Reasoner", "DeepSeek", cat)
        self.assertTrue(ok_case.admitted)
        self.assertEqual(ok_case.input_micro_usd_per_1m, 280_000)

        ok_pref = resolve_provider_scoped_model_rate("deepseek/deepseek-reasoner", "", cat)
        self.assertTrue(ok_pref.admitted)

        neg = resolve_provider_scoped_model_rate("m", "p", {"p/m": (-1, 10)})
        self.assertFalse(neg.admitted)
        self.assertEqual(neg.reason, "NEGATIVE_OR_INVALID_CATALOG_RATE")

    def test_04_litellm_55736_router_clamp_and_litellm_55208_session_affinity(self) -> None:
        dec_c = clamp_complexity_router_input("A" * 1_200 + "B" * 400_000 + "Z" * 1_200)
        self.assertTrue(dec_c.admitted)
        self.assertEqual(dec_c.clamped_chars, 2_000)
        self.assertTrue(dec_c.clamped_text.startswith("A" * 1_000))
        self.assertTrue(dec_c.clamped_text.endswith("Z" * 1_000))

        caller_uuid = "550e8400-e29b-41d4-a716-446655440000"
        trace_uuid = "99999999-e29b-41d4-a716-111111111111"
        s_ok = normalize_vertex_gemini_session_affinity(
            {"x-litellm-session-id": caller_uuid, "x-litellm-trace-id": trace_uuid}
        )
        self.assertTrue(s_ok.admitted)
        self.assertEqual(s_ok.forwarded_session_id, caller_uuid)
        self.assertTrue(s_ok.ephemeral_trace_blocked)

        self.assertFalse(normalize_vertex_gemini_session_affinity({}, {"session_id": True}).admitted)
        self.assertFalse(
            normalize_vertex_gemini_session_affinity({}, {"session_id": "litellm-" + caller_uuid}).admitted
        )
        with self.assertRaises(ValueError):
            compute_kelly_effective_bandwidth_tokens(1_000, 5_000, float("inf"))

    def test_05_openalex_subquantum_and_10_live_subfield_anchors(self) -> None:
        d_filt = evaluate_openalex_subquantum_guard("/works?filter=cites:W2102236934", 400)
        self.assertFalse(d_filt.admitted)
        self.assertTrue(d_filt.in_subquantum_deadzone)
        d_sing = evaluate_openalex_subquantum_guard("/works/W2102236934", 400)
        self.assertTrue(d_sing.admitted)

        for row in REPAIRED_DEC05_OPENALEX_ANCHORS:
            for side in ("a", "b"):
                wid = row[f"work_{side}_id"]
                doi = row[f"work_{side}_doi"]
                sub = row[f"subfield_{side}"]
                obs = row[f"work_{side}_subfields"]
                payload = {
                    "id": f"https://openalex.org/{wid}",
                    "doi": f"https://doi.org/{doi}",
                    "topics": [{"subfield": {"id": f"https://openalex.org/subfields/{c}"}} for c in obs],
                }
                self.assertTrue(verify_openalex_work_subfield(payload, sub, doi).admitted)

    def test_06_pure_ast_gate6_crn500_and_zero_dollar_hygiene(self) -> None:
        self.assertEqual(tobit_eb_litellm_gate6_bps.__code__.co_names, ())
        self.assertEqual(tobit_eb_litellm_gate6_bps(1, True, True, True, True, True), -35_000)  # type: ignore[arg-type]
        for bits in itertools.product([False, True], repeat=6):
            val = tobit_eb_litellm_gate6_bps(*bits)
            self.assertEqual(val == 10_000, all(bits))

        crn = run_crn500_tobit_eb_litellm_ablation(500)
        self.assertEqual(crn["guarded_censored_spend_micro_usd"], 0)
        self.assertEqual(crn["guarded_offpeak_overpay_micro_usd"], 0)
        self.assertEqual(crn["guarded_cross_provider_leaks"], 0)
        self.assertEqual(crn["guarded_ubatch_crashes"], 0)
        self.assertEqual(crn["guarded_caller_uuid_drops"], 0)
        self.assertEqual(crn["guarded_openalex_subquantum_429"], 0)

        repo_root = Path(__file__).resolve().parents[1]
        for rel in (
            "src/drift_watch/tobit_eb_litellm_guard.py",
            "tests/test_tobit_eb_litellm_guard.py",
            "formal/DriftWatchTobitEbLitellmDec05Soundness.lean",
        ):
            raw = (repo_root / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), raw, f"ASCII-36 found in {rel}")
            if rel.endswith(".py"):
                ast.parse(raw)


if __name__ == "__main__":
    unittest.main()
