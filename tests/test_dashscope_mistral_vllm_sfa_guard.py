# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
'''Unit, regression, AST-purity, __all__ uniqueness, CRN-500, and hygiene tests
for drift_watch.dashscope_mistral_vllm_sfa_guard.
'''

from __future__ import annotations

import ast
import itertools
from pathlib import Path
import unittest

import drift_watch
from drift_watch import (
    DASHSCOPE_ASYNC_HEADER_NAME,
    DASHSCOPE_CREATE_VIDEO_PATH,
    DASHSCOPE_TASKS_PREFIX,
    MISTRAL_DEC2026_CUTOVER_EPOCH_UTC,
    compute_eb_beta12_posterior_429_bps,
    dashscope_mistral_vllm_sfa_gate5_bps,
    evaluate_dashscope_async_task_guard,
    evaluate_eb_429_hysteresis_and_substitution_guard,
    evaluate_mistral_dec2026_vibe_passthrough_guard,
    normalize_vllm_sse_final_metrics_chunk,
    run_crn500_dashscope_mistral_vllm_sfa_ablation,
    strip_dashscope_async_header_in_place,
)


class TestDashscopeMistralVllmSfaGuard(unittest.TestCase):
    def test_01_dashscope_async_create_preflight_and_case_insensitive_poll_strip(self) -> None:
        ok_create = evaluate_dashscope_async_task_guard(
            'POST',
            DASHSCOPE_CREATE_VIDEO_PATH,
            headers={'Authorization': 'Bearer test', 'x-dashscope-async': 'enable'},
            payload={'duration': 5, 'resolution': '720p'},
        )
        self.assertTrue(ok_create.admitted)
        self.assertTrue(ok_create.is_create_post)
        self.assertTrue(ok_create.send_async_header)
        self.assertEqual(ok_create.sanitized_headers.get(DASHSCOPE_ASYNC_HEADER_NAME), 'enable')
        self.assertEqual(ok_create.billed_micro_usd, 250_000)

        c480 = evaluate_dashscope_async_task_guard(
            'POST', DASHSCOPE_CREATE_VIDEO_PATH, payload={'duration': 4, 'resolution': '480p'}
        )
        c720 = evaluate_dashscope_async_task_guard(
            'POST', DASHSCOPE_CREATE_VIDEO_PATH, payload={'duration': 4, 'resolution': '720p'}
        )
        c1080 = evaluate_dashscope_async_task_guard(
            'POST', DASHSCOPE_CREATE_VIDEO_PATH, payload={'duration': 4, 'resolution': '1080p'}
        )
        self.assertLessEqual(c480.billed_micro_usd, c720.billed_micro_usd)
        self.assertLessEqual(c720.billed_micro_usd, c1080.billed_micro_usd)

        smart_dur = evaluate_dashscope_async_task_guard(
            'POST', DASHSCOPE_CREATE_VIDEO_PATH, payload={'duration': -1, 'resolution': '720p'}
        )
        self.assertFalse(smart_dur.admitted)
        self.assertEqual(smart_dur.billed_micro_usd, 0)

        ref_vid = evaluate_dashscope_async_task_guard(
            'POST',
            DASHSCOPE_CREATE_VIDEO_PATH,
            payload={'duration': 5, 'has_reference_video': True, 'resolution': '720p'},
        )
        self.assertFalse(ref_vid.admitted)
        self.assertEqual(ref_vid.billed_micro_usd, 0)

        bad_tier = evaluate_dashscope_async_task_guard(
            'POST', DASHSCOPE_CREATE_VIDEO_PATH, payload={'duration': 5, 'resolution': '4k_ultra'}
        )
        self.assertFalse(bad_tier.admitted)
        self.assertEqual(bad_tier.billed_micro_usd, 0)

        mut_headers = {'X-DashScope-Async': 'enable', 'x-dashscope-async': 'enable', 'Accept': 'application/json'}
        removed = strip_dashscope_async_header_in_place(mut_headers)
        self.assertEqual(removed, 2)
        self.assertEqual(mut_headers, {'Accept': 'application/json'})

        for verb in ('GET', 'HEAD'):
            poll_dec = evaluate_dashscope_async_task_guard(
                verb,
                f'{DASHSCOPE_TASKS_PREFIX}9f8e7d6c',
                headers={'x-DaShScOpE-aSyNc': 'enable', 'Authorization': 'Bearer paid'},
            )
            self.assertTrue(poll_dec.admitted)
            self.assertFalse(poll_dec.is_create_post)
            self.assertFalse(poll_dec.send_async_header)
            self.assertEqual(poll_dec.billed_micro_usd, 0)
            self.assertEqual(poll_dec.stripped_async_header_count, 1)
            self.assertNotIn('x-dashscope-async', {k.lower() for k in poll_dec.sanitized_headers})

    def test_02_mistral_dec2026_free_cutover_and_guardrail_vibe_enum_passthrough(self) -> None:
        blocked_free = evaluate_mistral_dec2026_vibe_passthrough_guard(
            MISTRAL_DEC2026_CUTOVER_EPOCH_UTC,
            True,
            {
                'call_source': 'vibe_cli',
                'call_type': 'main_call',
                'client_name': 'mistral_vibe_cli',
                'host_kind': 'local',
            },
        )
        self.assertFalse(blocked_free.admitted)
        self.assertEqual(blocked_free.effective_allowance_units, 0)

        paid_vibe = evaluate_mistral_dec2026_vibe_passthrough_guard(
            MISTRAL_DEC2026_CUTOVER_EPOCH_UTC + 3_600,
            False,
            {
                'call_source': 'vibe_code',
                'call_type': 'subagent_call',
                'client_name': 'vibe_programmatic',
                'host_kind': 'ci',
                'guardrail_name': 'lakera-precall',
                'litellm_session_id': 'sess-123',
                'free_text_note': 'drop me',
            },
            guardrail_active=True,
            base_allowance_units=4,
        )
        self.assertTrue(paid_vibe.admitted)
        self.assertTrue(paid_vibe.forward_vibe_metadata)
        self.assertEqual(
            paid_vibe.sanitized_metadata,
            {
                'call_source': 'vibe_code',
                'call_type': 'subagent_call',
                'client_name': 'vibe_programmatic',
                'host_kind': 'ci',
            },
        )
        self.assertEqual(paid_vibe.effective_allowance_units, 4)
        self.assertEqual(paid_vibe.saved_allowance_units_vs_api_10x, 36)

        untrusted = evaluate_mistral_dec2026_vibe_passthrough_guard(
            MISTRAL_DEC2026_CUTOVER_EPOCH_UTC + 3_600,
            False,
            {
                'call_source': 'spoofed_free_text',
                'call_type': 'main_call',
                'client_name': 'mistral_vibe_cli',
                'host_kind': 'local',
                'guardrail_name': 'precheck',
            },
            guardrail_active=True,
            base_allowance_units=3,
        )
        self.assertTrue(untrusted.admitted)
        self.assertFalse(untrusted.forward_vibe_metadata)
        self.assertEqual(untrusted.sanitized_metadata, {})
        self.assertEqual(untrusted.effective_allowance_units, 30)

    def test_03_vllm_sse_final_metrics_chunk_preservation_and_stripping(self) -> None:
        valid_final = {
            'id': 'cmpl-1',
            'choices': [],
            'usage': {'prompt_tokens': 12, 'completion_tokens': 8, 'total_tokens': 20},
            'metrics': {
                'tokens_per_second': 185.4,
                'time_to_first_token_ms': 24.0,
                'generation_time_ms': 43.1,
                'queue_time_ms': 1.5,
                'mean_itl_ms': 5.4,
                'untrusted_debug_blob': 'strip_this',
            },
        }
        kept = normalize_vllm_sse_final_metrics_chunk(valid_final, include_usage=True, is_cache_replay=False)
        self.assertIn('metrics', kept)
        self.assertEqual(len(kept['metrics']), 5)
        self.assertNotIn('untrusted_debug_blob', kept['metrics'])

        cached = normalize_vllm_sse_final_metrics_chunk(valid_final, include_usage=True, is_cache_replay=True)
        self.assertNotIn('metrics', cached)

        no_inc = normalize_vllm_sse_final_metrics_chunk(valid_final, include_usage=False, is_cache_replay=False)
        self.assertNotIn('metrics', no_inc)

        delta_chunk = dict(valid_final, choices=[{'index': 0, 'delta': {'content': 'hi'}}])
        self.assertNotIn('metrics', normalize_vllm_sse_final_metrics_chunk(delta_chunk))

        neg_metric = dict(valid_final, metrics={'tokens_per_second': -0.1})
        self.assertNotIn('metrics', normalize_vllm_sse_final_metrics_chunk(neg_metric))

    def test_04_live_pg17_eb_beta12_hysteresis_and_strict_substitution_pin(self) -> None:
        self.assertEqual(compute_eb_beta12_posterior_429_bps(34, 15), 3_076)
        self.assertEqual(compute_eb_beta12_posterior_429_bps(59, 0), 161)

        qwen_trip = evaluate_eb_429_hysteresis_and_substitution_guard(34, 15, prev_demoted=False)
        self.assertTrue(qwen_trip.admitted)
        self.assertEqual(qwen_trip.posterior_429_bps, 3_076)
        self.assertTrue(qwen_trip.demoted)
        self.assertEqual(qwen_trip.selected_model, 'openai/gpt-oss-120b')

        gpt_oss_rec = evaluate_eb_429_hysteresis_and_substitution_guard(59, 0, prev_demoted=True)
        self.assertTrue(gpt_oss_rec.admitted)
        self.assertEqual(gpt_oss_rec.posterior_429_bps, 161)
        self.assertFalse(gpt_oss_rec.demoted)
        self.assertEqual(gpt_oss_rec.selected_model, 'qwen/qwen3.8-27b')

        deadband_lo = evaluate_eb_429_hysteresis_and_substitution_guard(35, 9, prev_demoted=False)
        deadband_hi = evaluate_eb_429_hysteresis_and_substitution_guard(35, 9, prev_demoted=True)
        self.assertGreater(deadband_lo.posterior_429_bps, 1_500)
        self.assertLess(deadband_lo.posterior_429_bps, 3_000)
        self.assertFalse(deadband_lo.demoted)
        self.assertTrue(deadband_hi.demoted)

        cold = evaluate_eb_429_hysteresis_and_substitution_guard(0, 5, prev_demoted=False, min_observations=10)
        self.assertFalse(cold.demoted)

        sub_blocked = evaluate_eb_429_hysteresis_and_substitution_guard(
            59,
            0,
            requested_model='google/gemma-4-31b-it:free',
            served_model='nvidia/nemotron-3.5-lightning:free',
            strict_model_pin=True,
        )
        self.assertFalse(sub_blocked.admitted)
        self.assertTrue(sub_blocked.substitution_detected)
        self.assertEqual(sub_blocked.reason, 'REJECT_UNAPPROVED_SILENT_MODEL_SUBSTITUTION')

        sub_approved = evaluate_eb_429_hysteresis_and_substitution_guard(
            59,
            0,
            requested_model='google/gemma-4-31b-it:free',
            served_model='nvidia/nemotron-3.5-lightning:free',
            strict_model_pin=True,
            approved_fallback_models=('nvidia/nemotron-3.5-lightning:free',),
        )
        self.assertTrue(sub_approved.admitted)

    def test_05_pure_ast_gate5_dunder_all_uniqueness_crn500_and_zero_ascii36(self) -> None:
        self.assertEqual(dashscope_mistral_vllm_sfa_gate5_bps.__code__.co_names, ())
        self.assertEqual(len(drift_watch.__all__), len(set(drift_watch.__all__)))
        self.assertEqual(dashscope_mistral_vllm_sfa_gate5_bps(1, True, True, True, True), -35_000)  # type: ignore[arg-type]
        self.assertEqual(dashscope_mistral_vllm_sfa_gate5_bps(True, 'yes', True, True, True), -35_000)  # type: ignore[arg-type]

        for bits in itertools.product([False, True], repeat=5):
            score = dashscope_mistral_vllm_sfa_gate5_bps(*bits)
            self.assertGreaterEqual(score, 0)
            self.assertLessEqual(score, 10_000)
            self.assertEqual(score == 10_000, all(bits))
            if not all(bits):
                self.assertEqual(score, (9_000 * sum(bits)) // 5)

        synergy = (
            dashscope_mistral_vllm_sfa_gate5_bps(True, True, True, True, True)
            + dashscope_mistral_vllm_sfa_gate5_bps(True, True, True, False, False)
            - (
                dashscope_mistral_vllm_sfa_gate5_bps(True, True, True, True, False)
                + dashscope_mistral_vllm_sfa_gate5_bps(True, True, True, False, True)
            )
        )
        self.assertEqual(synergy, 1_000)

        crn = run_crn500_dashscope_mistral_vllm_sfa_ablation(500)
        self.assertEqual(crn['seeds'], 500)
        self.assertGreater(crn['unguarded_dashscope_sunk_micro_usd'], 0)
        self.assertEqual(crn['guarded_dashscope_sunk_micro_usd'], 0)
        self.assertEqual(crn['guarded_dashscope_invalid_create_admits'], 0)
        self.assertEqual(crn['guarded_mistral_free_leaks'], 0)
        self.assertGreater(crn['unguarded_mistral_vibe_overcharge_units'], 0)
        self.assertEqual(crn['guarded_mistral_vibe_overcharge_units'], 0)
        self.assertEqual(crn['guarded_vllm_stale_metric_leaks'], 0)
        self.assertEqual(crn['guarded_vllm_final_metric_drops'], 0)
        self.assertGreater(crn['unguarded_deadband_chatter_flips'], 0)
        self.assertEqual(crn['guarded_deadband_chatter_flips'], 0)
        self.assertEqual(crn['unguarded_silent_substitutions_accepted'], 500)
        self.assertEqual(crn['guarded_silent_substitutions_accepted'], 0)

        repo_root = Path(__file__).resolve().parents[1]
        for rel in (
            'src/drift_watch/dashscope_mistral_vllm_sfa_guard.py',
            'tests/test_dashscope_mistral_vllm_sfa_guard.py',
            'src/drift_watch/__init__.py',
            '.github/workflows/ci.yml',
            'formal/DriftWatchDashscopeMistralVllmSfaSoundness.lean',
        ):
            raw = (repo_root / rel).read_text(encoding='utf-8')
            self.assertNotIn(chr(36), raw, f'ASCII-36 found in {rel}')
            if rel.endswith('.py'):
                ast.parse(raw)


if __name__ == '__main__':
    unittest.main()
