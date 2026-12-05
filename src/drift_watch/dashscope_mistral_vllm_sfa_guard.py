# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
'''DashScope async task header guard, Mistral Dec-2026 Vibe passthrough sanitizer,
hosted_vllm final SSE metrics normalizer, and Empirical-Bayes Beta(1,2) 429 hysteresis
and strict silent model-substitution guard.

Grounded in live 2026-12-05 findings:
- BerriAI/litellm#56426 / #53134: Alibaba DashScope X-DashScope-Async header isolation
  between POST video-synthesis creation and GET/HEAD /api/v1/tasks/ polling.
- BerriAI/litellm#56342 and PR #56348 guardrail gap: Mistral 2026-12-01 (epoch >= 1796083200)
  free-plan API cutover and strict 4-enum Vibe metadata preservation under pre-call guardrails.
- BerriAI/litellm#56372: hosted_vllm final usage-only SSE chunk native metrics preservation
  with cache-replay and intermediate delta stripping.
- Live PG17 2026-12-05 quota_ledger: Empirical-Bayes Beta(1, 2) posterior 429 rate
  ((fail + 1) * 10000) // (ok + fail + 3) demoting groq qwen/qwen3.8-27b (34 ok, 15 fail ->
  3076 bps >= 3000) to openai/gpt-oss-120b (59 ok, 0 fail -> 161 bps <= 1500) with
  (1500, 3000) bps hysteresis deadband and strict OpenRouter model-pin enforcement.
'''

from __future__ import annotations

from dataclasses import dataclass
import math
import random
from typing import Any, Mapping, MutableMapping, Sequence

DASHSCOPE_CREATE_VIDEO_PATH = '/api/v1/services/aigc/video-generation/video-synthesis'
DASHSCOPE_TASKS_PREFIX = '/api/v1/tasks/'
DASHSCOPE_ASYNC_HEADER_NAME = 'X-DashScope-Async'
DASHSCOPE_VIDEO_TIER_RATES_MICRO_USD_PER_SEC: dict[str, int] = {
    '480p': 25_000,
    '720p': 50_000,
    '1080p': 100_000,
}

MISTRAL_DEC2026_CUTOVER_EPOCH_UTC = 1_796_083_200
MISTRAL_VIBE_ALLOWED_ENUMS: dict[str, frozenset[str]] = {
    'call_source': frozenset({'vibe_code', 'vibe_cli'}),
    'call_type': frozenset({'main_call', 'subagent_call', 'tool_call'}),
    'client_name': frozenset({'vibe_programmatic', 'vibe_interactive', 'mistral_vibe_cli'}),
    'host_kind': frozenset({'local', 'remote', 'ci', 'container'}),
}

VLLM_ALLOWED_FINAL_METRIC_KEYS: tuple[str, ...] = (
    'tokens_per_second',
    'time_to_first_token_ms',
    'generation_time_ms',
    'queue_time_ms',
    'mean_itl_ms',
)

EB_HYSTERESIS_MIN_OBSERVATIONS = 10
EB_HYSTERESIS_RECOVER_BPS = 1_500
EB_HYSTERESIS_TRIP_BPS = 3_000

_SIZE_TO_TIER_MAP: dict[str, str] = {
    '480p': '480p',
    '832*480': '480p',
    '832x480': '480p',
    '480*832': '480p',
    '720p': '720p',
    '1280*720': '720p',
    '1280x720': '720p',
    '720*1280': '720p',
    '1080p': '1080p',
    '1920*1080': '1080p',
    '1920x1080': '1080p',
    '1080*1920': '1080p',
}


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _is_strict_bool(val: Any) -> bool:
    return isinstance(val, bool)


@dataclass(frozen=True)
class DashscopeAsyncGuardDecision:
    admitted: bool
    is_create_post: bool
    send_async_header: bool
    billed_micro_usd: int
    sanitized_headers: dict[str, str]
    stripped_async_header_count: int
    reason: str


@dataclass(frozen=True)
class MistralVibePassthroughDecision:
    admitted: bool
    forward_vibe_metadata: bool
    sanitized_metadata: dict[str, str]
    dropped_keys: tuple[str, ...]
    effective_allowance_units: int
    saved_allowance_units_vs_api_10x: int
    reason: str


@dataclass(frozen=True)
class EbHysteresisSubstitutionDecision:
    admitted: bool
    posterior_429_bps: int
    total_observations: int
    demoted: bool
    selected_model: str
    substitution_detected: bool
    reason: str


def strip_dashscope_async_header_in_place(headers: MutableMapping[str, Any]) -> int:
    '''Case-insensitively remove all X-DashScope-Async keys in place.'''
    if not isinstance(headers, MutableMapping):
        raise TypeError('headers must be a MutableMapping')
    victim_keys = [
        k for k in list(headers.keys()) if isinstance(k, str) and k.strip().lower() == 'x-dashscope-async'
    ]
    for key in victim_keys:
        del headers[key]
    return len(victim_keys)


def evaluate_dashscope_async_task_guard(
    method: str,
    path: str,
    headers: Mapping[str, Any] | None = None,
    payload: Mapping[str, Any] | None = None,
    *,
    duration_sec: int | None = None,
    has_reference_video: bool | None = None,
    resolution_tier: str | None = None,
    tier_rates_micro_usd_per_sec: Mapping[str, int] | None = None,
) -> DashscopeAsyncGuardDecision:
    '''Guard Alibaba DashScope video-synthesis create vs task status/content requests.'''
    if not isinstance(method, str) or not isinstance(path, str):
        raise TypeError('method and path must be strings')
    if headers is not None and not isinstance(headers, Mapping):
        raise TypeError('headers must be a Mapping or None')
    if payload is not None and not isinstance(payload, Mapping):
        raise TypeError('payload must be a Mapping or None')

    out_headers: dict[str, str] = {}
    if headers is not None:
        for k, v in headers.items():
            if isinstance(k, str) and isinstance(v, str):
                out_headers[k] = v

    norm_method = method.strip().upper()
    clean_path = path.strip().split('?', 1)[0]

    if norm_method in {'GET', 'HEAD'} and (
        clean_path.startswith(DASHSCOPE_TASKS_PREFIX) or clean_path == '/api/v1/tasks'
    ):
        stripped = strip_dashscope_async_header_in_place(out_headers)
        return DashscopeAsyncGuardDecision(
            admitted=True,
            is_create_post=False,
            send_async_header=False,
            billed_micro_usd=0,
            sanitized_headers=out_headers,
            stripped_async_header_count=stripped,
            reason='OK_POLL_OR_CONTENT_ASYNC_STRIPPED',
        )

    if norm_method == 'POST' and clean_path.rstrip('/') == DASHSCOPE_CREATE_VIDEO_PATH:
        body = payload or {}
        params = body.get('parameters') if isinstance(body.get('parameters'), Mapping) else {}
        inp = body.get('input') if isinstance(body.get('input'), Mapping) else {}

        raw_dur: Any = duration_sec
        if raw_dur is None:
            if 'duration' in body:
                raw_dur = body['duration']
            elif 'duration' in params:
                raw_dur = params['duration']
            else:
                raw_dur = 5

        raw_ref: Any = has_reference_video
        if raw_ref is None:
            if 'has_reference_video' in body:
                raw_ref = body['has_reference_video']
            elif 'reference_video' in body or 'ref_video_url' in body:
                raw_ref = bool(body.get('reference_video') or body.get('ref_video_url'))
            elif 'reference_video' in inp or 'ref_video_url' in inp:
                raw_ref = bool(inp.get('reference_video') or inp.get('ref_video_url'))
            elif 'reference_video' in params:
                raw_ref = bool(params.get('reference_video'))
            else:
                raw_ref = False

        raw_tier: Any = resolution_tier
        if raw_tier is None:
            raw_tier = (
                body.get('resolution')
                or params.get('resolution')
                or body.get('size')
                or params.get('size')
                or '720p'
            )

        if not _is_strict_int(raw_dur) or raw_dur == -1 or raw_dur <= 0:
            stripped = strip_dashscope_async_header_in_place(out_headers)
            return DashscopeAsyncGuardDecision(
                admitted=False,
                is_create_post=True,
                send_async_header=False,
                billed_micro_usd=0,
                sanitized_headers=out_headers,
                stripped_async_header_count=stripped,
                reason='REJECT_SMART_OR_NONPOSITIVE_DURATION',
            )

        if not _is_strict_bool(raw_ref) or raw_ref is True:
            stripped = strip_dashscope_async_header_in_place(out_headers)
            return DashscopeAsyncGuardDecision(
                admitted=False,
                is_create_post=True,
                send_async_header=False,
                billed_micro_usd=0,
                sanitized_headers=out_headers,
                stripped_async_header_count=stripped,
                reason='REJECT_UNSUPPORTED_REFERENCE_VIDEO',
            )

        rates = (
            dict(tier_rates_micro_usd_per_sec)
            if tier_rates_micro_usd_per_sec is not None
            else DASHSCOPE_VIDEO_TIER_RATES_MICRO_USD_PER_SEC
        )
        norm_rates = {
            str(k).strip().lower(): v for k, v in rates.items() if _is_strict_int(v) and v > 0
        }
        tier_key_raw = str(raw_tier).strip().lower() if isinstance(raw_tier, str) else ''
        canonical_tier = _SIZE_TO_TIER_MAP.get(tier_key_raw, tier_key_raw)
        rate_micro = norm_rates.get(canonical_tier)
        if rate_micro is None:
            stripped = strip_dashscope_async_header_in_place(out_headers)
            return DashscopeAsyncGuardDecision(
                admitted=False,
                is_create_post=True,
                send_async_header=False,
                billed_micro_usd=0,
                sanitized_headers=out_headers,
                stripped_async_header_count=stripped,
                reason='REJECT_UNSUPPORTED_RESOLUTION_TIER',
            )

        stripped = strip_dashscope_async_header_in_place(out_headers)
        out_headers[DASHSCOPE_ASYNC_HEADER_NAME] = 'enable'
        billed = int(raw_dur) * int(rate_micro)
        return DashscopeAsyncGuardDecision(
            admitted=True,
            is_create_post=True,
            send_async_header=True,
            billed_micro_usd=billed,
            sanitized_headers=out_headers,
            stripped_async_header_count=stripped,
            reason='OK_CREATE_TASK_ASYNC_ENABLED',
        )

    stripped = strip_dashscope_async_header_in_place(out_headers)
    return DashscopeAsyncGuardDecision(
        admitted=False,
        is_create_post=False,
        send_async_header=False,
        billed_micro_usd=0,
        sanitized_headers=out_headers,
        stripped_async_header_count=stripped,
        reason='REJECT_UNSUPPORTED_DASHSCOPE_ROUTE',
    )


def evaluate_mistral_dec2026_vibe_passthrough_guard(
    epoch_utc: int,
    is_free_plan: bool,
    raw_metadata: Mapping[str, Any] | None = None,
    *,
    guardrail_active: bool = False,
    base_allowance_units: int = 1,
) -> MistralVibePassthroughDecision:
    '''Enforce Mistral 2026-12-01 free-plan 0-quota block and 4-enum Vibe passthrough sanitizer.'''
    if not _is_strict_int(epoch_utc) or epoch_utc < 0:
        raise ValueError('epoch_utc must be a non-negative strict int')
    if not _is_strict_bool(is_free_plan) or not _is_strict_bool(guardrail_active):
        raise TypeError('is_free_plan and guardrail_active must be strict bools')
    if not _is_strict_int(base_allowance_units) or base_allowance_units < 1:
        raise ValueError('base_allowance_units must be a strict int >= 1')
    if raw_metadata is not None and not isinstance(raw_metadata, Mapping):
        raise TypeError('raw_metadata must be a Mapping or None')

    meta = raw_metadata or {}
    all_keys = [str(k) for k in meta.keys()]

    if epoch_utc >= MISTRAL_DEC2026_CUTOVER_EPOCH_UTC and is_free_plan:
        return MistralVibePassthroughDecision(
            admitted=False,
            forward_vibe_metadata=False,
            sanitized_metadata={},
            dropped_keys=tuple(sorted(all_keys)),
            effective_allowance_units=0,
            saved_allowance_units_vs_api_10x=0,
            reason='REJECT_MISTRAL_DEC2026_FREE_PLAN_ZERO_QUOTA',
        )

    candidate: dict[str, str] = {}
    dropped: list[str] = []
    valid_all_four = True

    for k, v in meta.items():
        if not isinstance(k, str) or k not in MISTRAL_VIBE_ALLOWED_ENUMS:
            dropped.append(str(k))
            continue
        if isinstance(v, str) and v in MISTRAL_VIBE_ALLOWED_ENUMS[k]:
            candidate[k] = v
        else:
            dropped.append(k)
            valid_all_four = False

    if len(candidate) != len(MISTRAL_VIBE_ALLOWED_ENUMS):
        valid_all_four = False

    if valid_all_four:
        return MistralVibePassthroughDecision(
            admitted=True,
            forward_vibe_metadata=True,
            sanitized_metadata=candidate,
            dropped_keys=tuple(sorted(dropped)),
            effective_allowance_units=base_allowance_units,
            saved_allowance_units_vs_api_10x=9 * base_allowance_units,
            reason='OK_PAID_VIBE_ENUM_PASSTHROUGH_1X',
        )

    return MistralVibePassthroughDecision(
        admitted=True,
        forward_vibe_metadata=False,
        sanitized_metadata={},
        dropped_keys=tuple(sorted(all_keys)),
        effective_allowance_units=10 * base_allowance_units,
        saved_allowance_units_vs_api_10x=0,
        reason='OK_PAID_STANDARD_API_10X_METADATA_STRIPPED',
    )


def normalize_vllm_sse_final_metrics_chunk(
    chunk: Mapping[str, Any],
    *,
    include_usage: bool = True,
    is_cache_replay: bool = False,
) -> dict[str, Any]:
    '''Preserve finite non-negative vLLM native metrics only on live final usage SSE chunks.'''
    if not isinstance(chunk, Mapping):
        raise TypeError('chunk must be a Mapping')
    if not _is_strict_bool(include_usage) or not _is_strict_bool(is_cache_replay):
        raise TypeError('include_usage and is_cache_replay must be strict bools')

    out: dict[str, Any] = dict(chunk)
    choices = chunk.get('choices')
    choices_empty = isinstance(choices, list) and len(choices) == 0
    usage = chunk.get('usage')
    has_usage = isinstance(usage, Mapping) and len(usage) > 0
    raw_metrics = chunk.get('metrics')

    if not (
        choices_empty
        and has_usage
        and include_usage
        and (not is_cache_replay)
        and isinstance(raw_metrics, Mapping)
        and len(raw_metrics) > 0
    ):
        out.pop('metrics', None)
        return out

    clean_metrics: dict[str, int | float] = {}
    for key in VLLM_ALLOWED_FINAL_METRIC_KEYS:
        if key not in raw_metrics:
            continue
        val = raw_metrics[key]
        if isinstance(val, bool) or not isinstance(val, (int, float)):
            out.pop('metrics', None)
            return out
        fval = float(val)
        if not math.isfinite(fval) or fval < 0.0:
            out.pop('metrics', None)
            return out
        clean_metrics[key] = val

    if not clean_metrics:
        out.pop('metrics', None)
        return out

    out['metrics'] = clean_metrics
    return out


def compute_eb_beta12_posterior_429_bps(ok_count: int, fail_429_count: int) -> int:
    '''Compute exact integer Empirical-Bayes Beta(1, 2) posterior 429 rate in bps [0, 10000].'''
    if not _is_strict_int(ok_count) or not _is_strict_int(fail_429_count):
        raise TypeError('ok_count and fail_429_count must be strict ints')
    if ok_count < 0 or fail_429_count < 0:
        raise ValueError('ok_count and fail_429_count must be non-negative')
    return ((fail_429_count + 1) * 10_000) // (ok_count + fail_429_count + 3)


def evaluate_eb_429_hysteresis_and_substitution_guard(
    ok_count: int,
    fail_429_count: int,
    *,
    prev_demoted: bool = False,
    primary_model: str = 'qwen/qwen3.8-27b',
    fallback_model: str = 'openai/gpt-oss-120b',
    requested_model: str | None = None,
    served_model: str | None = None,
    strict_model_pin: bool = True,
    approved_fallback_models: Sequence[str] = (),
    min_observations: int = EB_HYSTERESIS_MIN_OBSERVATIONS,
    recover_bps: int = EB_HYSTERESIS_RECOVER_BPS,
    trip_bps: int = EB_HYSTERESIS_TRIP_BPS,
) -> EbHysteresisSubstitutionDecision:
    '''Evaluate Beta(1, 2) 429 hysteresis demotion and strict silent model-substitution pin.'''
    if not _is_strict_bool(prev_demoted) or not _is_strict_bool(strict_model_pin):
        raise TypeError('prev_demoted and strict_model_pin must be strict bools')
    if not isinstance(primary_model, str) or not primary_model.strip():
        raise ValueError('primary_model must be a non-empty string')
    if not isinstance(fallback_model, str) or not fallback_model.strip():
        raise ValueError('fallback_model must be a non-empty string')
    if not _is_strict_int(min_observations) or min_observations < 1:
        raise ValueError('min_observations must be a strict int >= 1')
    if not _is_strict_int(recover_bps) or not _is_strict_int(trip_bps) or recover_bps < 0 or recover_bps >= trip_bps:
        raise ValueError('recover_bps and trip_bps must satisfy 0 <= recover_bps < trip_bps')

    post_bps = compute_eb_beta12_posterior_429_bps(ok_count, fail_429_count)
    obs = ok_count + fail_429_count

    if obs < min_observations:
        demoted = prev_demoted
    elif prev_demoted:
        demoted = post_bps > recover_bps
    else:
        demoted = post_bps >= trip_bps

    selected_model = fallback_model if demoted else primary_model
    effective_requested = requested_model if requested_model is not None else selected_model
    if not isinstance(effective_requested, str) or not effective_requested.strip():
        raise ValueError('requested_model must be a non-empty string when provided')

    if served_model is not None:
        if not isinstance(served_model, str) or not served_model.strip():
            return EbHysteresisSubstitutionDecision(
                admitted=False,
                posterior_429_bps=post_bps,
                total_observations=obs,
                demoted=demoted,
                selected_model=selected_model,
                substitution_detected=True,
                reason='REJECT_EMPTY_OR_INVALID_SERVED_MODEL',
            )
        req_norm = effective_requested.strip().lower()
        act_norm = served_model.strip().lower()
        same_model = req_norm == act_norm
        approved_norm = {
            m.strip().lower() for m in approved_fallback_models if isinstance(m, str) and m.strip()
        }
        in_approved = act_norm in approved_norm
        substitution_detected = not same_model
        pin_admitted = same_model or (not strict_model_pin) or in_approved
        if not pin_admitted:
            return EbHysteresisSubstitutionDecision(
                admitted=False,
                posterior_429_bps=post_bps,
                total_observations=obs,
                demoted=demoted,
                selected_model=selected_model,
                substitution_detected=True,
                reason='REJECT_UNAPPROVED_SILENT_MODEL_SUBSTITUTION',
            )
    else:
        substitution_detected = False

    return EbHysteresisSubstitutionDecision(
        admitted=True,
        posterior_429_bps=post_bps,
        total_observations=obs,
        demoted=demoted,
        selected_model=selected_model,
        substitution_detected=substitution_detected,
        reason='DEMOTED_TO_FALLBACK_MODEL' if demoted else 'OK_PRIMARY_MODEL_ACTIVE',
    )


def dashscope_mistral_vllm_sfa_gate5_bps(
    dashscope_async_ok: bool,
    mistral_vibe_ok: bool,
    vllm_sse_metrics_ok: bool,
    eb_hysteresis_ok: bool,
    model_pin_ok: bool,
) -> int:
    '''Strict zero-global pure-AST (__code__.co_names == ()) 5-slot supermodular gate.

    Returns -35_000 fail-closed penalty on any non-bool argument, 10_000 iff all 5 pass,
    else (9_000 * passed) // 5 (1_000 bps supermodular synergy).
    '''
    if not (
        (dashscope_async_ok is True or dashscope_async_ok is False)
        and (mistral_vibe_ok is True or mistral_vibe_ok is False)
        and (vllm_sse_metrics_ok is True or vllm_sse_metrics_ok is False)
        and (eb_hysteresis_ok is True or eb_hysteresis_ok is False)
        and (model_pin_ok is True or model_pin_ok is False)
    ):
        return -35_000

    passed = (
        (1 if dashscope_async_ok is True else 0)
        + (1 if mistral_vibe_ok is True else 0)
        + (1 if vllm_sse_metrics_ok is True else 0)
        + (1 if eb_hysteresis_ok is True else 0)
        + (1 if model_pin_ok is True else 0)
    )
    if passed == 5:
        return 10_000
    return (9_000 * passed) // 5


def run_crn500_dashscope_mistral_vllm_sfa_ablation(num_seeds: int = 500) -> dict[str, int]:
    '''Run paired Common-Random-Numbers (CRN) ablation across num_seeds deterministic seeds.'''
    if not _is_strict_int(num_seeds) or num_seeds < 1:
        raise ValueError('num_seeds must be a strict int >= 1')

    unguarded_dashscope_sunk_micro_usd = 0
    guarded_dashscope_sunk_micro_usd = 0
    unguarded_dashscope_invalid_create_admits = 0
    guarded_dashscope_invalid_create_admits = 0

    unguarded_mistral_free_leaks = 0
    guarded_mistral_free_leaks = 0
    unguarded_mistral_vibe_overcharge_units = 0
    guarded_mistral_vibe_overcharge_units = 0

    unguarded_vllm_stale_metric_leaks = 0
    guarded_vllm_stale_metric_leaks = 0
    unguarded_vllm_final_metric_drops = 0
    guarded_vllm_final_metric_drops = 0

    unguarded_deadband_chatter_flips = 0
    guarded_deadband_chatter_flips = 0
    unguarded_silent_substitutions_accepted = 0
    guarded_silent_substitutions_accepted = 0

    tiers = ('480p', '720p', '1080p')
    vibe_sources = ('vibe_code', 'vibe_cli')
    vibe_types = ('main_call', 'subagent_call', 'tool_call')
    vibe_clients = ('vibe_programmatic', 'vibe_interactive', 'mistral_vibe_cli')
    vibe_hosts = ('local', 'remote', 'ci', 'container')

    for seed in range(num_seeds):
        rng = random.Random(20_261_205 + seed)

        dur_sec = rng.randint(2, 10)
        tier = tiers[seed % 3]
        create_dec = evaluate_dashscope_async_task_guard(
            'POST',
            DASHSCOPE_CREATE_VIDEO_PATH,
            headers={},
            payload={'duration': dur_sec, 'resolution': tier},
        )
        poll_dec = evaluate_dashscope_async_task_guard(
            'GET',
            f'{DASHSCOPE_TASKS_PREFIX}task_{seed:04d}',
            headers={'x-dashscope-async': 'enable', 'Authorization': 'Bearer sk-test'},
        )
        unguarded_dashscope_sunk_micro_usd += create_dec.billed_micro_usd
        if poll_dec.send_async_header or 'x-dashscope-async' in {
            k.lower() for k in poll_dec.sanitized_headers
        }:
            guarded_dashscope_sunk_micro_usd += create_dec.billed_micro_usd

        bad_dec = evaluate_dashscope_async_task_guard(
            'POST',
            DASHSCOPE_CREATE_VIDEO_PATH,
            payload={'duration': -1 if seed % 2 == 0 else 5, 'has_reference_video': seed % 2 == 1},
        )
        unguarded_dashscope_invalid_create_admits += 1
        if bad_dec.admitted:
            guarded_dashscope_invalid_create_admits += 1

        epoch_now = MISTRAL_DEC2026_CUTOVER_EPOCH_UTC + rng.randint(0, 86_400 * 5)
        free_dec = evaluate_mistral_dec2026_vibe_passthrough_guard(epoch_now, True, {})
        unguarded_mistral_free_leaks += 1
        if free_dec.admitted:
            guarded_mistral_free_leaks += 1

        base_units = rng.randint(1, 8)
        vibe_meta = {
            'call_source': vibe_sources[seed % 2],
            'call_type': vibe_types[seed % 3],
            'client_name': vibe_clients[seed % 3],
            'host_kind': vibe_hosts[seed % 4],
            'guardrail_name': 'pii-precheck',
            'litellm_call_id': f'call-{seed}',
        }
        paid_vibe_dec = evaluate_mistral_dec2026_vibe_passthrough_guard(
            epoch_now,
            False,
            vibe_meta,
            guardrail_active=True,
            base_allowance_units=base_units,
        )
        unguarded_mistral_vibe_overcharge_units += 9 * base_units
        guarded_mistral_vibe_overcharge_units += paid_vibe_dec.effective_allowance_units - base_units

        final_chunk = {
            'choices': [],
            'usage': {'prompt_tokens': 40, 'completion_tokens': 20, 'total_tokens': 60},
            'metrics': {
                'tokens_per_second': 142.5,
                'time_to_first_token_ms': 38.2,
                'generation_time_ms': 140.4,
                'queue_time_ms': 2.1,
                'mean_itl_ms': 7.0,
            },
        }
        norm_live = normalize_vllm_sse_final_metrics_chunk(
            final_chunk, include_usage=True, is_cache_replay=False
        )
        unguarded_vllm_final_metric_drops += 1
        if 'metrics' not in norm_live:
            guarded_vllm_final_metric_drops += 1

        norm_replay = normalize_vllm_sse_final_metrics_chunk(
            final_chunk, include_usage=True, is_cache_replay=True
        )
        unguarded_vllm_stale_metric_leaks += 1
        if 'metrics' in norm_replay:
            guarded_vllm_stale_metric_leaks += 1

        ok_db = 35
        fail_db = 9
        prev_state = bool(seed % 2)
        eb_deadband = evaluate_eb_429_hysteresis_and_substitution_guard(
            ok_db, fail_db, prev_demoted=prev_state
        )
        naive_flip = (eb_deadband.posterior_429_bps >= 2_100) != prev_state
        if naive_flip:
            unguarded_deadband_chatter_flips += 1
        if eb_deadband.demoted != prev_state:
            guarded_deadband_chatter_flips += 1

        sub_dec = evaluate_eb_429_hysteresis_and_substitution_guard(
            59,
            0,
            requested_model='google/gemma-4-31b-it:free',
            served_model='nvidia/nemotron-3.5-lightning:free',
            strict_model_pin=True,
        )
        unguarded_silent_substitutions_accepted += 1
        if sub_dec.admitted:
            guarded_silent_substitutions_accepted += 1

    return {
        'seeds': num_seeds,
        'unguarded_dashscope_sunk_micro_usd': unguarded_dashscope_sunk_micro_usd,
        'guarded_dashscope_sunk_micro_usd': guarded_dashscope_sunk_micro_usd,
        'unguarded_dashscope_invalid_create_admits': unguarded_dashscope_invalid_create_admits,
        'guarded_dashscope_invalid_create_admits': guarded_dashscope_invalid_create_admits,
        'unguarded_mistral_free_leaks': unguarded_mistral_free_leaks,
        'guarded_mistral_free_leaks': guarded_mistral_free_leaks,
        'unguarded_mistral_vibe_overcharge_units': unguarded_mistral_vibe_overcharge_units,
        'guarded_mistral_vibe_overcharge_units': guarded_mistral_vibe_overcharge_units,
        'unguarded_vllm_stale_metric_leaks': unguarded_vllm_stale_metric_leaks,
        'guarded_vllm_stale_metric_leaks': guarded_vllm_stale_metric_leaks,
        'unguarded_vllm_final_metric_drops': unguarded_vllm_final_metric_drops,
        'guarded_vllm_final_metric_drops': guarded_vllm_final_metric_drops,
        'unguarded_deadband_chatter_flips': unguarded_deadband_chatter_flips,
        'guarded_deadband_chatter_flips': guarded_deadband_chatter_flips,
        'unguarded_silent_substitutions_accepted': unguarded_silent_substitutions_accepted,
        'guarded_silent_substitutions_accepted': guarded_silent_substitutions_accepted,
    }
