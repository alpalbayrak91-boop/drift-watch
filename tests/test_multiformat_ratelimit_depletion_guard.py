# SPDX-License-Identifier: MIT
"""Unit and property tests for multiformat_ratelimit_depletion_guard (python3 -O safe, zero ASCII-36)."""

from __future__ import annotations

import ast
import datetime as dt
import pathlib
import sys
import unittest

# Support running both inside drift-watch repo and hub workspace mirror
_HERE = pathlib.Path(__file__).resolve().parent
_REPO_SRC = _HERE.parent / "src"
if (_REPO_SRC / "drift_watch").is_dir():
    if str(_REPO_SRC) not in sys.path:
        sys.path.insert(0, str(_REPO_SRC))
    from drift_watch.multiformat_ratelimit_depletion_guard import (
        DEFAULT_MAX_BACKOFF_MS,
        DEFAULT_UNBOUNDED_OUTPUT_RESERVATION,
        compute_openrouter_free_rpd_limit,
        disambiguate_numeric_reset_ms,
        effective_token_reservation,
        evaluate_multiformat_depletion_guard,
        next_pacific_midnight_reset_ms,
        normalize_provider_headers,
        parse_go_duration_ms,
    )
else:
    if str(_HERE) not in sys.path:
        sys.path.insert(0, str(_HERE))
    from multiformat_ratelimit_depletion_guard import (  # type: ignore[no-redef]
        DEFAULT_MAX_BACKOFF_MS,
        DEFAULT_UNBOUNDED_OUTPUT_RESERVATION,
        compute_openrouter_free_rpd_limit,
        disambiguate_numeric_reset_ms,
        effective_token_reservation,
        evaluate_multiformat_depletion_guard,
        next_pacific_midnight_reset_ms,
        normalize_provider_headers,
        parse_go_duration_ms,
    )


class TestMultiformatRatelimitDepletionGuard(unittest.TestCase):
    def test_go_duration_dual_dialect_groq(self) -> None:
        self.assertEqual(parse_go_duration_ms("2m59.56s"), 179_560)
        self.assertEqual(parse_go_duration_ms("12ms"), 12)
        self.assertEqual(parse_go_duration_ms("1h2m3.004s"), 3_723_004)
        self.assertEqual(parse_go_duration_ms("500us"), 1)

        wins = normalize_provider_headers(
            "groq",
            {
                "x-ratelimit-remaining-requests": "142",
                "x-ratelimit-limit-requests": "1000",
                "x-ratelimit-reset-requests": "2m59.56s",
                "x-ratelimit-remaining-tokens": "5800",
                "x-ratelimit-limit-tokens": "6000",
                "x-ratelimit-reset-tokens": "12ms",
            },
            now_epoch_ms=1_797_681_600_000,
        )
        self.assertEqual(len(wins), 2)
        self.assertEqual(wins[0].window_name, "rpd")
        self.assertEqual(wins[0].reset_after_ms, 179_560)
        self.assertEqual(wins[1].window_name, "tpm")
        self.assertEqual(wins[1].reset_after_ms, 12)

    def test_cerebras_unbounded_output_reservation_cliff(self) -> None:
        # Prompt is only 400 tokens and remaining TPM is 12,000, but omitting max_completion_tokens
        # reserves 16,384 output tokens -> 16,784 > 12,000 -> BLOCK_INSUFFICIENT_QUOTA!
        self.assertEqual(effective_token_reservation(400, None), 400 + DEFAULT_UNBOUNDED_OUTPUT_RESERVATION)
        wins = normalize_provider_headers(
            "cerebras",
            {
                "x-ratelimit-remaining-requests-day": "950",
                "x-ratelimit-reset-requests-day": "1420.5",
                "x-ratelimit-remaining-tokens-minute": "12000",
                "x-ratelimit-reset-tokens-minute": "18.25",
            },
            now_epoch_ms=1_797_681_600_000,
        )
        blocked = evaluate_multiformat_depletion_guard(
            wins,
            prompt_tokens=400,
            explicit_max_completion_tokens=None,
        )
        self.assertEqual(blocked.verdict, "BLOCK_INSUFFICIENT_QUOTA")
        self.assertEqual(blocked.bottleneck_window, "tpm")
        self.assertEqual(blocked.wait_ms, 18_250)

        # Setting explicit max_completion_tokens=1024 drops reservation to 1,424 <= 12,000 -> ADMIT!
        admitted = evaluate_multiformat_depletion_guard(
            wins,
            prompt_tokens=400,
            explicit_max_completion_tokens=1024,
        )
        self.assertEqual(admitted.verdict, "ADMIT")
        self.assertEqual(admitted.effective_request_tokens, 1424)

    def test_openrouter_epoch_ms_disambiguation_and_10usd_cliff(self) -> None:
        now_ms = 1_797_681_600_000
        # Epoch-ms header 45 seconds in the future must NOT sleep for 1.79 trillion seconds!
        delta = disambiguate_numeric_reset_ms(str(now_ms + 45_000), now_ms)
        self.assertEqual(delta, 45_000)
        # Epoch-seconds header 30 seconds in the future
        delta_s = disambiguate_numeric_reset_ms(str((now_ms // 1000) + 30), now_ms)
        self.assertEqual(delta_s, 30_000)
        # Extreme future epoch clamped to DEFAULT_MAX_BACKOFF_MS
        self.assertEqual(
            disambiguate_numeric_reset_ms(str(now_ms + 999_999_999), now_ms),
            DEFAULT_MAX_BACKOFF_MS,
        )

        self.assertEqual(compute_openrouter_free_rpd_limit(0), 50)
        self.assertEqual(compute_openrouter_free_rpd_limit(9_999_999), 50)
        self.assertEqual(compute_openrouter_free_rpd_limit(10_000_000), 1000)

        wins_low = normalize_provider_headers(
            "openrouter",
            {"X-RateLimit-Reset": str(now_ms + 45_000)},
            now_epoch_ms=now_ms,
            local_daily_used=50,
            credit_balance_micro_usd=0,
        )
        dec_low = evaluate_multiformat_depletion_guard(wins_low, prompt_tokens=100)
        self.assertEqual(dec_low.verdict, "BLOCK_INSUFFICIENT_QUOTA")
        self.assertEqual(dec_low.wait_ms, 45_000)

    def test_pacific_dst_midnight_and_retry_info(self) -> None:
        # Winter PST (UTC-8): 2026-12-19 07:30:00 UTC == 2026-12-18 23:30:00 PST -> 30 minutes to midnight
        pst_epoch_ms = int(dt.datetime(2026, 12, 19, 7, 30, 0, tzinfo=dt.timezone.utc).timestamp() * 1000)
        self.assertEqual(next_pacific_midnight_reset_ms(pst_epoch_ms), 30 * 60 * 1000)

        # Summer PDT (UTC-7): 2026-07-15 06:45:00 UTC == 2026-07-14 23:45:00 PDT -> 15 minutes to midnight
        pdt_epoch_ms = int(dt.datetime(2026, 7, 15, 6, 45, 0, tzinfo=dt.timezone.utc).timestamp() * 1000)
        self.assertEqual(next_pacific_midnight_reset_ms(pdt_epoch_ms), 15 * 60 * 1000)

        wins = normalize_provider_headers(
            "google_ai_studio",
            {},
            now_epoch_ms=pst_epoch_ms,
            retry_info_delay="42.5s",
            local_daily_used=10,
            daily_default_cap=250,
        )
        dec = evaluate_multiformat_depletion_guard(wins, prompt_tokens=200)
        self.assertEqual(dec.verdict, "BLOCK_INSUFFICIENT_QUOTA")
        self.assertEqual(dec.wait_ms, 42_500)

    def test_cohere_monthly_trial_cap_and_ietf_structured_headers(self) -> None:
        now_ms = 1_797_681_600_000
        # RPM has 19 remaining, but monthly trial has hit 1,000/1,000 -> BLOCK!
        cohere_wins = normalize_provider_headers(
            "cohere_trial",
            {"x-ratelimit-remaining": "19", "x-ratelimit-limit": "20", "x-ratelimit-reset": "15"},
            now_epoch_ms=now_ms,
            local_monthly_used=1000,
            monthly_hard_cap=1000,
        )
        cohere_dec = evaluate_multiformat_depletion_guard(cohere_wins, prompt_tokens=100)
        self.assertEqual(cohere_dec.verdict, "BLOCK_INSUFFICIENT_QUOTA")
        self.assertEqual(cohere_dec.bottleneck_window, "monthly_trial")

        # IETF structured RateLimit headers near floor with fast burn -> THROTTLE_WAIT_FOR_RESET
        ietf_wins = normalize_provider_headers(
            "ietf_gateway",
            {
                "RateLimit-Policy": '"default";q=100;w=60',
                "RateLimit": '"default";r=2;t=45',
            },
            now_epoch_ms=now_ms,
        )
        self.assertEqual(ietf_wins[0].remaining_units, 2)
        self.assertEqual(ietf_wins[0].reset_after_ms, 45_000)
        throttle_dec = evaluate_multiformat_depletion_guard(
            ietf_wins,
            observed_requests_used=50,
            observed_elapsed_ms=10_000,
            request_safety_floor=2,
        )
        self.assertEqual(throttle_dec.verdict, "THROTTLE_WAIT_FOR_RESET")
        self.assertEqual(throttle_dec.wait_ms, 45_000)

    def test_zero_assert_and_zero_dollar_hygiene(self) -> None:
        test_raw = pathlib.Path(__file__).read_text(encoding="utf-8")
        self.assertEqual(test_raw.count(chr(36)), 0)
        test_tree = ast.parse(test_raw)
        self.assertEqual(sum(1 for n in ast.walk(test_tree) if isinstance(n, ast.Assert)), 0)

        if (_REPO_SRC / "drift_watch" / "multiformat_ratelimit_depletion_guard.py").is_file():
            mod_path = _REPO_SRC / "drift_watch" / "multiformat_ratelimit_depletion_guard.py"
        else:
            mod_path = _HERE / "multiformat_ratelimit_depletion_guard.py"
        mod_raw = mod_path.read_text(encoding="utf-8")
        self.assertEqual(mod_raw.count(chr(36)), 0)
        mod_tree = ast.parse(mod_raw)
        self.assertEqual(sum(1 for n in ast.walk(mod_tree) if isinstance(n, ast.Assert)), 0)


if __name__ == "__main__":
    unittest.main()
