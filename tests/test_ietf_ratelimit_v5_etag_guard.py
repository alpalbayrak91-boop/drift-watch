"""Unit tests for drift_watch.ietf_ratelimit_v5_etag_guard."""

from __future__ import annotations

import json
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from drift_watch.ietf_ratelimit_v5_etag_guard import (  # noqa: E402
    ProblemTypeUri,
    build_partition_key,
    compute_rfc9457_backoff_sec,
    evaluate_http_response,
    parse_ratelimit_header,
    validate_ratelimit_policy_list,
    weak_etag_matches,
    whittle_lock80_allow,
)


class TestIetfRateLimitV5AndEtagGuard(unittest.TestCase):
    """Adversarial and protocol-compliance tests for IETF RateLimit draft-12 & ETag."""

    def test_zero_ascii_36_in_module_and_tests_and_lean(self) -> None:
        mod_file = SRC_DIR / "drift_watch" / "ietf_ratelimit_v5_etag_guard.py"
        lean_file = REPO_ROOT / "formal" / "DriftWatchIetfRateLimitV5EtagSoundness.lean"
        test_file = Path(__file__).resolve()
        for target in (mod_file, lean_file, test_file):
            self.assertEqual(target.read_text(encoding="utf-8").count(chr(36)), 0)

    def test_partition_key_lexicographical_0x1f_and_collision_resistance(self) -> None:
        pk = build_partition_key(["user_id", "method"], {"user_id": "alice", "method": "GET"})
        self.assertEqual(pk, ":R0VUH2FsaWNl:")

        pk_left = build_partition_key(["d1", "d2"], {"d1": "a,b", "d2": "c"})
        pk_right = build_partition_key(["d1", "d2"], {"d1": "a", "d2": "b,c"})
        self.assertNotEqual(pk_left, pk_right)

        with self.assertRaises(ValueError):
            build_partition_key(["d1"], {"d1": "bad\x1fvalue"})

    def test_ratelimit_header_draft12_vs_legacy_and_negative_rejection(self) -> None:
        parsed = parse_ratelimit_header('"default";a=42;w=30;c=2;pk=:R0VUH2FsaWNl:')
        self.assertIsNotNone(parsed)
        assert parsed is not None
        self.assertEqual(len(parsed), 1)
        self.assertEqual(parsed[0].policy, "default")
        self.assertEqual(parsed[0].available, 42)
        self.assertEqual(parsed[0].window_sec, 30)
        self.assertEqual(parsed[0].cost, 2)
        self.assertEqual(parsed[0].partition_key, b"GET\x1falice")

        # Legacy r/t parameters from draft-08..11 must be rejected
        self.assertIsNone(parse_ratelimit_header('"default";r=50;t=30'))
        # Negative available quota or malformed syntax -> None
        self.assertIsNone(parse_ratelimit_header('"default";a=-5;w=60'))
        self.assertIsNone(parse_ratelimit_header(";;;broken"))

    def test_case_insensitive_duplicate_policy_rejected(self) -> None:
        ok, code = validate_ratelimit_policy_list('default;q=100;w=60, "DEFAULT";q=999999;w=60')
        self.assertFalse(ok)
        self.assertEqual(code, "REJECT_DUPLICATE_CASE_INSENSITIVE_POLICY")
        ok2, code2 = validate_ratelimit_policy_list('burst;q=20;w=1, steady;q=500;w=3600')
        self.assertTrue(ok2)
        self.assertEqual(code2, "ACCEPT_POLICY_LIST")

    def test_redirect_302_ignores_exhausted_ratelimit(self) -> None:
        dec = evaluate_http_response(
            302,
            {"Location": "/v2/items", "RateLimit": '"default";a=0;w=3600'},
        )
        self.assertEqual(dec.action, "FOLLOW_REDIRECT_IMMEDIATELY")
        self.assertTrue(dec.ratelimit_ignored)
        self.assertEqual(dec.wait_seconds, 0)

    def test_retry_after_strictly_overrides_window_w(self) -> None:
        dec = evaluate_http_response(
            429,
            {"RateLimit": '"default";a=0;w=5', "Retry-After": "120"},
        )
        self.assertEqual(dec.action, "BACKOFF_RETRY_AFTER")
        self.assertEqual(dec.wait_seconds, 120)
        self.assertEqual(dec.precedence_source, "Retry-After")

    def test_http_304_weak_etag_body_preservation_and_stale_age(self) -> None:
        self.assertTrue(weak_etag_matches('W/"rev-9"', '"rev-9"'))
        cached_payload = b'{"items":[1,2,3]}'
        dec = evaluate_http_response(
            304,
            {"ETag": 'W/"rev-9"', "Age": "180", "RateLimit": '"default";a=0;w=600'},
            body=b"",
            cached_etag='"rev-9"',
            cached_body=cached_payload,
        )
        self.assertTrue(dec.etag_matched)
        self.assertEqual(dec.preserved_body, cached_payload)
        self.assertTrue(dec.ratelimit_ignored)
        self.assertEqual(dec.wait_seconds, 0)

    def test_malformed_header_fail_open_and_window_clamp_and_rps_cap(self) -> None:
        dec_bad = evaluate_http_response(200, {"RateLimit": '"default";a=-5;w=60'})
        self.assertFalse(dec_bad.header_accepted)
        self.assertEqual(dec_bad.action, "FAIL_OPEN_IGNORE_MALFORMED_RATELIMIT")
        self.assertEqual(dec_bad.wait_seconds, 0)

        dec_clamp = evaluate_http_response(
            429,
            {"RateLimit": '"default";a=0;w=1000000'},
            max_window_cap_sec=600,
        )
        self.assertEqual(dec_clamp.wait_seconds, 600)

        dec_rps = evaluate_http_response(
            200,
            {"RateLimit": '"default";a=10000;w=1'},
            max_rps_cap=50.0,
        )
        self.assertEqual(dec_rps.paced_rps, 50.0)

    def test_rfc9457_problem_json_and_whittle_lock80(self) -> None:
        prob_body = json.dumps({
            "type": "https://iana.org/assignments/http-problem-types#abnormal-usage-detected",
            "status": 429,
            "violated-policies": ["default"],
        }).encode("utf-8")
        dec = evaluate_http_response(
            429,
            {"RateLimit": '"default";a=0;w=10'},
            body=prob_body,
            attempt=1,
        )
        self.assertEqual(dec.problem_type, ProblemTypeUri.ABNORMAL_USAGE_DETECTED)
        self.assertEqual(dec.wait_seconds, 80)

        b0 = compute_rfc9457_backoff_sec(ProblemTypeUri.QUOTA_EXCEEDED, 5, 0)
        b1 = compute_rfc9457_backoff_sec(ProblemTypeUri.QUOTA_EXCEEDED, 5, 1)
        b2 = compute_rfc9457_backoff_sec(ProblemTypeUri.QUOTA_EXCEEDED, 5, 2)
        self.assertTrue(b0 <= b1 <= b2)

        self.assertTrue(whittle_lock80_allow(80, 100))
        self.assertFalse(whittle_lock80_allow(81, 100))
        with self.assertRaises(TypeError):
            whittle_lock80_allow(True, 100)


if __name__ == "__main__":
    unittest.main()
