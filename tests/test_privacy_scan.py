# SPDX-License-Identifier: MIT
"""Tests for tools/privacy_scan.py. Samples are assembled at run time so this file stays clean."""
import contextlib
import importlib.util
import io
import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parent.parent
_SPEC = importlib.util.spec_from_file_location("privacy_scan", ROOT / "tools" / "privacy_scan.py")
scanner = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(scanner)

AT = "@"
PERSON = "someone.private" + AT + "mail-host.org"


def rules(text):
    return [rule for _, rule in scanner.findings(text)]


class RuleTests(unittest.TestCase):
    def test_email(self):
        self.assertEqual(rules(f"contact: {PERSON}, thanks"), ["email"])
        self.assertEqual(rules(f"\\texttt{{{PERSON}}}."), ["email"])

    def test_allowed_email(self):
        for address in (
            "12345+name" + AT + "users.noreply.github.com",
            "noreply" + AT + "anthropic.com",
            "git" + AT + "github.com:owner/repo.git",
            "reader" + AT + "example.org",
            "key" + AT + "o0.ingest.sentry.invalid",
        ):
            self.assertEqual(rules(address), [], address)

    def test_lookalike_domain_is_not_allowed(self):
        self.assertEqual(rules("x" + AT + "users.noreply.github.com.mail-host.org"), ["email"])
        self.assertEqual(rules("x" + AT + "notgithub.com"), ["email"])

    def test_allow_list_holds_digests_not_addresses(self):
        for digest in scanner.ALLOWED_ADDRESS_SHA256:
            self.assertRegex(digest, r"\A[0-9a-f]{64}\Z")

    def test_not_an_email(self):
        for text in ("uses: actions/checkout" + AT + "v4", "x" + AT + "2.F", "npm i pkg" + AT + "1.2.3", AT + "[simp]"):
            self.assertEqual(rules(text), [], text)

    def test_macro_names_and_url_user_parts_are_not_emails(self):
        self.assertEqual(rules("\\csname n" + AT + "ba.ratio\\endcsname{0.8}"), [])
        self.assertEqual(rules("https://user:word" + AT + "api.mail-host.org/v1"), [])
        self.assertEqual(rules("mailto:" + PERSON), ["email"])
        self.assertEqual(rules("https://mail-host.org/?to=" + PERSON), ["email"])

    def test_keys(self):
        for sample in (
            "ghp" + "_" + "A1b2" * 9,
            "github" + "_pat_" + "A1b2" * 9,
            "sk-" + "a1B2" * 8,
            "AIza" + "Sy01" * 9,
            "AKIA" + "ABCD" * 4,
            "xoxb-" + "1234" * 6,
            "-----BEGIN OPENSSH " + "PRIVATE KEY-----",
        ):
            self.assertEqual(rules(f"token={sample}"), ["key"], sample[:4])

    def test_network(self):
        for third in ("100.64", "100.99", "100.127"):
            self.assertEqual(rules(f"http://{third}.10.20:8080/"), ["cgnat"], third)
        for text in ("100.63.1.2", "100.128.1.2", "1100.64.1.2", "100.64.5", "ratio 100.75 100.80"):
            self.assertEqual(rules(text), [], text)
        self.assertEqual(rules("https://box.tail0a1b" + ".ts.net/x"), ["tailnet"])

    def test_home(self):
        self.assertEqual(rules("cd /home/" + "somebody/project"), ["home"])
        self.assertEqual(rules("C:\\\\Users\\\\" + "somebody\\\\x"), ["home"])
        self.assertEqual(rules("/home/runner/work and /home/<name>/x"), [])

    def test_phone(self):
        for text in ("+90 5" + "32 123 45 67", "05" + "321234567", "0(5" + "32) 123-45-67"):
            self.assertEqual(rules(f"tel {text}"), ["phone"], text)

    def test_integer_rows_are_not_phones(self):
        for text in ("12 0 0 532 123 45 67 0", "9 0532 123 45 67", "0.05321234567", "1053212345678"):
            self.assertEqual(rules(text), [], text)

    def test_line_numbers(self):
        self.assertEqual(scanner.findings(f"a\nb {PERSON}\n\n{PERSON}"), [(2, "email"), (4, "email")])


class RepositoryTests(unittest.TestCase):
    def setUp(self):
        holder = tempfile.TemporaryDirectory()
        self.addCleanup(holder.cleanup)
        self.root = Path(holder.name)
        self.git("init", "-q", "-b", "main")
        self.write("old.txt", PERSON)
        self.base = self.commit()

    def git(self, *args):
        env = {**os.environ, "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_SYSTEM": os.devnull}
        for role in ("AUTHOR", "COMMITTER"):
            env[f"GIT_{role}_NAME"] = "t"
            env[f"GIT_{role}_EMAIL"] = "t" + AT + "example.org"
        done = subprocess.run(["git", "-C", str(self.root), *args], env=env, check=True, capture_output=True, text=True)
        return done.stdout.strip()

    def write(self, name, text):
        (self.root / name).write_text(text, encoding="utf-8")

    def commit(self):
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "x")
        return self.git("rev-parse", "HEAD")

    def run_scan(self, *args, event=None):
        env = {}
        if event is not None:
            path = self.root / ".git" / "event.json"
            path.write_text(json.dumps(event), encoding="utf-8")
            env["GITHUB_EVENT_PATH"] = str(path)
        out = io.StringIO()
        with mock.patch.dict(os.environ, env), contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            code = scanner.main(["--root", str(self.root), *args])
        self.assertNotIn(PERSON, out.getvalue())
        self.assertNotIn("someone", out.getvalue())
        return code, out.getvalue()

    def test_whole_tree_reports_name_and_count_only(self):
        code, out = self.run_scan()
        self.assertEqual(code, 1)
        self.assertEqual(out.splitlines()[0], "old.txt: 1")

    def test_changed_ignores_files_that_did_not_change(self):
        self.write("new.txt", "nothing here")
        self.commit()
        event = {"pull_request": {"base": {"sha": self.base}}}
        code, out = self.run_scan("--changed", event=event)
        self.assertEqual((code, out), (0, "privacy scan: 1 files checked, 0 with findings\n"))
        self.write("new.txt", PERSON)
        self.commit()
        self.assertEqual(self.run_scan("--changed", event=event)[0], 1)
        self.assertEqual(self.run_scan("--changed", event={"before": self.base})[0], 1)

    def test_deleting_a_file_is_not_a_finding(self):
        (self.root / "old.txt").unlink()
        self.commit()
        self.assertEqual(self.run_scan("--base", self.base)[0], 0)

    def test_new_branch_push_falls_back_to_the_default_branch(self):
        self.git("update-ref", "refs/remotes/origin/main", self.base)
        self.write("new.txt", "nothing here")
        self.commit()
        self.assertEqual(self.run_scan("--changed", event={"before": "0" * 40})[0], 0)

    def test_missing_base_is_an_error_not_a_pass(self):
        self.assertEqual(self.run_scan("--changed", event={"before": "0" * 40})[0], 2)
        self.assertEqual(self.run_scan("--base", "nope")[0], 2)

    def test_address_in_a_file_name_is_not_echoed(self):
        self.write(PERSON, "nothing here")
        self.commit()
        code, out = self.run_scan("--base", self.base)
        self.assertEqual(code, 1)
        self.assertIn("(file name withheld): 1", out)

    def test_binary_files_are_skipped(self):
        (self.root / "old.txt").unlink()
        (self.root / "blob.bin").write_bytes(b"\0" + PERSON.encode())
        self.commit()
        self.assertEqual(self.run_scan()[0], 0)


if __name__ == "__main__":
    unittest.main()
