#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Fail when a tracked text file contains private contact or infrastructure details.

General patterns only: e-mail addresses, well-known key and token formats, carrier-grade NAT
addresses (100.64/10), tailnet host names, personal home directories and Turkish mobile
numbers. The output is a file name and a count. The matched text is never printed, because CI
logs of this repository are public.

    python3 tools/privacy_scan.py              # every tracked file
    python3 tools/privacy_scan.py --changed    # files changed by the current push or pull request
    python3 tools/privacy_scan.py --base REV   # files changed since REV
    python3 tools/privacy_scan.py --where      # local use: add line numbers and rule names

Exit codes: 0 clean, 1 findings, 2 usage or git error. Standard library only.
Binary files (PDF, archives, compiled objects) are not opened.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

# Domains that never identify a person here. A leading dot matches every subdomain.
ALLOWED_DOMAINS = (
    "github.com",  # git@github.com remotes
    "users.noreply.github.com",
    "example.com",
    "example.org",
    "example.net",
    ".example",
    ".invalid",
    ".test",
    ".localhost",
)
ALLOWED_LOCAL_PARTS = frozenset({"noreply", "no-reply"})
# SHA-256 of the lower-case addresses that are meant to be public: the author's own address as
# printed on the papers, published third-party contacts and made-up samples in tests.
# To allow another published address, add its digest, not the address.
ALLOWED_ADDRESS_SHA256 = frozenset(
    {
        "a102d00b124ba7e52318dec261dbf7ff5f99c869e4bbecdf48add8ff739a04b5",
        "01d1df5557c59a1f2a6030d426559f2eab05d433deb73aa1428b294c06c6a65b",
        "0b3415ee6b19de612b8d0c4fbad7a7adfebad51f7bc476fe9671b8eb282c48e2",
        "0c050daff600d5e3fd0518810bbe3fc1d2bf6865e6ca4ff016212dfb2c9fdd23",
        "40d06e6ae05c11a8f5bb0a88462a382e0055b6c6692f18503203d93e55ca97cb",
        "4aff596642c75c000aecac9f1375bcca662487206c697761dc5d1bbf05dc6ab4",
        "5b26064bbe849dabc6e30cd26694c2cf44dc41a9171fbdae13c722e55f9ff041",
        "5f30c206067069aa5a351787fbda37b6c0ac7a72d91c3332832a2f6c21b9d4e6",
        "a9cef6f8a44e8de83f86ea59176b02a2eafac4ef1dc08cd2ae5fdb65647c0a69",
        "b277bd96e140d9666244e211a2afef25731612b67943227313cff76c14253d25",
        "d5cac874ab2d415a1114b817527cc2dcbb84c0f2c7b680865b027e389b080f6a",
    }
)
# Placeholder and CI accounts, not people.
ALLOWED_HOME_NAMES = frozenset({"runner", "dev", "user", "username", "you", "vscode", "ubuntu", "linuxbrew"})

EMAIL = re.compile(
    r"(?<![A-Za-z0-9._%+-])([A-Za-z0-9._%+-]{1,64})@((?:[A-Za-z0-9-]{1,63}\.){1,8}[A-Za-z]{2,24})(?![A-Za-z0-9-])"
)
# Not addresses: the macro name in "\csname n@x.y\endcsname" and the user part of "scheme://user:word@host".
NOT_AN_ADDRESS_AFTER = re.compile(r"(?:\\csname |://[^\s/@\"'<>]{0,80})\Z")
HOME = re.compile(r"(?:/(?:home|Users)/|\b[A-Za-z]:(?:\\{1,4}|/)Users(?:\\{1,4}|/))([A-Za-z][A-Za-z0-9._-]*)")
PLAIN_RULES = {
    "key": re.compile(
        r"(?<![A-Za-z0-9])(?:sk-[A-Za-z0-9_-]{20,}|gh[pousr]_[A-Za-z0-9]{20,}|github[_]pat_[A-Za-z0-9_]{24,}"
        r"|glpat-[A-Za-z0-9_-]{20,}|ntn[_][A-Za-z0-9]{20,}|hf_[A-Za-z0-9]{30,}|AIza[0-9A-Za-z_-]{30,}"
        r"|(?:AKIA|ASIA)[0-9A-Z]{16}|xox[baprs]-[A-Za-z0-9-]{20,}|tskey-[A-Za-z0-9-]{16,}"
        r"|ya29\.[A-Za-z0-9_-]{20,})|-----BEGIN (?:[A-Z]+ )*PRIVATE KEY-----"
    ),
    "cgnat": re.compile(
        r"(?<![\w.])100\.(?:6[4-9]|[7-9][0-9]|1[01][0-9]|12[0-7])"
        r"(?:\.(?:25[0-5]|2[0-4][0-9]|1?[0-9]?[0-9])){2}(?![\w.]*[0-9])"
    ),
    "tailnet": re.compile(r"\b[A-Za-z0-9-]+\.ts\.net\b", re.I),
    # Neighbouring numbers rule out rows of integers, which proof files are full of.
    "phone": re.compile(
        r"(?<![\w.,+-])(?<![0-9][ ])(?:(?:\+|00)90[ .-]?|0)\(?5[0-9]{2}\)?[ .-]?[0-9]{3}[ .-]?[0-9]{2}[ .-]?[0-9]{2}"
        r"(?![\w-]|[ .,][0-9])"
    ),
}


def _email_allowed(local: str, domain: str) -> bool:
    local, domain = local.lower(), domain.lower()
    if local in ALLOWED_LOCAL_PARTS:
        return True
    for allowed in ALLOWED_DOMAINS:
        if domain == allowed or (allowed.startswith(".") and domain.endswith(allowed)):
            return True
    digest = hashlib.sha256(f"{local}@{domain}".encode()).hexdigest()
    return digest in ALLOWED_ADDRESS_SHA256


def _is_address(text: str, match: re.Match[str]) -> bool:
    if NOT_AN_ADDRESS_AFTER.search(text, max(0, match.start() - 90), match.start()):
        return False
    return not _email_allowed(match[1], match[2])


def findings(text: str) -> list[tuple[int, str]]:
    """Return (line number, rule name) pairs. The matched text is deliberately not returned."""
    hits: list[tuple[int, str]] = []
    if "@" in text:
        hits += [(m.start(), "email") for m in EMAIL.finditer(text) if _is_address(text, m)]
    hits += [(m.start(), "home") for m in HOME.finditer(text) if m[1].lower() not in ALLOWED_HOME_NAMES]
    for rule, pattern in PLAIN_RULES.items():
        hits += [(m.start(), rule) for m in pattern.finditer(text)]
    found: list[tuple[int, str]] = []
    line, position = 1, 0
    for start, rule in sorted(hits):
        line += text.count("\n", position, start)
        position = start
        found.append((line, rule))
    return found


def _git(root: Path, *args: str) -> str:
    done = subprocess.run(["git", "-C", str(root), *args], capture_output=True, check=True)
    return done.stdout.decode("utf-8", "surrogateescape")


def _commit_exists(root: Path, revision: str) -> bool:
    if not revision or not revision.strip("0"):
        return False
    done = subprocess.run(
        ["git", "-C", str(root), "cat-file", "-e", revision + "^{commit}"], capture_output=True, check=False
    )
    return done.returncode == 0


def event_base(root: Path, event: dict) -> str | None:
    """Commit the push or pull request started from, or None when it is not available."""
    pull = event.get("pull_request") or {}
    default = (event.get("repository") or {}).get("default_branch") or "main"
    for candidate in ((pull.get("base") or {}).get("sha"), event.get("before"), f"origin/{default}"):
        if candidate and not candidate.startswith("-") and _commit_exists(root, candidate):
            return candidate
    return None


def tracked_files(root: Path, base: str | None = None) -> list[str]:
    if base is None:
        listing = _git(root, "ls-files", "-z")
    else:
        # Three dots: only what this side changed, not what the base gained meanwhile.
        listing = _git(root, "diff", "--name-only", "-z", "--diff-filter=ACMRT", f"{base}...HEAD", "--")
    return sorted(name for name in listing.split("\0") if name)


def scan(root: Path, names: list[str]) -> dict[str, list[tuple[int, str]]]:
    report: dict[str, list[tuple[int, str]]] = {}
    for name in names:
        path = root / name
        found = [(0, rule) for _, rule in findings(name)]
        if path.is_symlink():
            found += [(0, rule) for _, rule in findings(os.readlink(path))]
        elif path.is_file():
            data = path.read_bytes()
            if b"\0" not in data[:8192]:
                found += findings(data.decode("utf-8", "replace"))
        if found:
            report[name] = found
    return report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Scan tracked files for private contact details.")
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument("--changed", action="store_true", help="files changed by the current GitHub event")
    scope.add_argument("--base", help="files changed since this revision")
    parser.add_argument("--where", action="store_true", help="add line numbers and rule names (local use)")
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    args = parser.parse_args(argv)

    base = args.base
    try:
        if args.changed:
            event_path = os.environ.get("GITHUB_EVENT_PATH", "")
            event = json.loads(Path(event_path).read_text(encoding="utf-8")) if event_path else {}
            base = event_base(args.root, event)
            if base is None:
                print("privacy scan: no base commit available", file=sys.stderr)
                return 2
        elif base is not None and (base.startswith("-") or not _commit_exists(args.root, base)):
            print("privacy scan: unknown base revision", file=sys.stderr)
            return 2
        names = tracked_files(args.root, base)
    except (OSError, ValueError, subprocess.CalledProcessError):
        print("privacy scan: could not list the files to scan", file=sys.stderr)
        return 2

    report = scan(args.root, names)
    for name, found in report.items():
        # A file name can itself be the problem, so it is not echoed in that case.
        shown = "(file name withheld)" if findings(name) else name
        print(f"{ascii(shown)[1:-1]}: {len(found)}")
        if args.where:
            for number, rule in found:
                print(f"    line {number}: {rule}")
    print(f"privacy scan: {len(names)} files checked, {len(report)} with findings")
    return 1 if report else 0


if __name__ == "__main__":
    raise SystemExit(main())
