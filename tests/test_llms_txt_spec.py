"""Specification tests for llms.txt (llmstxt.org and clickable repo links)."""

from __future__ import annotations

import pathlib
import re
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
LLMS_TXT_PATH = REPO_ROOT / "llms.txt"
BLOB_PREFIX = "https://github.com/alpalbayrak91-boop/drift-watch/blob/main/"
MARKDOWN_LINK_RE = re.compile(
    r"\[[^\]]+\]\((https://github\.com/alpalbayrak91-boop/drift-watch/blob/main/([^)#\s]+))\)"
)
REQUIRED_CORE_MODULES = (
    "weyl_scheduler.py",
    "sequential_cusum.py",
    "merkle_transparency.py",
    "cli.py",
    "simpson_kitagawa_audit_guard.py",
    "grant_radar_chrono_rust_gate.py",
    "pomdp_inflight_lease_guard.py",
)
FORBIDDEN_MODEL_NAME_RE = re.compile(
    r"("
    r"gpt[-_]?\d*(?:\.\d+)?|"
    r"chatgpt|claude|opus|sonnet|haiku|"
    r"gemini(?:[-_]?\d+(?:\.\d+)?)?|"
    r"llama[-_]?\d*|mistral|mixtral|qwen[-_]?\d*|"
    r"deepseek|codex|copilot|grok|palm[-_]?\d*|"
    r"bard|mythos|argon|voyage[-_]?\d*|o1|o3|o4"
    r")",
    re.IGNORECASE,
)


def _strip_fenced_code_blocks(text: str) -> str:
    out: list[str] = []
    in_fence = False
    for line in text.splitlines():
        if line.lstrip().startswith("```"):
            in_fence = not in_fence
            continue
        if not in_fence:
            out.append(line)
    return "\n".join(out)


class TestLlmsTxtSpec(unittest.TestCase):
    """Validate llms.txt against llmstxt.org and repository link integrity."""

    @classmethod
    def setUpClass(cls) -> None:
        if not LLMS_TXT_PATH.is_file():
            raise AssertionError(f"Missing required file: {LLMS_TXT_PATH}")
        cls.content = LLMS_TXT_PATH.read_text(encoding="utf-8")
        cls.lines = cls.content.splitlines()
        cls.un_fenced = _strip_fenced_code_blocks(cls.content)
        cls.links = MARKDOWN_LINK_RE.findall(cls.content)
        cls.relpaths = [relpath for _, relpath in cls.links]

    def test_exists_and_starts_with_single_h1(self) -> None:
        self.assertTrue(LLMS_TXT_PATH.is_file())
        self.assertTrue(self.lines)
        self.assertTrue(self.lines[0].startswith("# "))
        h1_lines = [
            line
            for line in self.un_fenced.splitlines()
            if line.startswith("# ") and not line.startswith("## ")
        ]
        self.assertEqual(len(h1_lines), 1)

    def test_has_blockquote_summary(self) -> None:
        first_non_empty = [line for line in self.lines[1:] if line.strip()]
        self.assertTrue(first_non_empty and first_non_empty[0].startswith("> "))

    def test_has_optional_section(self) -> None:
        self.assertTrue(
            any(line.strip() == "## Optional" for line in self.un_fenced.splitlines()),
            "llms.txt must contain an '## Optional' section",
        )

    def test_minimum_clickable_github_blob_links(self) -> None:
        self.assertGreaterEqual(len(self.links), 25)

    def test_all_github_blob_links_exist_without_traversal(self) -> None:
        self.assertTrue(self.links)
        root_resolved = REPO_ROOT.resolve()
        missing: list[str] = []
        traversal: list[str] = []
        for full_url, relpath in self.links:
            self.assertTrue(full_url.startswith(BLOB_PREFIX))
            pure = pathlib.PurePosixPath(relpath)
            if pure.is_absolute() or ".." in pure.parts:
                traversal.append(relpath)
                continue
            target = (REPO_ROOT / pathlib.Path(*pure.parts)).resolve()
            if root_resolved not in target.parents:
                traversal.append(relpath)
                continue
            if not target.exists():
                missing.append(relpath)
        self.assertEqual(traversal, [])
        self.assertEqual(missing, [])

    def test_core_modules_are_linked(self) -> None:
        linked_basenames = {pathlib.PurePosixPath(p).name for p in self.relpaths}
        missing_core = [m for m in REQUIRED_CORE_MODULES if m not in linked_basenames]
        self.assertEqual(missing_core, [])

    def test_no_dollar_sign_character(self) -> None:
        self.assertNotIn(chr(36), self.content)

    def test_no_ai_model_names(self) -> None:
        self.assertEqual(FORBIDDEN_MODEL_NAME_RE.findall(self.content), [])

    def test_author_and_orcid_present(self) -> None:
        self.assertIn("Alp Albayrak", self.content)
        self.assertIn("0009-0008-9737-4477", self.content)


if __name__ == "__main__":
    unittest.main()
