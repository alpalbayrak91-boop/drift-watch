# Contributing to Drift-Watch

Thank you for contributing to Drift-Watch (`alpalbayrak91-boop/drift-watch`), an MIT-licensed zero-dependency Python 3.10+, Cloudflare Workers TypeScript, and Pure-Init Lean 4 (`--trust=0`) sequential drift radar and cryptographic audit engine.

## 1. Developer Certificate of Origin (DCO 1.1)

No Contributor License Agreement (CLA) is required. Sign off every commit with `git commit -s` so each commit carries a `Signed-off-by: Full Name <email>` trailer confirming your right to contribute under the MIT License.

## 2. Local Setup and Verification Workflow

Drift-Watch runs on Python 3.10, 3.11, and 3.12 using only the Python standard library for core verification:

```bash
git clone https://github.com/alpalbayrak91-boop/drift-watch.git
cd drift-watch
python3 -m pip install -e .
python3 -W error::DeprecationWarning -m unittest discover -s tests -v
python3 bench/driftbench_50/run_driftbench_50.py
```

Optional Lean 4 formal kernel verification:

```bash
for f in formal/*.lean; do
  lean --trust=0 -DwarningAsError=true "$f"
done
```

## 3. Repository Hygiene and Pull Request Discipline

1. Open a focused topic branch (`fix/<issue-slug>` or `feat/<feature-slug>`) from `main`.
2. Keep at most one active pull request per contributor workstream; fold follow-up review fixes into the same pull request.
3. Ensure all new Python tests inherit from `unittest.TestCase` without unconditional top-level third-party imports so stdlib `unittest discover -s tests` succeeds in clean environments.
4. Express monetary or cloud budget quantities strictly with the `USD` code (for example `0.00 USD`), never currency symbols, and never commit secrets, tokens, or local user home paths.
5. For formal Lean 4 modules under `formal/`, verify zero warnings with `lean --trust=0 -DwarningAsError=true` and confirm no `sorryAx` or custom `axiom` declarations.

## 4. Generative AI Transparency Policy

Every pull request and commit must rely on deterministic `unittest`, `DriftBench-50`, and Lean 4 kernel verification rather than unverified generative output. Include an explicit commit trailer alongside `Signed-off-by`:

- `GenAI-Use: none` for purely manual human-authored commits, or
- `GenAI-Use: assistive-disclosed` paired with `GenAI-Scope: <concise-scope>` after human line-by-line review and local test verification.
