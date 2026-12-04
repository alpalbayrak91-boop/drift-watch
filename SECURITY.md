# Security Policy

## Scope and Fail-Closed Security Boundaries (Drift-Watch v4.1.0)

Drift-Watch monitors API, MCP, policy, and cloud quota endpoints using zero-dependency Python 3.10+ and Cloudflare Workers TypeScript modules with deterministic sequential statistics and cryptographic audit receipts. All polling, parsing, and receipt verification components enforce bounded resource limits and fail-closed rejection:

- **Conditional HTTP polling and SSRF discipline:** Coprime Weyl HTTP 304 scheduling (`RFC 9110` `If-None-Match` / `If-Modified-Since`) operates on caller-configured endpoint manifests; callers must validate user-supplied target URLs against private/link-local address ranges before enabling outbound fetches.
- **Deterministic canonicalization and transparency receipts:** Receipt hashing uses V8-exact `RFC 8785` JSON Canonicalization Scheme (JCS) and `O(log N)` `RFC 6962` Merkle inclusion/consistency proofs. Receipts verify structural integrity deterministically; for external non-repudiation across trust boundaries, pair receipts with signed transparency logs or external timestamping.
- **Fail-closed budget and sunset guards:** Multi-cliff API sunset, surcharge, and quota-reset guards reject invalid timestamps, negative thresholds, and malformed headers rather than silently passing.
- **Zero-axiom Lean 4 formal kernel:** All 26 formal modules under `formal/` compile with `lean --trust=0 -DwarningAsError=true` using pure Lean `Init` without custom axioms.

## Supported Versions

| Version | Supported |
| ------- | --------- |
| 4.1.x   | Yes       |
| < 4.1.0 | No        |

## Reporting a Vulnerability

Please open a private GitHub Security Advisory at `https://github.com/alpalbayrak91-boop/drift-watch/security` with a minimal synthetic reproduction fixture (never include live credentials, private API tokens, or production secrets). Target initial triage is within 72 hours.
