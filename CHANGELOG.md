# Changelog

All notable changes to `drift-watch` are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Added
- `PomdpInflightLeaseTracker` v1.2 in-flight lease escrow, stale-sibling auto-reaper, idempotent late settlement, RFC 9110 HTTP 304 settlement, sovereign GPU circuit breaker, and 14 Lean 4 soundness theorems (`DriftWatchPomdpInflightLeaseSoundness.lean`) wired into `verify-lean4` CI.
- OSS repository governance files (`SECURITY.md`, `CONTRIBUTING.md`, `CODE_OF_CONDUCT.md`, `funding.json`, `.github/FUNDING.yml`) (`5aea920`, `509ea39`).
- `HazardWhittleQuotaRouter` v2.1 rollover, reaper, and HTTP 402 guard with 10 Lean 4 soundness theorems (`DriftWatchHazardWhittleRolloverReaperSoundness.lean`) wired into `verify-lean4` CI (`a0840db`, `4046b77`).
- Batch, cache, and ramp 2PCRL v2 quota guard with Lean 4 soundness proof (`b25c19f`).
- Pandora + NC4 + Polymatroid + 12-API dialect guard with 26 Lean 4 soundness theorems (`2885cd9`).
- `CoupledResetWhittleEngine` with 15 Lean 4 theorems and dialect router `CX-A..CX-F` fixes (`338357f`).

## [4.1.0] - 2026-12-04

### Added
- Coupled agentic search escrow covering Tavily, Exa, and Firecrawl v2 Zero-Data-Retention (ZDR) matrix (`3428925`).
- January 1, 2027 Gemini 3.8-flash 2x tariff guard and December 15 Gemini 4 redirect guard (`7812623`, `3428925`).
- 22 Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true`) formal soundness modules wired into CI (`9162fd1`).
- Tri-scale epoch-ms / Go-duration `HazardWhittleQuotaRouter`, scholarly hub tariff/304 guard, inference Whittle v2 guard, and Voyage-4 asymmetric sync guard (`30998ce`, `ab04374`, `fcd8a7b`).

### Fixed
- `__all__` package exports and Firecrawl v1 URL / 2500-cap edge cases (`7812623`, `3428925`).

## [4.0.0] - 2026-11-27

### Added
- Sequential statistical change-point and anytime-valid control (`src/drift_watch/sequential_cusum.py`): two-sided Page-Hinkley and Lorden-Moustakides CUSUM plus Ville non-negative supermartingale e-process false-alarm bound.
- Coprime Weyl equispaced HTTP 304 scheduler (`src/drift_watch/weyl_scheduler.py`) with RFC 9110 strong ETag `If-None-Match` bandwidth reduction (78.15%) and `DETERMINISTIC_REGEX_ONLY` zero-neuron cliff shield.
- V8-exact RFC 8785 JCS and O(log N) incremental frontier RFC 6962 Merkle transparency log (`src/drift_watch/merkle_transparency.py`) with OASIS SARIF v2.1.0 (`DW-DRIFT-001..005`).
- Bit-exact Python 3.10-3.12 to Cloudflare Workers TypeScript WebCrypto parity (`worker/cf_drift_watch_v4.ts`).
- Machine-checked Pure-Init Lean 4 soundness (`formal/DriftWatchV4Formal.lean`, `formal/DriftWatchStreamSoundness.lean`) and reproducible `DriftBench-50` benchmark (`bench/driftbench_50/`, 0.0000 USD egress).

## [3.9.1] - 2026-11-25

### Changed
- Disjoint `UNION ALL` cold-start query pinned to partial index `idx_dw_targets_cold_start` and idempotent `INSERT OR IGNORE` D1 seeding.
- Ephemeral Wrangler config generation in `scripts/deploy_cloudflare.py` so tracked `wrangler.toml` never stores live D1 UUIDs.
- Hardened Worker `fetch()` with GET/HEAD enforcement (405), `/health` and `/healthz` parity, JSON 404, and Strict-CSP3 + `X-Content-Type-Options: nosniff` headers.

## [3.9.0] - 2026-11-25

### Added
- 40 seeded policy, grant, and cloud free-tier targets (`W01..W40`) with unique modular Weyl phase offsets and 0-SCAN D1 / SQLite partial indexes.
- December 1, 2026 Cloudflare Observability split-billing shield (`head_sampling_rate = 0.10`, `invocation_logs = false`, `traces.enabled = false`).
- Multi-standard quota envelope parser (IETF RateLimit, Anthropic ISO-8601, OpenAI Go-duration, `X-RateLimit`, `Retry-After`) and zero-dependency Python 3.12 PEP 3333 WSGI scale-to-zero edge mirror.

[Unreleased]: https://github.com/alpalbayrak91-boop/drift-watch/compare/v4.1.0...HEAD
[4.1.0]: https://github.com/alpalbayrak91-boop/drift-watch/compare/v4.0.0...v4.1.0
[4.0.0]: https://github.com/alpalbayrak91-boop/drift-watch/compare/v3.9.1...v4.0.0
[3.9.1]: https://github.com/alpalbayrak91-boop/drift-watch/compare/v3.9.0...v3.9.1
[3.9.0]: https://github.com/alpalbayrak91-boop/drift-watch/releases/tag/v3.9.0
