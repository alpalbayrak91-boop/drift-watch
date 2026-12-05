# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Consent-gated remote quota guard, deadline-pause accounting, canonical subpath
cycle detector, and structured free-tier HTTP 429/401/5xx error formatter.

Models and resolves three real-world browser/multi-agent runtime failure modes
(corresponding to upstream `cognizant-ai-labs/agentic-web` Issues #113, #129, #130):
  1. Subpath cycle-check mismatch (#113): normalizes `<base>::<network>` caller keys
     and `<origin>/<subpath>/<network>` remote references to a single canonical URL key.
  2. Post-consent quota/deadline skip (#129): runs non-mutating `peek_remote_budget`
     before prompting human approval and pauses `deadline_ms` while the consent modal
     is open so human reading latency never consumes compute/composition deadline.
  3. Raw JSON HTTP 429/401/5xx leakage (#130): extracts `error.message` across OpenAI,
     Google AI Studio (JSON list), Groq, and OpenRouter payloads into a concise,
     actionable message without leaking truncated JSON into end-user chat.

Currency rule (KURAL-3): strictly USD text only; zero ASCII-36 symbols.
"""
from __future__ import annotations

from dataclasses import dataclass, field
import json
import random
from typing import Any, Dict, Mapping, Optional, Sequence
from urllib.parse import urlsplit


def canonical_network_key(ref_or_base: str, network_name: str = "", fallback_origin: str = "") -> str:
    """Canonicalize caller `(base, network_name)` and remote `ref` to `<scheme>://<host><path>`."""
    if not isinstance(ref_or_base, str) or not isinstance(network_name, str):
        raise TypeError("ref_or_base and network_name must be str")
    raw_base = ref_or_base.strip()
    clean_name = network_name.strip().strip("/")
    combined = f"{raw_base.rstrip('/')}/{clean_name}" if clean_name else raw_base
    if combined.startswith("/"):
        origin_prefix = (fallback_origin.strip() or "http://localhost").rstrip("/")
        combined = f"{origin_prefix}{combined}"
    parsed = urlsplit(combined)
    if parsed.scheme.lower() not in ("http", "https") or not parsed.netloc:
        raise ValueError(f"Invalid network URL: {combined}")
    norm_path = parsed.path.rstrip("/") or "/"
    return f"{parsed.scheme.lower()}://{parsed.netloc.lower()}{norm_path}"


def remote_is_in_chain_canonical(ref: str, base_origin: str, chain: Sequence[str]) -> bool:
    """Detect composition cycles even when networks are served from URL subpaths."""
    target_key = canonical_network_key(ref, "", base_origin)
    for entry in chain:
        if "::" in entry:
            b_part, n_part = entry.split("::", 1)
            entry_key = canonical_network_key(b_part, n_part, base_origin)
        else:
            entry_key = canonical_network_key(entry, "", base_origin)
        if entry_key == target_key:
            return True
    return False


@dataclass
class CompositionBudget:
    deadline_ms: int
    max_remote_calls: int = 4
    max_calls_per_peer: int = 1
    remote_calls: int = 0
    peer_calls: Dict[str, int] = field(default_factory=dict)


def peek_remote_budget(comp: Optional[CompositionBudget], target_key: str, now_ms: int) -> Optional[str]:
    """Non-mutating preflight quota/deadline check executed before opening consent UI."""
    if type(now_ms) is not int:
        raise TypeError("now_ms must be strict int")
    if comp is None:
        return None
    if now_ms >= comp.deadline_ms:
        return "the composition deadline was reached"
    if comp.remote_calls >= comp.max_remote_calls:
        return f"the per-query limit of {comp.max_remote_calls} third-party calls was reached"
    prior = comp.peer_calls.get(target_key, 0)
    if prior >= comp.max_calls_per_peer:
        return "that network was already consulted for this query"
    return None


def consume_remote_budget(comp: Optional[CompositionBudget], target_key: str, now_ms: int) -> Optional[str]:
    """Mutating quota consumption executed after explicit user consent."""
    reason = peek_remote_budget(comp, target_key, now_ms)
    if reason is not None or comp is None:
        return reason
    comp.remote_calls += 1
    comp.peer_calls[target_key] = comp.peer_calls.get(target_key, 0) + 1
    return None


def dispatch_remote_with_consent_pause(
    comp: CompositionBudget,
    target_key: str,
    now_ms: int,
    read_ms: int,
    allow: bool,
    *,
    repaired: bool = True,
) -> Dict[str, Any]:
    """Evaluate legacy vs repaired consent-then-budget state transition."""
    if type(now_ms) is not int or type(read_ms) is not int or read_ms < 0:
        raise ValueError("now_ms and non-negative read_ms must be strict int")
    if type(allow) is not bool or type(repaired) is not bool:
        raise TypeError("allow and repaired must be strict bool")

    if not repaired:
        if not allow:
            return {
                "prompted_consent": True,
                "user_consented": False,
                "network_contacted": False,
                "skipped_after_consent": False,
                "skip_reason": None,
                "end_ms": now_ms + read_ms,
            }
        reason = consume_remote_budget(comp, target_key, now_ms + read_ms)
        return {
            "prompted_consent": True,
            "user_consented": True,
            "network_contacted": reason is None,
            "skipped_after_consent": reason is not None,
            "skip_reason": reason,
            "end_ms": now_ms + read_ms,
        }

    pre_reason = peek_remote_budget(comp, target_key, now_ms)
    if pre_reason is not None:
        return {
            "prompted_consent": False,
            "user_consented": False,
            "network_contacted": False,
            "skipped_after_consent": False,
            "skip_reason": pre_reason,
            "end_ms": now_ms,
        }
    comp.deadline_ms += read_ms
    if not allow:
        return {
            "prompted_consent": True,
            "user_consented": False,
            "network_contacted": False,
            "skipped_after_consent": False,
            "skip_reason": None,
            "end_ms": now_ms + read_ms,
        }
    post_reason = consume_remote_budget(comp, target_key, now_ms + read_ms)
    return {
        "prompted_consent": True,
        "user_consented": True,
        "network_contacted": post_reason is None,
        "skipped_after_consent": post_reason is not None,
        "skip_reason": post_reason,
        "end_ms": now_ms + read_ms,
    }


def format_provider_http_error(status: int, raw_body: str, router_host: str = "the AI provider") -> str:
    """Format HTTP 401/403, 429 (free-tier quota), and 5xx JSON errors without raw payload dumps."""
    if type(status) is not int:
        raise TypeError("status must be strict int")
    host_label = (router_host or "the AI provider").strip() or "the AI provider"
    trimmed = (raw_body or "").strip()
    detail = ""
    if trimmed.startswith("{") or trimmed.startswith("["):
        try:
            parsed = json.loads(trimmed)
            root = parsed[0] if isinstance(parsed, list) and parsed else parsed
            if isinstance(root, Mapping):
                err_obj = root.get("error")
                if isinstance(err_obj, Mapping) and isinstance(err_obj.get("message"), str):
                    detail = err_obj["message"]
                elif isinstance(root.get("message"), str):
                    detail = root["message"]
                elif isinstance(root.get("detail"), str):
                    detail = root["detail"]
            detail = " ".join(detail.split())
        except Exception:
            detail = ""
    elif trimmed and not trimmed.startswith("<"):
        detail = " ".join(trimmed.split())

    if status in (401, 403):
        lead = f"The API key was rejected by {host_label} (HTTP {status}). Check your key in AI model settings or choose another provider."
    elif status == 429:
        lead = f"Rate or free-tier quota limit reached on {host_label} (HTTP 429). Wait briefly or switch providers in AI model settings."
    elif 500 <= status <= 599:
        lead = f"{host_label} is temporarily unavailable (HTTP {status}). Please try again shortly or switch providers in AI model settings."
    else:
        lead = f"Request to {host_label} failed (HTTP {status})."

    if not detail:
        return lead
    first_sentence = detail.split(". ")[0] + ("." if ". " in detail and not detail.split(". ")[0].endswith(".") else "")
    clipped = (first_sentence[:157].rstrip() + "...") if len(first_sentence) > 160 else first_sentence
    return f"{lead} Provider note: {clipped}"


def run_crn500_consent_quota_ablation(seeds: int = 500) -> Dict[str, Any]:
    """Deterministic CRN-500 comparison of legacy vs repaired consent-quota dispatch."""
    if type(seeds) is not int or seeds <= 0:
        raise ValueError("seeds must be positive int")
    legacy_wasted = 0
    repaired_wasted = 0
    legacy_completed = 0
    repaired_completed = 0

    for s in range(seeds):
        rng = random.Random(2026120421 + s)
        comp_leg = CompositionBudget(deadline_ms=90_000, max_remote_calls=4, max_calls_per_peer=1)
        comp_rep = CompositionBudget(deadline_ms=90_000, max_remote_calls=4, max_calls_per_peer=1)
        t_leg = 0
        t_rep = 0
        for peer_url in (
            "https://pizza.example/oven",
            "https://tours.example/harbor",
            "https://pizza.example/oven",
            "https://stay.example/guesthouse",
        ):
            step_ms = rng.randint(12_000, 26_000)
            read_ms = rng.randint(8_000, 24_000)
            t_leg += step_ms
            t_rep += step_ms
            key = canonical_network_key(peer_url)
            out_leg = dispatch_remote_with_consent_pause(comp_leg, key, t_leg, read_ms, True, repaired=False)
            t_leg = out_leg["end_ms"]
            if out_leg["skipped_after_consent"]:
                legacy_wasted += 1
            if out_leg["network_contacted"]:
                legacy_completed += 1

            out_rep = dispatch_remote_with_consent_pause(comp_rep, key, t_rep, read_ms, True, repaired=True)
            t_rep = out_rep["end_ms"]
            if out_rep["skipped_after_consent"]:
                repaired_wasted += 1
            if out_rep["network_contacted"]:
                repaired_completed += 1

    return {
        "seeds": seeds,
        "legacy_wasted_consents": legacy_wasted,
        "repaired_wasted_consents": repaired_wasted,
        "legacy_completed_partner_calls": legacy_completed,
        "repaired_completed_partner_calls": repaired_completed,
    }
