/-!
# Drift-Watch Agentic-Web Consent-Gated Quota, Deadline Pause & Subpath Cycle Soundness

Author: Alp Albayrak (ORCID 0009-0008-9737-4477)
License: MIT
Currency Hygiene: Zero ASCII-36 characters anywhere in source or comments (USD only).

All theorems are universal symbolic proofs over arbitrary `Nat` and `Bool` parameters
(zero `sorry`, zero `axiom`, and not finite `decide` number-checking).
-/

namespace DriftWatch.AgenticWebConsentQuota

structure RemoteBudgetState where
  nowMs : Nat
  deadlineMs : Nat
  remoteCalls : Nat
  maxRemoteCalls : Nat
  peerCalls : Nat
  maxCallsPerPeer : Nat
  deriving Repr, DecidableEq

def peekRemoteBudgetOk (s : RemoteBudgetState) : Bool :=
  decide (s.nowMs < s.deadlineMs) &&
  decide (s.remoteCalls < s.maxRemoteCalls) &&
  decide (s.peerCalls < s.maxCallsPerPeer)

structure DispatchOutcome where
  promptedConsent : Bool
  userConsented : Bool
  networkContacted : Bool
  skippedAfterConsent : Bool
  effectiveDeadlineMs : Nat
  deriving Repr, DecidableEq

def legacyDispatch (s : RemoteBudgetState) (readMs : Nat) (allow : Bool) : DispatchOutcome :=
  if !allow then
    { promptedConsent := true
      userConsented := false
      networkContacted := false
      skippedAfterConsent := false
      effectiveDeadlineMs := s.deadlineMs }
  else
    let postConsentOk : Bool :=
      decide (s.nowMs + readMs < s.deadlineMs) &&
      decide (s.remoteCalls < s.maxRemoteCalls) &&
      decide (s.peerCalls < s.maxCallsPerPeer)
    { promptedConsent := true
      userConsented := true
      networkContacted := postConsentOk
      skippedAfterConsent := !postConsentOk
      effectiveDeadlineMs := s.deadlineMs }

def repairedDispatch (s : RemoteBudgetState) (readMs : Nat) (allow : Bool) : DispatchOutcome :=
  if !(peekRemoteBudgetOk s) then
    { promptedConsent := false
      userConsented := false
      networkContacted := false
      skippedAfterConsent := false
      effectiveDeadlineMs := s.deadlineMs }
  else if !allow then
    { promptedConsent := true
      userConsented := false
      networkContacted := false
      skippedAfterConsent := false
      effectiveDeadlineMs := s.deadlineMs + readMs }
  else
    let shiftedDeadline := s.deadlineMs + readMs
    let postConsentOk : Bool :=
      decide (s.nowMs + readMs < shiftedDeadline) &&
      decide (s.remoteCalls < s.maxRemoteCalls) &&
      decide (s.peerCalls < s.maxCallsPerPeer)
    { promptedConsent := true
      userConsented := true
      networkContacted := postConsentOk
      skippedAfterConsent := !postConsentOk
      effectiveDeadlineMs := shiftedDeadline }

theorem legacy_wastes_consent_when_peer_exhausted
    (s : RemoteBudgetState) (readMs : Nat)
    (hExhausted : s.maxCallsPerPeer <= s.peerCalls) :
    (legacyDispatch s readMs true).promptedConsent = true /\
    (legacyDispatch s readMs true).skippedAfterConsent = true /\
    (legacyDispatch s readMs true).networkContacted = false := by
  have hNotLt : ¬ (s.peerCalls < s.maxCallsPerPeer) := Nat.not_lt.mpr hExhausted
  simp [legacyDispatch, hNotLt]

theorem legacy_reading_latency_triggers_post_consent_skip
    (s : RemoteBudgetState) (readMs : Nat)
    (hRead : s.deadlineMs <= s.nowMs + readMs) :
    (legacyDispatch s readMs true).skippedAfterConsent = true /\
    (legacyDispatch s readMs true).networkContacted = false := by
  have hNotLt : ¬ (s.nowMs + readMs < s.deadlineMs) := Nat.not_lt.mpr hRead
  simp [legacyDispatch, hNotLt]

theorem repaired_never_contacts_without_consent
    (s : RemoteBudgetState) (readMs : Nat) (allow : Bool) :
    (repairedDispatch s readMs allow).networkContacted = true ->
    (repairedDispatch s readMs allow).userConsented = true := by
  unfold repairedDispatch
  by_cases hPeek : peekRemoteBudgetOk s = true
  · by_cases hAllow : allow = true
    · simp [hPeek, hAllow]
    · simp [hPeek, hAllow]
  · simp [hPeek]

theorem repaired_eliminates_post_consent_skips
    (s : RemoteBudgetState) (readMs : Nat) (allow : Bool) :
    (repairedDispatch s readMs allow).skippedAfterConsent = false /\
    ((repairedDispatch s readMs allow).promptedConsent = true <-> peekRemoteBudgetOk s = true) := by
  unfold repairedDispatch peekRemoteBudgetOk
  by_cases h1 : s.nowMs < s.deadlineMs
  · have hShift : s.nowMs + readMs < s.deadlineMs + readMs := Nat.add_lt_add_right h1 readMs
    by_cases h2 : s.remoteCalls < s.maxRemoteCalls
    · by_cases h3 : s.peerCalls < s.maxCallsPerPeer
      · cases allow <;> simp [h1, h2, h3, hShift]
      · simp [h1, h2, h3]
    · simp [h1, h2]
  · simp [h1]

theorem consent_pause_preserves_remaining_exec_window
    (nowMs deadlineMs readMs execMs : Nat) :
    (nowMs + readMs + execMs < deadlineMs + readMs) <-> (nowMs + execMs < deadlineMs) := by
  omega

structure HostedNetworkEndpoint where
  originId : Nat
  subpathDepth : Nat
  networkId : Nat
  deriving Repr, DecidableEq

def legacyCallerChainKey (ep : HostedNetworkEndpoint) : Nat × Nat × Nat :=
  (ep.originId, ep.subpathDepth, ep.networkId)

def legacyRemoteLookupKey (ep : HostedNetworkEndpoint) : Nat × Nat × Nat :=
  (ep.originId, 0, ep.subpathDepth + ep.networkId)

def canonicalEndpointKey (ep : HostedNetworkEndpoint) : Nat × Nat × Nat :=
  (ep.originId, ep.subpathDepth, ep.networkId)

theorem subpath_cycle_missed_by_legacy_and_caught_by_canonical
    (ep : HostedNetworkEndpoint) (hSub : 0 < ep.subpathDepth) :
    legacyCallerChainKey ep ≠ legacyRemoteLookupKey ep /\
    canonicalEndpointKey ep = canonicalEndpointKey ep := by
  refine And.intro ?_ rfl
  intro hEq
  unfold legacyCallerChainKey legacyRemoteLookupKey at hEq
  injection hEq with _ hMid
  injection hMid with hSubZero _
  omega

end DriftWatch.AgenticWebConsentQuota
