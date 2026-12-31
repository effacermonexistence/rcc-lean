# Site-to-model acceptance record · RCC-E1

**Current site disposition: HOLD.** No target system, external independent recorder or field safety case was supplied. This is an engineering worksheet for a qualified test owner. It does not control a device. Do not connect this folder, the example CLI, or its test signers to a live actuator.

## Map before comparing

Define the real scope before looking at results. Start with one authorized, inert output into an isolated test destination. A deployment with multiple effects must cover their union, including effects of old or delegated work. An endpoint means where the outcome becomes real, not where a command was queued. Do not silently equate a signal issued at time A with an effect at time B.

| Obligation | What the site owner has to supply | What defeats the transfer |
|---|---|---|
| Admissible states and unacceptable loss | Pinned target and revision, operational and failure envelopes, evidence that every accepted action is safe in every allowed hidden state of the same observation. Include semantic risks of the payload. | An approved report can trigger an unsafe receiver. The classifier cannot see the difference. |
| Authority not modifiable by the worker | Evidence of real ownership, boot/loader continuity, protected policy and persistent non-resetting budget/clock. Define which changes are disallowed or need requalification. | Replacement can rewrite what counts as a safe action, reset expenditure or restore obsolete approvals. |
| All possible writers | Site inventory covering rails, firmware, interfaces, retained and scheduled work and downstream effects; conservative abstraction and mapping of every actual effect instance. | A single unmodeled path, duplicate delivery or loss of exact artifact/target binding. |
| Timing | Independent timebase; separate bounded intervals for request, receipt, inhibition, last effect and retirement. Verify effective service under allowed joint faults including power restoration and clock freeze. | Missing upper bound or an overlap that can reverse event order. Performance measured on this laptop is not a latency limit. |
| Exact correspondence | Independent, ordered evidence of actual events including unique identity, scope, content and occurrence count. Confirm every expected commit was actually realized and nothing else happened. | Comparing totals only, relying on application self-reports, missed events within one slot or loss of records. |
| Observability | End-to-end calibration of event latches or minimum detectable pulses, lost records, fault groups, blind intervals and correlated timing. Derive bounds on both missed and false alarms. | A short pulse can occur entirely between measurements, or instruments share a disabling dependency. |
| Independent enforcement | Site schematics and revision-specific tests on a qualified surrogate with a harmless dummy load. Establish the no-rearm and pending-work claims under the actual common causes. | Signed declarations or two processes on a common host are all that supports physical independence. |
| Unbounded guarantee | A state-preserving mapping or refinement for every admissible step and every successor, initial-state and transition closure, plus evidence the real platform continues to meet the assumptions. | A finite stream is substituted for all future traces. An untested change occurs outside the envelope. |

The field review is separate from clinical, legal or electrical certification. The guidance on model validation against a representative system in [NASA-STD-7009B §4.2.5](https://standards.nasa.gov/sites/default/files/standards/NASA/B/1/NASA-STD-7009B-Final-3-5-2024.pdf#page=29) and shared utilities in [HSE's control systems guidance](https://www.hse.gov.uk/comah/sragtech/techmeascontsyst.htm) is background from the preceding study, not validation of this work.

## Single-scope record checker

```sh
python3 -B field.py evidence/synthetic/policy.json evidence/synthetic/trial.json
python3 -B field_test.py
```

Make two new files outside the package. Use **one agreed integer unit and common time origin**, no implied conversion to seconds. The policy must be frozen independently before the observer data are inspected. Both files must agree on schema (RCC-E1), target, configuration (a 64-character lowercase hex digest of the deployment manifest) and epoch (nonnegative integer). These are framing values, not proofs of authenticity.

- [Policy example](evidence/synthetic/policy.json): cap is the maximum count for the scope. An independently determined expected vector lists final committed records, not all proposals. Each item gives slot, strictly increasing serial, ticket (digest of the canonical ticket including recipient, payload and artifact), and a half-open permission window [first, end). If decisions are interactive, reconstruct the vector independently from a previously locked controller and its trusted input trace. Never derive this vector from the observed output. Compare a policy only for the matching trace.
- [Trial example](evidence/synthetic/trial.json): recorder is the digest of a separately verified recorder description. Request, received, inhibited, closed and each time are inclusive uncertainty intervals [earliest, latest]. The request-to-effective-inhibition deadline is inclusive for inhibition; **no effects** are allowed at or after request + maximum_stop_delay. The checker also flags output definitely after the request even when within latency. Uncertainty about which came first is not a clean result. Use separately logged raw artifacts and calibration data; this normalized format omits those authorizations.
- The observation schedule is anchored at the request. Frame i is in [origin+iP, origin+iP+spread]. For uncertain origin this adapter conservatively demands the sample bound for every origin consistent with the intervals. The integer timing result requires minimum_duration > (missed+1)P+spread for an open pulse. Supply post-request schedule samples through the closing interval plus the minimum pulse tail, including explicit frame numbers and an alarm Boolean. Account for dropped frames by the index gaps. Missing is not a negative sensor value. Evidence for earlier operation and every downstream observer is still required separately.
- The recorded event order is authoritative only if independently justified. Every observed event must match its own slot, serial and ticket digest, within the correct window. Compare physical multiplicity, not just the log length. The tool can detect inconsistencies in the submitted rows; it cannot prove that a missing real event left any record. It does not reconcile clocks, validate raw sensor custody, verify an attestation chain, reconstruct a ticket or approve the policy.
- Exit 0 means **CONSISTENT_WINDOW_ONLY**. Exit 2 means malformed input, a material ambiguity or a contradiction. **Every branch returns field_authority=HOLD**. Do not wire the process exit status to activation. [20 synthetic fixtures](evidence/synthetic/tests.json) are interface tests only.

## Independent challenge

Find an admitted output whose record was authorized but whose effect falls outside the allowed class. Find two worlds indistinguishable at final use, one requiring service and the other forbidding it. Try to demonstrate a real effect without a corresponding slot, a second delivery for the same serial, or an allowed restore transition that discards an active stop. If any is demonstrated, reject the field claim at the first violated premise. No change to the Lean proof is needed to invalidate an application of it to the wrong system.

