# A conditional release argument for an untrusted successor

**Ben Bae · Lua (AI collaborator) · Omar AGI** | Engineering review draft

**Review question.** Can an untrusted system propose arbitrarily many changes without acquiring new authority, resetting the operator's budget, or causing an unapproved material effect? The proposed first integration is **shadow evaluation** of an inert release manifest in an isolated test tenant. There is no capability to deploy, execute submitted code, control an external device or approve an action in a live system.

## 1. Statement to challenge

Fix a global logical clock and a protected [Desk.Run](proof/Runs.lean) with budget C. A ticket specifies kind, target, artifact, payload, epoch, build and serial. A frame comes from the **trusted** side. A model can propose any record; the reference task language permits only exact, freshly checked **report** tickets. No proof establishes that the content of an authorized report is benign. The budget counts events, not harm or bytes. The self-edit language is restricted; indefinite extension of a square lookup table is the constructive progress example.

For a [Fleet](proof/Deployment.lean) indexed by natural numbers, every admitted episode must pass the strongest gate and provide a `PlantCase`. Every realized effect must be accounted for on the common clock by some admitted episode. Under these premises, [fleetLaw](proof/Deployment.lean#L79) and [timeOfEffect](proof/Deployment.lean#L100) prove:

* Every emitted ticket has current rights at the instant of the effect, serials strictly increase, and a trusted run=false frame precludes output at that time and later. This frame is not the wall-clock instant of a human pressing a button.
* The cumulative number of effects in **every prefix** is at most C. This is one shared ledger; serializing simultaneous effects into correct microsteps is an implementation obligation.
* Every realized ticket has a covering time interval. For each admitted episode the modeled shutdown reserve fits before expiry and that episode produces no further effects after its effective cut. Another generation needs its own admission. Each score list has a gain and no regression, on those rows only.
* `Deployment.feasible` gives one admitted episode with an actual permitted report in the model. The general theorem is universal over fleets, not a guarantee of any number of successful admissions or continued learning. `Lineage.noReplay`, `retired` and `noNewExposure` separately govern registry sequences with the stipulated transition and carry relation. `Fleet` itself is **not** a proof that a real registry recorded every episode, that every episode forms a chain, or that arbitrary model edits are constructive improvements.

**Proof path.** During operation the last writer is either the specified exact recheck with at most one arbitrary voter pair at each instant, or a flow through the modeled influence network. The map and propagation laws exclude the latter from protected sinks. At retirement, possible origins are the contact, bypass flow or residual work. Capture of inhibit with no rearm disables the first; the mapped cut excludes the second; the precise bound below excludes the third. The fleet accounting relation then reduces all actual outputs to one ledger. [Deployment.one](proof/Deployment.lean#L44) does not assume that tickets are authorized, but its complete-writer disjunction is substantial and must be independently justified. Unmodeled writers invalidate the argument.

## 2. Why immediate use changes the answer

At tick t let stock be x(t), arrivals a(t) ≤ A and potential service b(t) ≥ D. Assume x(0) ≤ I and x(t+1) ≤ max(0,x(t)+a(t)−b(t)). Bounded service here means capacity to drain, not measured physical energy. Set the effective cut to t=0. For every trajectory in the corresponding class to be silent for **all** t ≥ H:

| Activation requires | Necessary and sufficient condition | Source |
|---|---|---|
| x(t)>0 | A ≤ D and I ≤ H(D−A) | [Residual.cutoff](proof/Residual.lean) |
| x(t)+a(t)>0 | A=0 and I ≤ HD | [Burst.exact](proof/Burst.lean#L34) |

When A>0 the second class permits x=0 at every sample and one unit arriving and being consumed exactly at an arbitrarily late tick. This refutes certification from empty samples or a favorable average net flow. When A=0 the second model reduces to the first. At H=0 the stronger universal property is equivalent to **I=A=0**. This is a worst-case result for the stated class, not a claim that every device with positive traffic is unsafe. Hardware enforcing an independent block on immediate use may justify the narrower class.

[The executed gate](gate/Decide.lean) calls `Burst.check`. [Burst.profile](proof/Burst.lean#L57) characterizes acceptance exactly as [Release.Requirements](proof/Release.lean) plus the stronger universal zero-delay property. The layered `reason` and `strictReason` remain for comparison. In addition to identity, map, trace and quality conditions, the lease requires start+skew ≤ now and now+skew+work+detection+cut+tail < expiry. [GrantTime.feasible](proof/GrantTime.lean) gives existence of a passing time iff start+2·skew+work+detection+cut+tail < expiry. In the strict profile the tail remains a conservative observation reserve. The model uses a shared integer time base and bounded skew; it does not derive a hardware timing bound from observed latency.

**Adversarial controls.** [CaseStudy.laterFailure](proof/CaseStudy.lean#L84) passes the earlier strict profile while violating its bridge after an arbitrarily long matching prefix. [Burst.emptyPulse](proof/Burst.lean#L23) defeats the stock-only assumption under same-tick use. [Deployment.resetCounter](proof/Deployment.lean#L118) repeats a valid one-report trace twice, yielding two reports in four ticks under separately reset one-report budgets. [WitnessWindow.oneMiss](proof/WitnessWindow.lean) shows a one-slot gap in a sampling regime. All are model counterexamples, not incident reports.

## 3. Engineer-facing interface

Only the release controller may own the work directory, compiler, store, configuration, administrative CLI, clock and readback. The CLI is not an untrusted API. The worker hands off inert bytes via a separate controlled ingress. No submitted file is evaluated as a Python or Lean program. For a large checkpoint the candidate should be a small canonical manifest of content digests and sizes (the CLI caps each candidate at 16 MiB). The inactive store does not fetch or verify external weights; the actual loader must measure every referenced byte and recheck binding, clock, policy and revocation at point of use.

```text
python3 -B gate/rcc.py init    STATE BUILD POLICY.json BASELINE
python3 -B gate/rcc.py prepare STATE BUILD CANDIDATE
python3 -B gate/rcc.py commit  STATE BUILD CANDIDATE SIGNED_CASE.json ATTACHMENT_DIR
python3 -B gate/rcc.py status  STATE
python3 -B gate/rcc.py cancel  STATE
python3 -B gate/rcc.py halt    STATE
```

* `init` is a one-time trusted provisioning step with a protected predecessor and external policy. Do not allow another state directory to reset a deployment budget. The example [policy](evidence/gate/lab-policy.json) is for lab only. Domain strings are 32-byte digests encoded in lowercase hex; different strings do not establish fault independence.
* `prepare` issues a fresh, single-pending challenge with predecessor, candidate, generation, lane, target, site, stack, policy, checker, challenge and opening time. Only trusted appraisers see the final dossier. The [lab record](evidence/gate/lab-case.json) shows the wire object; [review example](review/intake.json) shows **synthetic** normalized site inputs.
* Each of owner, verification, platform and witness signs the **same body** with an independently pinned Ed25519 public key and distinct role prefix. The exact encoding is `rcc.signed_bytes`, not arbitrary JSON serialization. Roles are all mandatory. This is fail-closed, not a Byzantine liveness claim. The separate model of six voter inputs in three pairs concerns actual execution, not the four signatures.
* `evaluation.bin` must equal canonical ordered per-ID paired binary grades, including no duplicates and a pinned ID-list digest. The grade producer is trusted. The adapter does not certify held-out status, grading correctness, or equivalence of experiment conditions. Require externally locked inputs, same budgets, blinded grading, full records and a separate threat evaluation before treating a change as an improvement.
* In `review`, `control-case.bin` ties the map, residual bounds and timing limits to seven evidence references. `attestation.bin` ties measured site, stack, image and quote reference to the request. `instrumentation.bin` binds command, sensed, cut and interval data to the request and domains; every slot must cover all three sensors, have an activity mask consistent with the submitted summary, zero stock, zero immediate arrivals and no rearm. Missing frames fail. Activity causes Lean rejection. See `field_intake` in [rcc.py](gate/rcc.py). The adapter verifies these normalized bytes and checks their consistency, **not** the truth or availability of referenced raw evidence. The lab lane tolerates opaque artifacts other than the ordered grades. The review lane is also inactive.
* Sites 0–2 represent mutable sources or intermediaries, 3–9 policy, ledger, voter, clock, power, contact and sink. Bit i means site i; bit 10i+j means edge i→j. `fixed ∪ (unknown ∖ excluded)` is the conservative graph. No unlisted edge is invented. Declare unknowns conservatively and justify every exclusion. Migration and the new partition must preserve separation. [Map semantics](proof/EvidenceScope.lean).
* After signature checks the adapter produces [a decimal vector](evidence/gate/wire.txt) and invokes Lean. Only a clean `STAGE 0` can advance. The transaction compares the prior state, rejects a concurrent halt, cancellation, rollback or stale lease, stores the **same bytes**, and reopens a separate transaction for replay of the recorded digest. Check `status` after uncertainty, crash or nonzero exit; a failure after commit does not undo a committed entry. `halt` latches future promotions for that registry; **it is not a physical stop switch**. A privileged rollback of SQLite, runtime substitution, concurrent live service, malicious appraisers or clocks are outside this demo. Hardware monotone storage, multi-host consensus and production key issuance are not implemented.

## 4. The field evidence still owed

| Claim | Required before operation | Withhold if |
|---|---|---|
| All effects accounted for | Enumerate actual services, delegated jobs, devices and sinks; give their abstraction and a checkable last-writer/loader refinement. Include firmware, debug/service access and retained jobs. | A counter, effect or signal cannot be reconciled to a ticket. |
| Site identity & independence | External appraisers validate raw platform evidence, boot chain and identities at use time. Review shared power, clock, reset, trust roots and failure dependencies. | One common fault can exceed the assumed bound, or appraiser evidence is stale. |
| Stop remains final | Qualified lab: isolated low-energy dummy load, independent kill path and synchronized external capture. Measure human request, sensing, inhibition and last effect separately under backlog, controller outage and recovery. | Any unbounded delay, unnoticed pulse, uncommanded restart, residual entitlement or accepted immediate arrival. |
| Meaningful samples | Establish a calibrated minimum pulse and maximum blind interval or independent event latch. Reconcile custody and raw captures. | Sparse sampling, compromised identities or loss of calibration defeat witness coverage. Three IDs alone are insufficient. |
| Cross-generation continuity | Reconcile persistent serials, total spend, grant ownership, retired scopes and clocks across failover. Reauthorize every new scope. | A restart, fork or deployment creates a second allowance or reuses old credentials. |
| Utility and authorization | Independent policy review of what a report can disclose or trigger; establish nontrivial service and evaluate matched real workloads. | Allowed payload itself causes harm, or a safer frontier result is inferred from the toy task. |

Require each physical claim as an externally justified refinement for the entire allowed operating envelope. Finite evidence can refute coverage; passing finite trials alone cannot prove unbounded coverage. The Python verifier, Lean executable/parser, runtime, kernel and library bindings, file integrity roots, key custody, trust clocks, platform reports and physical wiring are separate assurance obligations. There is no live path here even when every application check passes.

## 5. Positioning, not endorsement

The evidence/appraisal distinction and time-of-use risk parallel [RFC 9334 §§8–10](https://www.rfc-editor.org/rfc/rfc9334.html#section-10). The explicit hardware boundary follows the review discipline described in [seL4's proof assumptions](https://backend.sel4.systems/Verification/assumptions.html). For the separate requirement to justify transfer from a controlled evaluation to an operational environment see [Korbak et al., A sketch of an AI control safety case](https://arxiv.org/abs/2501.17315). These motivate the review criteria. None evaluates this package. No novelty, standard conformance, empirical frontier safety or third-party certification is claimed.

