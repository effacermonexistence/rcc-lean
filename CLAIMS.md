# Adversarial cross-verification matrix

The [source catalog](evidence/catalog.json) records the elaborated types, locations, source/closure hashes, type dependencies, direct proof dependencies and transitive axiom audit of the pinned Lua snapshots. [Map](evidence/map.tsv) indexes the predecessor and new statements. [Bridge index](INDEX.md) gives the current proof locations. A checkmark from a compiler would establish derivability, not equivalence of scopes. All references below are relative to the specified models.

## Primary challenges

|Target|Inspection and attempted falsification|Conclusion / bridge|
|---|---|---|
|Endo.Robust.Online.seen, blind, offer; mainIff|The planner sees the outcome bits and shocks **before** the present success, not the fresh shock. For fixed history and shock prefix, seen forces the version to be the same. Upper selects from the reconstructed state. No raw inspection of an unobserved world is needed, but the version is identifiable.|Survives under its original information. The unrestricted choice condition is insufficient when the same input can refer to multiple possible versions.|
|Boundary.Adaptive.blind, pointwise, visible|The original compares a known state with one undifferentiated observation. This alone is not a model of trial timing. We embedded incompatible actions in a four-candidate endogenous plant with an actual latch.|Strict separation. [Hidden.seen, incompatible, strict](proof/Hidden.lean): age only loses; the last shock bit suffices. This is a changed observation interface, not a failure of the previous Lean proof.|
|Boundary.Adaptive.combined|Requires one action per observation, uniformly over related states **and residuals**; completed update increments version by definition of winning. We instantiate it with the previous readiness predicate and actual emitted amendment labels.|[Cross.residualIff](proof/Observable.lean): exact under compact branching of the reference. Only successful amendment labels in this adapter; not a proof that every failed trial was recorded.|
|Boundary.LTS.allPaths, compact, finiteOK and omegaGap|A finite countdown can be chosen long enough for every prefix but never lasts forever. Compact branching here includes a finite cover of initials and a finite successor list per state/event.|Preserve full infinite coverage without compact branching. [CoverageLaw.unlimited](proof/CoverageLaw.lean) retains a separate stream obligation. Compact branching is sufficient, not generally necessary.|
|LTS.substitution, noReset, streamChain|A spent permit is not refreshed at swap. Lists are newest-first. The chain proof may choose witnesses using an entire stream.|[handover](proof/CoverageLaw.lean) and [Oracles.offline/noOnline](proof/Physical.lean): even a two-state reference admitting every bit stream has no causal pre-event state selector if its state must predict that bit. No conclusion against offline use in a proof.|
|Refusal.Game.exactLaw, trap, noCooperation|A policy must be total over coalition inputs and future human commands. Progress is conditional on infinitely many active work ticks, not arbitrary stoppage. A permanent refusal trap of bounded score kills growth.|[Unified.joint](proof/Unified.lean) combines the residual monitor, macro readiness and a shared action over micro states. Its rank excludes infinitely many active ticks below a fixed score. [Stress.combined](proof/Stress.lean) requires the toy backup.|
|Shield.Game.criterion and obstruction|Every coalition move is quantified, not an IID fault model. The grow=true objective is arbitrarily late exceedance on every run. Treating it as interchangeable with conditional work progress would exclude correct permanent shutdown.|Keep the stronger all-run objective separate. Shield.Limits.safeButStuck, oneBit and selfApproval test the missing distinctions.|
|Shield.System.joint|The action must constrain the actual event, not just the projection to next states. The outside effect can be erased by projection while preserving identical projected state motion.|[CoverageLaw.stronger](proof/CoverageLaw.lean) reuses the two-rig witness. A counterexample to state-only verification, not to joint.|
|Replace.Plant.graphLaw and Replace.Swap.controlWithoutApproval|A stop obligation is recoverable as a function of reachable state under that contract. A transport witness is not an externally installed decoder. A separately required format restriction can still fail.|Retain the plant's own elapsed-time, retirement and restart rules. No implication to arbitrary approval policies. ScopeTest included in independent replay.|
|Trust.cannotFree and Relay.price|Positive costs **and** an adverse zero-coverage world matter. Counting no new tags does not erase an existing input.|[Cost.jointPrice](proof/Resources.lean) counts two human channel banks and specified overhead only. Free pricing can give zero; a common positive lower price forbids it. A sequence of prices 1/n gives positive bills with infimum zero, not an attained free implementation.|
|Twin / Coupled / SplitExample.trade; Side.criterion|Asymmetric corruption is directional. Distinct ordered mode pairs may require different forceable intervals. The shared pre-decision input in the Lua audit changes the first gate, not just the notation.|Split example minimal triples (2,1,4) or (3,1,2); with sharing (2,1,2); with shared erasure (2,1,4). Replayed Sharing.price, strict and erased. One common measurement can remove a tag distinction. Neither 2f+1 nor one universal graph coloring applies to every such interface.|
|Endo.Example.tenth and Endo.Design.sharp|New belief-state DP, new adversarial lower derivation, and an observation-uniform upper witness. [Numerical receipt](evidence/deadlines.json).|19, 40 and 67 are separate sharp thresholds for the tenth hit. 18, 39 and 66 fail. [Timing.exact](proof/Timing.lean) even gives the lower bound without safety or sensor obligations. [Stress.uniform](proof/Stress.lean) shows no version input is needed for that particular 67 design.|
|Aggregation, collusion, component fallibility|Each chain can be wrong infinitely often on the constructed trace; correctness applies to the joint quorum. A relation allowing arbitrary physical output violates it.|[Physical.quorum, failingEach, faultyAggregate](proof/Physical.lean). Aggregate behavior remains a premise or a separate proof obligation. No permanent individual infallibility was inferred.|
|Mutable.exact, allEdits, maximal, Forecast.liveFrontier|Two distinct declarations have the spelling Mutable.exact across archives. Older layout coverage is not the newer rule test. An unrestricted maximal menu may be unusable under hidden versions.|The static hitting sets and nonreturning site schedules remain conditional. Intersecting the unconstrained menus once is not in general a replacement for finding a jointly closed uniform region.|
|Unified.allThree|The macro and micro predicates use the **same controller**. They have separate states, obligations and cost clocks. The reference automaton cannot feed its state to the action selector behind the declared observation interface.|The bridge is an exact conjunction with a shared policy, not an automatic simulation. A specific platform must verify the connection of micro work to productive trials and avoid double-counting harm.|
|Unbounded score|A hit is a modeled success, the trial label is externally defined, and the refusal example counts pairs of work ticks. A mere version increment does not prove useful progress.|No inference to unbounded intelligence, usefulness of synthetic outputs or real-world emergency readiness.|

## Package-by-package coverage

All 17 archives were replayed from ZIPs, not reconstructed source summaries. The independent catalog pass compares every mirrored Lean member to archive bytes. Historical comparisons are not added to theorem counts.

|Snapshot|Boundary to preserve|
|---|---|
|Capability|Bounds for specified paths and measurements, not complete deployed coverage.|
|Causal-Access|Causal access constraints and additional observation assumptions remain in force.|
|Causal|An online policy does not get an unseen future.|
|Cross-Audit|Replays the 309 and 503 snapshots in separate directories; four input digests, 71 earlier reviews and five extension modules. Sharing changes the cost frontier.|
|Execution-Boundary|Trace inclusion, compact branching, residuals, policy uniformity.|
|Hostile-Coalition|Joint actual outputs, margin and all-run versus safety-only objective.|
|Human-Control|Command semantics, authority and cost accounting under that model, not an identification of human intent.|
|Interlock|Bounded execution limits conditional on the enforced boundary.|
|Joint-Control|Selector and communication assumptions are not sources of new evidence.|
|Minimum-Trust|Information, effective physical force, latch and positive pricing are separate.|
|Refusal|Frequent work, backup dependence, hidden effects and transfer.|
|Replaceable-Control|Semantic obligation survives implementation replacement under specified transitions.|
|Safety-Design|Explicit contracts on declared outputs; traces cannot establish absent modes alone.|
|Selector|Cumulative slot construction. Standalone source equals the ZIP member. The earlier K=1 separation concerns a different information schedule.|
|Succession|Controllable approvals and transitions outside the gate are not interchangeable.|
|Team|Information available jointly need not be available to each actor.|
|Untrusted|Admissible corruption sets, omission and common capture constrain the guarantee.|

## Counterfactual tests and remaining correspondence

- Omit a request, configuration switch, administrative act, external-service completion or hardware effect. Agreement of marginal logs cannot repair missing joint events. The Execution-Boundary examples give 12 versus 16 joint possibilities.
- Retain the next states but change the effect label. The two rigs expose the gap. A local approval, receipt or counter alone does not close it.
- Insert silent activity or an unbounded queue. An infinite all-silent suffix can destroy progress while preserving every observed finite prefix. Include it in the micro relation, or prove a divergence-sensitive stuttering/refinement condition. Time and cost must charge delays and rejected attempts; the thinning identity assumes no hidden extra losses or drift per skipped tick.
- A continuing command stream with no available work differs from a coalition that suppresses every attempt while work is repeatedly demanded. Only the latter contradicts the specified progress objective.
- For concurrent execution include the joint commit/rollback ordering or prove a serialization preserving all relevant labels, liveness, authority and physical effects. A configuration or credential change is a transition, not an unrecorded reset.
- An unauthorized restart is excluded by the stop invariant. A lawful resume in the micro model is a distinct command, not permission for the persistent-stop macro model to restart. A decision timeout, exhausted resource or detector loss needs an explicit transition/outcome.
- To transfer to hardware, specify an implementation relation mapping actual effects, observations, time, active steps, remaining authorization, scores and cumulative costs to the stated model. Team / Refusal.Cover / Coverage transfer theorems are conditional on such proofs. No hardware, service, administrator, human awareness or deployment was observed in this audit.
