# Where does the argument end?

The live question is how far control can follow changing implementations. It is **not** whether a particular intelligent system is safe in every respect. This is a targeted comparison with the retained line of work, not a complete historical survey.

## What is already covered?

|Layer|Prior result inspected|Assumption this study cannot inherit for free|
|---|---|---|
|Approval|[OldAuthority.Evidence and current](proof/OldAuthority.lean) allow replacement under the incumbent's rule.|A real proposal must go through that gate; the external permission specification and clock must correspond to reality.|
|Observation|[Effect.combined](proof/Effect.lean) separates authorization from payment evidence.|One accurate approval does not identify the physical outcome.|
|Receiver|[OneSink](proof/OneSink.lean) combines a consumed marker and the unit effect.|A second independently writable copy or rollback need not obey that model.|
|Without a shared transaction|[Calibrated.exactCost](proof/Calibrated.lean) derives a sharp condition for **one known** reader profile.|Even if every profile individually passes, a single reader may not know which profile it is seeing.|
|Repeated recovery|[SplitLab.Plant](proof/SplitLab.lean) permits different profiles but gives the reader the current reference and drift in its step function.|A successor must not erase the original effect by changing what the meter means.|

The parent sources are retained unchanged. The new claims use the earlier calibrated history relation directly. The new executable decision rule acts on a roster, a reference and a raw prefix, **not** the active member. The installation gate here is a specification for admission. It is not a new proof of how the physical incumbent enforces that gate.

## Scope expansion and falsification

1. **Unknown active mode.** Any ordered pair of modes under one trusted label can obstruct a decision. A falsifier for the intersection theorem is a common observation at or above the depth with the strict directed gap satisfied. A different test is finding a decoder meeting both deadlines below our bound without time, active-ID or out-of-band access.
2. **Unlimited proposals between windows.** Check the new mode against itself and both directions against the retained pool. Preservation is by induction, independently of how proposals are generated. It does not certify a reader implementation altered outside the rule. Benign replacements can be rejected. Nonempty rosters are required in use. Nothing bounds the cost of an ever-growing roster.
3. **Changes inside an investigation.** Use public blocks with a fixed outcome and known segment boundaries. Independent reset of the error counter is an attack on the information budget, even without a faulty individual sensor. The path result is about side-by-side hypotheses with independent valid block combinations, not arbitrary interleavings, path-dependent meter damage or an unknown outcome that changes mid-read.
4. **Finite schedule.** Include phase, history that affects which successor can follow, and any controller memory needed for the transition relation. Only then can the S²+1 observation horizon be used. A schedule that admits all finite delays but forbids the forever-delay path needs its own progress premise. A time-dependent transition rule cannot be treated as a time-invariant graph unless time is represented adequately.
5. **Physical or semantic break.** A decision can be correct and still be followed by an unrelated extra effect. A modified predicate can declare that effect acceptable. Neither changes the original externally measured count. These elementary countermodels in [LimitLab](proof/LimitLab.lean) are not a general proof that an immutable physical verifier is required. A protected relationship can be preserved by changing components.

The finite-graph statement permits a decision on the full record of a **finite prefix**, not a constant-memory implementation of the entire controller. One may solve a finite graph by following ambiguous ordered pairs, checking for repeatable cycles and finding the longest remaining path. ScopeCut formalizes the cutoff, not the runtime or complexity of a general solver. A full-log decoder for arbitrary paths may use classical choice.

## Relation to prior art

- [Cassez, *A Note on Fault Diagnosis Algorithms*, §IV, Theorems 2–4](https://arxiv.org/pdf/1004.2764#page=5) presents diagnosability via language separation and products, including a quadratic bounded-diagnosability result for a different fault model. Our ordered-pair pumping step uses this established idea. Counting blocks from a fixed binary outcome is not the same as counting steps after a fault; the constants cannot be compared as an improvement.
- [Zero-error source–channel coding, classical one-shot formulation in §II](https://arxiv.org/pdf/1310.7120#page=3) gives the relevant confusability-graph perspective. Here the labels need to separate pairs that would obstruct **a verdict under a deadline**, not recover the whole mode identity. We formalize that reduction for exact rosters; we do not claim to invent coloring.
- [Everitt et al., *Self-Modification of Policy and Utility Function in Rational Agents*, abstract](https://arxiv.org/abs/1605.03142) study incentives to modify a policy or utility. This study places no such rationality or incentive assumption on the proposer. It addresses eligibility of a proposed change under a separately specified rule.

**Originality boundary.** The concrete ordered-pair formula with partial information, varying gain, asymmetric errors, hidden time costs, executable conservative reader, and two-cycle realization are the parts to compare further. They are new here relative to the pinned parent. No exhaustive priority determination or claim of historical novelty is made.

## Decision to stop the abstract expansion

Do not add another reviewer merely to justify the previous one. First ask for a concrete transition that the invariant does not cover. For a field case the useful next artifact is a mapping from the real version registry and activation path to the mode list, clock measurements to ticks and deadlines, calibration histories to bounded backgrounds and errors, real cancellation to the drain contract, and every possible output path to the enforced plant step. Directly test omitted-mode, alternate-writer and late-commit cases in that environment. More proofs inside the abstraction cannot supply these observations. No hardware, third-party service, customer data or frontier model was used.
