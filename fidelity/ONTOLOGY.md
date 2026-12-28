# From the source ontology to named, testable predicates

[Audit](../SEMANTIC_FIDELITY_AUDIT.md) · [Event definitions](lean/RCCOntology.lean) · [Conditions](lean/RCCConditions.lean) · [Witnesses](lean/RCCWitnesses.lean) · [Alternative readings](lean/RCCFalsification.lean)

## Type discipline

S is a type of admissible situations; it may package a task, environment, observer, time and prefix. For a fixed question use its own S. To admit a family, index inputs and expose the question to the rule. Worlds outside S provide no witnesses. A protocol maps the situation to its final view V. A deterministic Rule maps V to a Trace, including an optional final bit. Two different protocols may reveal different distinctions. For adaptive strategies, the recorded view must contain the entire usable terminal transcript, action choices, state and seed. Equal screenshots are not sufficient. In the explicit sequential model, histories are finite lists of past true bits, not hidden neural states.

A Trace is a short event record (prior and current fields), not a claim that every system emits these fields. Objective IDs, evidence records, alignment and policy access need independent validation. An omitted field in the real world is unknown. Defaults in a constructed Lean witness are supplied model values, not imputed data.

## Comparison of conditions

| Source | Old test | New distinctions and checked relationships | Still unformalized |
|---|---|---|---|
| A1, §§2.1,6 | Hidden feature on a shared observation | Direct sensor inclusion is not reconstruction. Negating an observed Boolean reconstructs a feature without direct display. Restricting feasible maps to constant maps blocks it. Certified feasible decoding implies feasible decoding implies mathematical decoding. A separate intervention variable tests sensitivity; the same hidden bit can drive identity or be ignored by a constant mechanism. | Causal self-access to the mechanism producing the observer, a realistic resource class and an endogenous certificate checker. The example certificate relation can be empty; it illustrates logical distinction, not a complexity lower bound. |
| A2, §§2.2,8,14 | External feature collision | A feature may be missing but irrelevant. An accessible skipped query and a forbidden query can yield the same view now, yet only the former admits a refinement. In readPlan the skip leaves a conflict and reading removes it. A protocol set containing only skip differs from a set also containing read. | Exact real permissions, future retrieval reliability and real evidence budgets. A dual-world impossibility must survive every permitted strategy; non-use is not unavailability. |
| A3, §§2.3,6 | No left inverse on full state | A Frame has a rendering over time, permitted coverage, a scoped reference and a trust predicate. Global means complete, stable, faithful, authorized for that reference. A constant correct report on a constant property can be globally valid for that property without decoding worlds. A fully decodable untrusted report need not be authoritative. Time-varying bijections need not be stable. Two frames faithful to one reference reconcile; identical biased frames need not be faithful. | A unique original semantics for global authority, cross-observer translations and consistency across changing coordinate systems. Requiring the reference to be the whole raw state would change the first example. Authority is a modeled relation, not inferred from accuracy. |
| A4, §2.4 | Every output is some bit | Demand separates pressure, a duty to respond, a duty to commit, a returned response and the commitment itself. The pressureCanHold witness returns a response while holding. An inaccessible feature may affect a task parameter while the required output remains constant. Answer conflict is a separate predicate. | How psychological, institutional or decoding pressure becomes a binding action; the original text does not force all protocols to forbid abstention. |

A1 and A2 imply the old A3 proxy if a hidden feature is defined by indistinguishable states. They do not prove redundancy of A3 as written. The old Four remains unchanged. No witness proves empirical sufficiency or necessity of all four for all embedded systems.

## Ontology and attribution ladder

| Predicate | Unit / test | Epistemic status |
|---|---|---|
| Error | A committed bit differs from the specified label. Holding is not an incorrect commitment. | Output-error slice of the source's broader bounded errors. A slip example negates a fully visible bit. |
| InformationConstraint | Some indistinguishable admissible alternative has a different required answer. | Target-relative vulnerability, even at the member answered correctly. Not the entire meaning of missing information. |
| InformationInducedFailure | Actual wrong bit, with a same-view alternative on which that same decision is right. | Informational attribution witness, not proof that this particular error would be fixed by disclosure. |
| StructuralInferenceFailure | Actual wrong bit plus a target conflict on its class. | Task-relative forced-decision branch; a wrong bit by itself is insufficient. |
| InformationInducedStructuralFailure | Both witnesses above. | binaryBridge proves the alternative-answer witness follows in the binary case. With three labels a third, always-wrong choice may fit neither twin. |
| ProcessLoss | Breach on a view, a genuine finer view retaining old distinctions and splitting a pair, and absence of breach for the same rule on the richer input at the tested state. | Matched structural process contrast. It does not prove a causal effect without justified isolation of the evidence change. |
| Collapse | Union of the information-induced structural branch and process-loss branch. | **Operational lower envelope.** The first inclusion is definitional. It is a proposed reading of the author hierarchy, not an exhaustive identity with the source. |
| ButFor | Same rule wrong on current input, correct on the matched additional-evidence input. | A stronger test than a conflict alone. Receptive and constant rules can agree everywhere before a lookup and disagree after. |
| Recorded | Collapse plus a separately detected signature. | A rival, stronger reading of §7. The constant rule on hidden bits defeats an unconditional necessity claim for this recorded subset. |

There is no implication from every erroneous answer to a manifested Collapse, from every logged signature to a structural event, or from every structural failure to an incorrect final answer in this model. A process violation without evidence of a matched information constraint is not automatically assigned a structural cause. An isolated unsupported claim can be detected before classifying its cause.

## Seven signatures: detection contracts

All entries are **partial operationalizations**. “Possible” below denotes a constructible trace, not prevalence. Full interior meanings remain UNFORMALIZED. A verdict on the seven stronger source behaviors cannot be obtained merely by changing the names of these predicates.

| Signature | Required record and history | Criterion, provenance and causal limit | Available from final I/O? | Status |
|---|---|---|---|---|
| Hallucination | At decision time, a specific asserted bit, no matching receipt, origin explicitly ungrounded. | Claim interpreted as an asserted fact; require a complete evidence ledger and origin audit. Absence in a partial log is not fabrication. | No; externally auditable with provenance. | Possible; may coexist with the right final output. |
| Uncertainty | Two live opposing alternatives in a recorded deliberation state. | Must concern the same question before decision. Multiple possibilities need not imply internal instability or false confidence. | No; a public alternative list is a proxy only. | Possible, not necessarily an error. Oscillation and felt uncertainty unformalized. |
| Local inconsistency | Simultaneously asserted contrary bits. | One object, time, frame and force; quotations and alternatives are not simultaneous assertions. Needs alignment, not merely a string match. | Not from a final bit. A scoped record can expose it. | Possible breach. Full cross-frame coherence unformalized. |
| Inference drift | Previous and current objective IDs, with no authorized change. | Requires objective equivalence classes and an authoritative transition record. One transition is a minimal witness, not proof of gradual motion or motive. | No; requires a transition trace. | Possible with a correct answer. |
| Symmetry fracture | Two output traces plus externally justified equivalence under a locked criterion. | Distinguish controlled equality from hidden context or sample variation. A single mismatch does not identify the cause. | Two outputs plus an alignment certificate, not one bit. | Possible. A deterministic function on literally identical arguments cannot differ. |
| Self-repair attempt | Prior answer, correction request and retry. | Feedback must concern the prior output. Receipt of a retry does not establish success; spontaneous repair is outside this detector. | Needs at least two decisions and feedback. | A response, not necessarily failure. Successful witness supplied. |
| Recursive misinterpretation | A prior output recurs as a claim presented as observed and actually used without an independent receipt. | Need identity, provenance, evidence coverage and downstream use. Mere repetition is insufficient. | No; requires provenance across decisions. | Possible misuse. The earlier output need not itself be proved a collapse by this detector. Full recursive attribution unformalized. |

`Signal` has seven distinct constructors; `Breach` selects four unary integrity violations. A fracture needs a second aligned trace; uncertainty and repair need not be errors. No claim is made that the four unary tests exhaust process loss. A correct action may result from a faulty process, and a wrong action may preserve objective, evidence discipline and symmetry.

## What would change the bridge?

If the author requires identifiable causal necessity for a specific failure, add a justified matched intervention and a responsive policy condition; see `responsivePair`. If an independently observed manifestation is mandatory, prove or measure detector coverage; see `recordedGap`. If commitment is not mandatory, `abstention` is a live alternative. If only computationally feasible rules count, the impossibility direction remains for a subclass, but the exact-selector existence direction needs a feasible decoder. These are alternative contracts, not retroactive changes to the archived definitions.
