# RCC (Recursive Collapse Constraint)

**Ben Bae (OmarAGI) · Lua (AI collaborator)** · [Report](paper/rcc.pdf) · [한국어](README.ko.md)

## Joint observation and causal limits · v1.3.0

For an observer, combine all information actually available at the decision. One residual condition captures the conclusion under a fixed view and unrestricted Boolean decoders: some **same pair** of distinct situations agrees on every channel. The four operational predicates imply that condition; it does not recover each predicate. This is a reduction of the conclusion, not a claim that four meanings are identical. [Proof and reverse countermodel](boundary/lean/Compression.lean).

Embedding alone does not force this pair. In the [feedback example](boundary/lean/Feedback.lean), the joint readings determine every permitted post-update state. In the [causal derivation](boundary/lean/PhysicalBoundary.lean), a separately variable remote site cannot yet affect the observer, but the distinction still exists at the decision time. The observer and the exterior share the same evolution law. [Discussion and scope](boundary/README.md) · [한국어](boundary/README.ko.md).

## Semantic status in v1.2.0

The author's clarification treats Collapse as the parent of information-constrained structural failures. A logged signature, a wrong answer, a vulnerable class and an identified cause are separate things. The original operationalization below is retained for comparison. See the [fidelity audit](SEMANTIC_FIDELITY_AUDIT.md), [event model](fidelity/ONTOLOGY.md) and [revised proof layer](fidelity/INDEX.md).

## Why distinguish evidence from the route to it?

An agent receives a long support record. It remembers that a customer may have paid and forgets which invoice to check. If the evaluator supplies the matching receipt, the agent can still answer correctly. If the agent must find the receipt, the missing invoice number can matter more than a paragraph of retained detail.

The name **Recursive Collapse Constraint** denotes a limit faced by an observer whose answers can enter its next context. An unsupported output can be stored, retrieved and treated as evidence for a later decision. Repeating a claim does not create a new observation. A system may be able to interrupt that sequence by checking a source, declining a proposed change, or preserving an earlier answer. Whether and when it succeeds is a separate question.

## The four conditions

| Condition in the conceptual framework | Narrow interpretation used in this study |
|---|---|
| Internal opacity | Some internal feature can differ between worlds with the same observation. |
| External blindness | Some external feature can differ between worlds with the same observation. |
| Local frames only | The observer cannot recover the entire world from its view. The policy receives a question and that view, not an unrestricted world state. |
| Forced prediction under uncertainty | In the forced-answer version, the policy must return an answer rather than abstain. |

A **view** includes all information actually available before a decision: a question, a retained record, tool results already obtained, or relevant prior history. Two views count as identical only after those inputs have been accounted for. This is an information model, not a theory of a particular neural architecture.

The restrictions are not four independent mathematical axioms. If even one feature is hidden in this sense, a decoder for the entire state is impossible. An observer can nevertheless answer every question in a restricted family if all answers depend only on what it sees. [Formal definitions and countermodel](audit/RCCPremises.lean)

## From the constraint to REVAS

A system proposes replacing an existing answer. It must decide **before** seeing the grader's verdict. We call that replacement decision **REVAS**. Its strict version protects each baseline success. This is a design objective in addition to the observation model, not a logical consequence of partial information alone.

1. **Fix the comparison.** Keep the task, possible states, baseline, candidate and correctness criterion unchanged.
2. **Identify what matters.** In a gain the candidate alone is correct. In a hazard the baseline alone is correct. If both agree in correctness, the selection is neutral for this objective.
3. **Check what the selector can distinguish.** If a gain and a hazard look identical, a deterministic decision that adopts the candidate on one must adopt it on both. A gate protecting every baseline success must keep the baseline there.
4. **Seek a discriminating observation.** More computation on the same information can improve an implementation, but it cannot separate two identical complete views. Additional evidence helps only if it resolves a relevant conflict.
5. **Count the cost of finding it.** A route identifier can be dispensable once evidence is supplied and essential before the search. This is the distinction proved in [the active family](study/RCCActive.lean).

The proof uses the possible worlds to describe what is attainable. That is not an instruction for a running gate to read outcome labels. Nor does a correct adoption bound prove that a particular learned verifier meets it.

## What the name does and does not imply

The original framework describes seven proposed patterns: hallucination, uncertainty, local inconsistency, inference drift, symmetry fracture, self-repair attempts and recursive misinterpretation. They are **hypotheses about behavior**, not seven consequences proved here.

A stream may allow a surprising next bit forever and still admit a policy that is wrong at most once. The [single-pulse example](audit/RCCPremises.lean) and [infinite-history comparison](audit/RCCRecurrence.lean) are intentionally retained. They rule out interpreting a continuing possibility as a general theorem of inevitable recurrence. We have not proved a universal rate of error or a guarantee of improved model accuracy.

## Where this research fits

- [Foundations](audit/original/README.md): when an answer can be a function of a local view.
- [Assumption audit](audit/README.md): which stronger interpretations fail, and which results reduce to established mathematics.
- [Contribution study](study/README.md): future evidence, minimum representations, test families and active search.
- [Local language-model pilot](experiments/route-memory/README.md): a small empirical check, scored separately from the proofs.
- [Contributions and reuse](REUSE.md): human direction, AI assistance and attribution.
