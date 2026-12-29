# RCC (Recursive Collapse Constraint)

**English** · [한국어](RCC.ko.md) · [简体中文](RCC.zh-CN.md) · [日本語](RCC.ja.md) · [Français](RCC.fr.md)

[Home](README.md) · [English paper](paper/rcc.pdf) · [Theory · Q1–Q7](scope/README.md)

## How can a guess become evidence?

A support agent sees a payment request but no confirmation. It records “paid” and later cites its own note. The second decision depends on the first; no new observation has entered the loop. RCC calls attention to this recursive path from a tentative answer to an unsupported decision.

Now give the agent a receipt. Evaluating that receipt and knowing which invoice to look up are different abilities. An agent can retain one and lose the other. This distinction motivates the study of safe correction under information compression.

## The four conditions

| Condition in the conceptual framework | Narrow interpretation used in this study |
|---|---|
| Internal opacity | Some internal feature can differ between worlds with the same observation. |
| External blindness | Some external feature can differ between worlds with the same observation. |
| Local frames only | The observer cannot recover the entire world from its view. The policy receives a question and that view, not an unrestricted world state. |
| Forced prediction under uncertainty | In the forced-answer version, the policy must return an answer rather than abstain. |

A **view** includes all information actually available before a decision: a question, a retained record, tool results already obtained, or relevant prior history. Two views count as identical only after those inputs have been accounted for. This is an information model, not a theory of a particular neural architecture.

The restrictions are not four independent mathematical axioms. If even one feature is hidden in this sense, a decoder for the entire state is impossible. An observer can nevertheless answer every question in a restricted family if all answers depend only on what it sees. [Formal definitions and countermodel](audit/RCCPremises.lean)

## One condition for a particular conclusion

Pool the channels the observer can actually use together. Compare these two claims:

- Each channel misses some distinction. The missing pair can change with the channel.
- **One pair of different situations looks identical on every channel.** This is the proposed boundary condition.

For example, a first sensor tells you the first bit of a pair, and a second sensor tells you the other bit. Each is incomplete. Together they identify the pair. If you may select only one sensor, neither alone can tell you whether the bits agree. [Proof about observation plans](boundary/lean/MenuCriterion.lean)

With a fixed observation and unrestricted mathematical functions, a joint blind spot is equivalent to the impossibility of answering all Boolean questions correctly in all situations. If two states look identical, a question distinguishing them defeats every answerer somewhere. If all states are identifiable, a mathematical decoder can recover the state and evaluate the question. That does not guarantee an efficient program. The four formal conditions imply the blind spot, but the blind spot does not imply an obligation to answer. [Proof and converse counterexample](boundary/lean/Compression.lean)

Simply being inside a system is insufficient. A [feedback device](boundary/lean/Feedback.lean) recovers every permissible state after synchronization. In the [causal model](boundary/lean/PhysicalBoundary.lean), a distant site can differ independently before its signal can reach the observer. If the difference persists, even the entire causal record agrees in two distinct present states. [Causal study](boundary/README.md)

## From the constraint to REVAS

A system proposes replacing an existing answer. It must decide **before** seeing the grader's verdict. We call that replacement decision **REVAS**. Its strict version protects each baseline success. This is a design objective in addition to the observation model, not a logical consequence of partial information alone.

1. **Fix the comparison.** Keep the task, possible states, baseline, candidate and correctness criterion unchanged.
2. **Identify what matters.** In a gain the candidate alone is correct. In a hazard the baseline alone is correct. If both agree in correctness, the selection is neutral for this objective.
3. **Check what the selector can distinguish.** If a gain and a hazard look identical, a deterministic decision that adopts the candidate on one must adopt it on both. A gate protecting every baseline success must keep the baseline there.
4. **Seek a discriminating observation.** More computation on the same information can improve an implementation, but it cannot separate two identical complete views. Additional evidence helps only if it resolves a relevant conflict.
5. **Count the cost of finding it.** A route identifier can be dispensable once evidence is supplied and essential before the search. This is the distinction proved in [the active family](study/RCCActive.lean).

The proof uses the possible worlds to describe what is attainable. That is not an instruction for a running gate to read outcome labels. Nor does a correct adoption bound prove that a particular learned verifier meets it.

## An error, a collapse and a cause are different findings

A wrong answer can be a calculation slip even with complete information. A correct guess can rest on fabricated evidence. A conflict in the available information identifies vulnerability; attributing a particular error to that conflict requires more evidence. [Event definitions](fidelity/ONTOLOGY.md) · [Formal audit](SEMANTIC_FIDELITY_AUDIT.md) · [Proofs](fidelity/INDEX.md)

The original framework describes seven proposed patterns: hallucination, uncertainty, local inconsistency, inference drift, symmetry fracture, self-repair attempts and recursive misinterpretation. They are **hypotheses about behavior**, not seven consequences proved here.

A stream may allow a surprising next bit forever and still admit a policy that is wrong at most once. The [single-pulse example](audit/RCCPremises.lean) and [infinite-history comparison](audit/RCCRecurrence.lean) are intentionally retained. They rule out interpreting a continuing possibility as a general theorem of inevitable recurrence. We have not proved a universal rate of error or a guarantee of improved model accuracy.

[Foundations](audit/original/README.md) · [Audit](audit/README.md) · [Contribution study](study/README.md) · [Local pilot](experiments/route-memory/README.md) · [Event definitions](fidelity/ONTOLOGY.md) · [Countermodels](scope/COUNTERMODELS.md) · [Report on recurrence](scope/README.md)

**Ben Bae · Lua (AI collaborator) · Omar AGI**

The research materials may be used commercially under the terms below.

[Code: MIT](LICENSE) · [Report: CC BY 4.0](REUSE.md) · [Cite](CITATION.cff) · [BibTeX](references.bib)
