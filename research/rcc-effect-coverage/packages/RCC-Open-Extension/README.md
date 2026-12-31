# RCC · Extending the vocabulary without expanding authority

Ben Bae · Lua (AI collaborator) · Omar AGI | Local continuation after [the public Transitive Envelope snapshot](https://github.com/effacermonexistence/rcc-lean/tree/c5c2207de7af8acca2ab4adaa790c8fd7c773450/research/rcc-transitive-envelope)

**Question.** A successor has a helper, tool, callback or intermediate fact that did not exist in the prior version. When can the previous argument be reused? This study separates a change of internal vocabulary from a change of observable authority. It also separates qualitative reachability from the number of times rights can be spent.

[Korean report](REPORT.ko.md) · [Proof map](INDEX.md) · [Machine summary](evidence/summary.json) · [Independent Python review](review.py) · [Previous original archive](parent.zip)

## A local check equivalent to every starting set

Let A and B be finite alphabets with possibly different cardinalities. A is the externally fixed abstract alphabet and B is the successor. Both use monotone positive rules with a conjunction of premises and one conclusion. Empty premises are allowed. Write C and C′ for forward closure under the two rule books. An external description maps each b in B to a **set** p(b) in A. Extend p to sets by union, denoted P.

[Extension.criterion](proof/Extension.lean#L63) proves the following equivalence:

    For every X ⊆ B,   P(C′(X)) ⊆ C(P(X))
                         iff
    For each rule U → b of B,   p(b) ⊆ C(P(U)).

Forward: apply the universal statement to the premises U, since that rule can fire from U. Reverse: induct on a derivation of each new fact. The projected premises are in the old closure, so the local check and closure idempotence suffice. The proof uses the previously verified finite closure engine. A failed single rule gives a concrete witness seed, not a statistical score. The maps compose across successful revisions ([transitive](proof/Extension.lean#L114)). No exhaustive seed enumeration is necessary for this particular test. The independent experiment deliberately enumerates seeds anyway.

This is an exact *all-seeds conservative projection* test. It is not necessary for safety of just the reachable initial state. An incompatible dormant rewrite can be safe on today's seed; see [strict](proof/NovelSurface.lean#L56). If reachability of seeds is restricted, a weaker contract might suffice. A rejected extension is not evidence that an actual incident took place.

## Admission, retrospectively restored state and effect labels

- [Admission.decision](proof/Admission.lean#L59) adds a check on the root footprint and a separate correspondence for each declared unmediated effect. [Admission.safe](proof/Admission.lean#L70) additionally needs a safe abstract base. A new internal fact can be represented by no abstract facts only when it really has no unaccounted authority. Submitting an incomplete effect list is **not** made safe by evaluating it correctly.
- [NovelSurface.hidden](proof/NovelSurface.lean#L48) exhibits a passing declared description and a different true effect list that violates the same claim. [Admission.unknown](proof/Admission.lean#L80) blocks a *declared* new unrepresented effect. For a new legitimate material effect, supply a reviewed abstract contract and prove it separately. This algorithm does not discover semantics or containment from arbitrary source code.
- [Growing.uniform](proof/Growing.lean#L33) works over any number of stages with no common upper bound on alphabet size. At each stage, a root must either fit the approved abstract bound or be justified by a capability from a strictly earlier stage without strengthening its footprint. Arbitrary old-state restoration is thus covered only under the specified provenance and inheritance test. Facts at a stage must follow from its seeds. Multi-generation combinations must be represented as rules. No free capability minting is assumed.
- [Growing.outcome](proof/Growing.lean#L69) permits an arbitrary hazard label type, subject to a complete account of each unmediated outcome. In a real installation this completeness, target interpretation, trusted policy custody and correctness of the abstraction are external obligations.

## Quantitative extension

A Boolean fact such as “may report” does not constrain how often. In [Fanout.exact](proof/Fanout.lean#L18) each step may irreversibly spend u units now and replace one parent ticket by children. Under a serializable durable budget, preserving every surrounding ledger bound and every inherited deadline is equivalent to

    u + sum(child units) ≤ parent units
    each child absolute end ≤ parent absolute end.

A parent must be unexpired at use, and tickets cannot be restored from a pre-spend snapshot. [Fanout.allSteps](proof/Fanout.lean#L89) proves the cumulative invariant and cessation of new charges at deadline. This does not by itself forbid zero-priced outcomes. [Composite.priceDeadline](proof/Composite.lean#L93) additionally needs positive prices and a complete charge relation. An atomic ledger transfer is a premise, not a prescription to assume it on a network.

[Composite.envelopeLaw](proof/Composite.lean#L80) combines the two forms of reasoning with the existing typed router. The independent abstract budget covers counted jobs, while the old gateway separately enforces its four-event cap, scoped typed approval and local veto. The protected endpoint, complete coverage of unmediated effects and adequacy of debits are hypotheses. [Working.service](proof/Working.lean#L83) exhibits a nonempty run, increasing local alphabet, a new derivable index at every step, one useful typed job and a later veto. It does not establish indefinite useful output, new physical I/O, or frontier-model learning.

The arguments use elementary positive-rule closure, simulation by induction and additive resource invariants. They are not a literature-priority result. New Lean declarations count named statements in this source package, not original discoveries.

## Reproduce offline

Use Lean 4.19.0 + Std and CPython 3.12. No API, credentials or network required.

~~~sh
python3 -B verify.py
python3 -B review.py
python3 -B review.py examples/helper.policy.json examples/helper.candidate.json
# Intentional refusal; exit 2:
python3 -B review.py examples/duplicate.policy.json examples/duplicate.candidate.json
~~~

The full verifier checks package hashes, compares all inherited proofs against the original ZIP, builds in a new directory, checks the explicit declaration index and compiles a flattened --trust=0 unit. It requires 19 deliberate false statements to be rejected for the intended reason. The new proof modules must not contain proof holes or new axioms. Grid.lean runs as an executable check, not an axiom or proof. The Python reference computes sets to saturation by a different enumeration. The JSON tool is not formally verified; it checks declared data, does not load executable candidates, and never grants live access. Its model bounds are 64 base facts, 256 local facts, 512 rules per book and 256 effect labels. Array indices are zero-based. There is no user-controlled scripting or deployment interface.

### Test inventory

- [mapping.bin](evidence/mapping.bin): eight possible footprints for the fifth fact × 256 subsets of a fixed eight-rule library. For each: one local test bit, two admission bits (known and expanded hazard labels), then 32 pairs of projected reachable-set and reference-closure bitmaps, one for each starting set. Every footprint variant is a hypothetical externally assigned description, not a verified platform mapping.
- [split.bin](evidence/split.bin): the independent cost grid enumerates parent units 0…5, parent end 0…4, immediate and two child amounts 0…4, and child ends 0…5. One byte per decision. The counterfactual checks each amount separately and keeps the deadline check. It is not the sum rule.
- [growing.bin](evidence/growing.bin): 32 separate chains of width 2…33. The three bits for each are silent acceptance, novel unrepresented effect acceptance, last fact reached. These are finite, not evidence for the unbounded statement; the latter is by induction.
- The seven [JSON cases](examples/results.json) illustrate distinct reasons for non-admission. A site should pin the policy and independently audit both the footprint and the complete effect inventory. An untrusted applicant must not supply its own trusted policy.

[Reuse and attribution](notices/REUSE.md). Original research preserved. This is a local research artifact; physical operation remains on hold.

