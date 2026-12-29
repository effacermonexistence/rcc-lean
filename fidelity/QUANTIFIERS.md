# Quantifiers, recurrence and evidence boundaries

**v1.3.1:** [Q1–Q7 and the signature sentence](../scope/README.md). The historical I-labels below are different. In particular I7 is not Q7. The new binary-game criterion supplements the earlier sufficient condition.

[Lean hierarchy](lean/RCCInevitability.lean) · [Sequential model](lean/RCCRecurrenceBridge.lean) · [Bridges](lean/RCCQuantifierBridge.lean) · [Conditions](ONTOLOGY.md)

A policy p ranges over the declared admissible policy type. A run r ranges over the same nonempty admissible exogenous history class for each p; induced outputs may depend on p. For policy-dependent run sets use a common nonempty index with admissible realization maps. Never include inadmissible histories simply to make a quantifier change valid. Time is natural. F(p,r,n) is a chosen realized event, not vulnerability. Use **C** for the operational Collapse event. The generic lemmas do not claim that C is the only possible event.

## I1–I8

| ID | Formal reading in this release | Relation to the written claim |
|---|---|---|
| I1 | ¬∃p ∀r,n ¬F(p,r,n) | Closest non-immunity reading; stronger than a bare inability to self-certify. |
| I2 | ∀p ∃r,n F(p,r,n) | Classical equivalent of I1 with domains fixed. The run and time can depend on the policy. |
| I3 | ∀p ∀k ∃r,n>k F(p,r,n) | Arbitrarily late witnesses, not necessarily on one run. |
| I4 | ∀p ∃r ∀k ∃n>k F(p,r,n) | One recurrent witness for each policy; a plausible worst-case reading of recurrence, not uniquely specified by the text. |
| I5 | ∀p ∀r ∀k ∃n>k F(p,r,n) | Recurrence on every run. Not inferred from the word “inevitable.” |
| I6 | ∀p, probability of recurring F under the stated run law is one | A distributional assertion. No law is supplied by A1–A4. The checked instance is a finite uniform sample space. |
| I7 | ∀j ∀p ∃r,n F(p,r,n) ∧ tag(j,p,r,n) | Individual worst-case unavoidability, without simultaneity. Stronger per-signature recurrence is not assumed. |
| I8 | ∀p ∃r,n,j F(p,r,n) ∧ tag(j,p,r,n) | Collective worst-case unavoidability, with possibly different j. |

Tags are counted jointly with F here because a response to a failure is not automatically a failure. If one wants occurrence of a tag alone, drop F. I7 still implies I8 for a nonempty tag type under that convention, but I8 no longer implies I2 without an extra soundness bridge. The selected seven tags are a family, not a proof of detector completeness.

```text
I5 ──→ I6 ──→ I4 ──→ I3 ──→ I2 ⇔ I1      I7 ──→ I8 ──→ I2
        finite uniform draws                   ↑
I5 ←── I6 if each run is hit by a draw           └── I2 only with coverage
```

- I1 and I2 use classical quantifier negation. An immune policy exists exactly when I1 is false, classically. This is not “there exists a policy and one clean run.”
- Over nonempty domains, ∀p∀s F implies ∃s∀p F implies ∀p∃s F. Neither converse holds: take F(p,s) to mean s is true, then take F(p,s) to mean p differs from s. [quantifierOrder](lean/RCCInevitability.lean) proves strictness. [stateCannotBeFixed](lean/RCCQuantifierBridge.lean) realizes the second gap with a real binary conflict, not just an abstract relation.
- I2 does not imply I3: one possible failure at time zero. I3 does not imply I4: a pulse whose location depends on the run. Both gaps also have typed witnesses: singleRoundBoundary/singleNoLate and lateNotRecurrent.
- I4 does not imply I6: put mass only on a matching run. I6 does not imply I5: leave an exceptional nonrecurrent run outside the law. stochasticGaps uses point masses; sampledButExceptional includes two equally likely sampled runs and an admissible exception. On finite fully supported run spaces I5 and I6 agree. Topological full support on infinite spaces is not mass on each path.
- I8 does not imply I7: tag only drift. Even universal recurrence does not entail I8 if no detector fires. Each tag can be possible on a different run with a single event and no simultaneous realization (eachNotTogether). withCoverage requires every realized event to have some tag; this is sufficient, not asserted necessary for I8. The separate typed recordedGap shows why a detector contract matters.

## A sufficient dynamical condition, not a restatement

Fix a total deterministic next-bit predictor on the entire revealed past. The target is the next bit. On a prefix, a fork means both continuations are supported by admissible infinite paths. A structural event in the model is an actual error there with an indistinguishable alternative needing the opposite answer. The unrefined and comparison views coincide in this submodel, so there is no process-only loss here.

It suffices that the environment **contains a nonempty subclass B** with:

1. **Prefix-limit closure:** if every finite prefix of an infinite sequence occurs in B, that sequence belongs to B.
2. **Unbounded branching on each member of B:** for each admitted path in B and every cutoff, a later prefix has both next bits possible in B.

The definitions of these conditions never mention the predictor's mistakes. Construct the next bit opposite the prediction when possible; otherwise use the only available bit. By induction every finite prefix has an admissible extension. Closure selects one admitted infinite path. At each fork on that path the prediction is wrong and the other continuation supplies the information witness. Hence I4 for this event. The path depends on the policy. The selector may be noncomputable; the theorem does not require an actual online adversary.

[branchingCore](lean/RCCQuantifierBridge.lean) permits arbitrarily long deterministic stretches and arbitrary easy runs elsewhere in the ambient class. It is weaker than requiring a fresh hidden bit every turn or branching throughout the entire environment. The proof uses the private-free public lemmas of the original sequence model. It is not a proof that these premises are necessary.

**Falsifiers of weaker shortcuts.** Every finite prefix has both next values among eventually-zero sequences. Every prefix extends infinitely, A4 is strengthened to forced commitment and arbitrary lateness holds. Yet predicting zero makes only finitely many errors on every admitted run. Closure fails. Conversely, a single indefinitely ambiguous quiet history plus one-pulse alternatives is insufficient even though it permits arbitrarily late surprises. Unlimited computation does not separate identical transcripts. New evidence may remove a fork. A changing hidden state can be perfectly predictable (alternating bits); the absence of a later complete world decoder is irrelevant when the required answer is visible. If an eventual discriminator exists, a rule using it prevents later conflict errors, not necessarily all process failures.

The old sequential argument ranges over all binary labels; restricting admissibility to realizability by one path is not automatically equivalent to admitting every finitely realizable transcript. Compare [Bousquet et al., §3.1](https://arxiv.org/pdf/2011.04483#page=17) and [Alpern and Schneider on safety and liveness](https://www.cs.cornell.edu/fbs/publications/DefLiveness.pdf).

## Stochastic scope

**Checked here.** I6 draws uniformly from indices 0,…,m with a policy-specific map into admissible runs. The event has mass one exactly when all m+1 draws recur. Repetitions are allowed, unsampled runs have no mass. In the one-step experiment independentCoins, the state and seed form the four equiprobable pairs of two independent fair bits. The predictor sees only the seed, so exactly two outcomes are wrong. This is not identical to adversarial selection after the seed. seedwise by itself gives no probability-one result. A correlated seed carrying the state is additional information.

**Analytical extension, not compiled here.** For each fixed policy put a probability law on admissible full runs (including any randomized actions) and let Fₙ be measurable by time n in an increasing filtration. By [Lévy's conditional Borel–Cantelli lemma](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Probability/Martingale/BorelCantelli.html), the infinitely-often event agrees almost surely with divergence of the sum of conditional probabilities of Fₙ given the preceding history. This is an existing result, not an additional Lean declaration. A positive conditional lower bound at infinitely many predictable opportunities suffices. So does a divergent series of weaker conditional bounds. Independence across rounds is not required. Example: under independent fair next bits and nonanticipating decisions using only the past and independent coins, the conditional miss probability is 1/2. Every prefix forks; thus the structural-loss event here recurs almost surely for each fixed policy, even though a matching path exists for each deterministic policy.

Positive risks decreasing as 2^(-n), n≥1, have finite sum and do not suffice. Nor do positive marginal probabilities bounded away from zero: one random initial switch can enable all future events or none, giving constant marginal risk 1/2 but recurrence only with probability 1/2. A single probability-one set shared by all policies is different from probability one for each policy. For uncountably many policies one cannot exchange those quantifiers without further justification. No measured law for human or LLM runs is assumed.
