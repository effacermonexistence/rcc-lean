# Does the formal statement match RCC?

**Semantic fidelity audit · v1.2.0**

Ben Bae (OmarAGI) · Lua (AI collaborator)

[한국어](SEMANTIC_FIDELITY_AUDIT.ko.md) · [Source-level ledger](fidelity/LEDGER.md) · [Machine-readable ledger](fidelity/ledger.json) · [New declarations](fidelity/INDEX.md) · [Counterexample tests](fidelity/COUNTERMODELS.md) · [Quantifiers](fidelity/QUANTIFIERS.md) · [Proof receipt](fidelity/evidence/verification.txt)

**Verdict.** The broadest defensible reading is a limit on uniform guarantees. It is not the prediction that every observer actually fails repeatedly. A fixed-view error is not a definition of Collapse. The prior countermodels survive mathematically; none by itself establishes a direct counterexample to the full author-clarified proposition. This is not a proof of that proposition either.

## 1. What was the original proposition?

Source: *OMAR / LUA / RCC Engine v27.1*, Part 1C, verified against the pre-existing source fingerprint in [v1.0.0](https://github.com/effacermonexistence/rcc-lean/blob/v1.0.0/audit/PRIOR-WORK.md). SHA-256: `ddebcc0371b12134cfbe7faba9e2f10f0864b8c8fc8f0e28b415548a88434c8a`. [Source receipt](fidelity/evidence/source.json). The private original is not distributed. The audit verified its local bytes; the digest alone does not let a third party review a private text. The following is a public reconstruction, not a transcript.

- **Written theory.** Part 1C §0 (2284–2307) distinguishes a structural boundary from universal error. Under incomplete causal self-access, incomplete access to the containing environment, the absence of a complete stable globally authoritative frame, and pressure to predict or act, §3 (2376–2409) denies that an embedded observer can guarantee globally correct, globally coherent, permanently collapse-free inference *from local state alone across all possible inputs, contexts, environments and time horizons*. It also states recurrence over open-ended operation. These are different claims. The text allows exact bounded solutions.
- **Author clarification supplied for this audit.** Collapse is the overarching category of structural inference failures arising from information constraints. Hallucination and inference drift are manifestations, not peers of the parent category. The seven signatures include responses; they need not coincide, all be mistakes, or imply unsuccessful repair. The clarification resolves hierarchy, not the truth or temporal quantifiers of the claim. It does not retroactively specify one probability law or a complete failure detector.
- **Further source context.** §§4–5 (2410–2455) describe pressure, missing information, provenance loss and recurring patterns, rather than a transition kernel or seven event tests. §§6–8 (2456–2506) separate authority and rendering, error and structural failure. §12 (2600–2620) rejects fatalism. §14 (2638–2655) denies automatic independence of a verifier. None supplies a proof that the seven operational predicates below cover all structural events.

## 2. What did the first release actually prove?

The [original 77 declarations](THEOREMS.md) were compiled again from the v1.0.0 tree. The historical audit and study overlap; these are not 77 independent discoveries. In the exact-answer model correctness is equivalent to factorization of the target through the observation. A pair with equal observations and different required values precludes a total uniformly correct map. A perfectly sound optional gate must not commit on that pair. Temporal declarations concern wrong next bits under specified path classes. Derived results address endpoint decisions, preserving possible repairs, disclosure tests and the cost of finding evidence. None of the old proofs had a typed structural Collapse event.

## 3. What was missing?

The earlier proxy conflated four distinctions: a hidden feature versus causal opacity; a missing feature versus terminally unavailable evidence; loss of raw-state reconstruction versus lack of stable authority; and pressure versus unavoidable commitment. A single mismatch does not establish a process violation or causal history. Self-certification was also not identical to correctness. [Conditions and signatures](fidelity/ONTOLOGY.md) map these gaps explicitly.

## 4–6. Which counterexamples apply?

**Direct refutations of the full original claim: none established.** Bounded public-bit accuracy is expressly compatible with the original boundary. The infinite family of public predicates defeats a reading that the four reduced conditions force failure on any admitted workload. Hidden-feature redundancy defeats independence of the old decoder proxy, not of original A3. A matching path defeats universal-run mismatch. The one-pulse and eventually-zero families defeat stronger recurrence claims under specified domains. A correct endpoint reached through a broken process is not a clean trace. The disclosure and active-search counterexamples attack separate engineering hypotheses. See [the individual trials and targets](fidelity/COUNTERMODELS.md). A negative classification here means a logical mismatch, not evidence that RCC is true.

## 7–9. What follows, what needs a bridge, what is unresolved?

The written claim includes two different verbs. A system **being correct** everywhere differs from being able to **certify** this everywhere. A counterexample to uniform correctness rules out a sound universal certificate of that correctness, not the reverse. The local version in `soundCertificateBlocked` additionally requires a certificate determined by the view and sound on all compatible worlds. `truthWithoutCertificate` allows a correct realization without such a certificate. No general theory of self-knowledge is assumed.

The text does not fix which tasks are admissible after the observer chooses tools. Under a fixed non-injective view and every Boolean question about worlds, one can select a separating question. It does not follow that the actual task family contains it. With question-specific sensors, each sensor can lose information yet preserve exactly its own answer. If “uncertainty” already means incompatible correct answers under the final view, conflict was added by interpretation, not independently derived from the other premises.

For actual causal necessity, a second bridge is required. Two policies with identical initial traces can differ when the missing evidence arrives. A constant policy that ignores the new evidence can be wrong in a conflict class without a but-for effect. A matched evidence-only intervention and successful recovery on the pair suffice in the model. A faithful causal semantics for the full internal mechanism and a complete empirical taxonomy remain open.

## 10. Strongest justified statement

Fix an admissible world type S (use a subtype for the allowed inputs, contexts, histories and environments), a task and a permitted observation protocol. Its final transcript V contains **all** information available to the decision rule, including relevant prior history, adaptation, acquired evidence, and any accessible policy state. Let A be the response alphabet and K(s) the set of valid responses in world s. A total selector receives V(s), not s.

**Sharp decision boundary.** Assuming nonempty answers and at least one correct action per world, no unrestricted deterministic local selector can be correct everywhere **if and only if** some observation class has empty intersection of its valid action sets. In symbols:

```text
¬ ∃ p : V → A, ∀ s, p(V(s)) ∈ K(s)
   ⇔  ∃ x, ∀ a, ∃ s, V(s) = x ∧ a ∉ K(s).
```

The classical converse chooses a common action in each class. It says nothing about efficient computation. For exact Boolean answers, one same-view pair with opposite required answers is necessary and sufficient. For sets of answers pairwise compatibility is not sufficient: use three actions and let each world rule out just one different action. The intersection of all three is empty. See [validityBoundary, setValuedBoundary and pairwiseNotEnough](fidelity/lean/RCCAlignment.lean).

**From a pair to the parent event.** Equal complete transcripts imply the same decision. If commitment is mandatory on this pair, at least one member gets a wrong answer. On that realized member the answer is correct on the conflicting twin, so it has an information-relative structural witness. Including that class in Collapse is an explicit definitional bridge, not a discovery. Ordinary isolated mistakes and vulnerability without an actual violation are excluded. In the declared binary two-branch operational envelope, a conflict-free task also admits a clean decoder. [Structural proof](fidelity/lean/RCCStructuralFailure.lean).

**Protocol scope.** For all admissible strategies, a residual conflict must survive *each strategy's own terminal view*. Different strategies may have different witness pairs. A conflict before a permitted lookup is insufficient. The scope is one family of possible inputs, not a statement that each task or every actual run must fail. Under the specified admission of worlds, a counterexample to a single conjunct (uniform correctness) also suffices to defeat the stronger joint guarantee. It does not separately prove incoherence or every kind of Collapse.

**Temporal scope.** Structural non-immunity and worst-case existence coincide under the same domain and event in classical logic. A nonempty closed branching subclass with arbitrarily late genuine forks along each member suffices to construct one recurring structural-loss path per deterministic predictor. No closure of the entire ambient class is required. Equal finite prefix possibilities do not suffice. [Proof and controls](fidelity/QUANTIFIERS.md).

## 11. What would falsify this account?

For the exact binary result, give two admissible worlds with identical complete transcripts, opposite unique requirements and one committed, view-only rule correct on both. For the recurrence result, supply the specified closed branching core and a total prefix policy with only finitely many structural losses on every admissible path. For the semantic bridge, show that a labeled event lacks the required information connection or that the formalization drops a constraint explicit in the intended definition. Changing the evidence channel, permitting abstention, or restricting the question family challenges applicability rather than refuting the theorem. A stronger causal or mandatory-detector reading **already has negative controls** in [RCCFalsification](fidelity/lean/RCCFalsification.lean) and [RCCAlignment](fidelity/lean/RCCAlignment.lean).

## 12–14. Reduction, contribution and empirical status

Factorization, local knowledge of prerequisites, the distinction between finite witnesses and infinite behavior, adversarial next-bit construction and conditional probability criteria have prior mathematics. Full safe adoption reduces to classification on gains and hazards. See [the earlier reductions](audit/PRIOR-WORK.md) and [research comparison](study/COMPARISON.md). The new closed-core construction is presented as a conditional application, not a priority claim.

The contribution candidates remain the one-sided repair objective under every disclosure of a fixed source, its endpoint and test-family criteria, the minimum palette and the conjunction of passive retention with a sharp active cost separation. The equality-query family admits an encoder and a decision tree iff **n ≤ kq** for positive n and q. The single-location query restriction matters. No theorem predicts deployed token cost. All original derivations and the separate [local pilot](experiments/route-memory/README.md) are retained. No new model outputs were needed for this audit.

**Open problems.** Specify an independently motivated real-world task family and sensor budget. Identify causally meaningful loss witnesses using intervention records. Test which signatures are observable and whether they cover the structural events. Estimate conditional failure probabilities over fresh trajectories rather than transferring a worst-case statement into a population rate.

**Recommended revision.** Keep the boundary proposition and the recurrence hypothesis separate. State the observation budget and admissible family before using “inevitable.” Mark the seven signatures as a proposed taxonomy, and explicitly distinguish the author's inclusion, a mathematical obstruction, a realized violation and a causal intervention. No private source or historical theorem has been rewritten.

**Provenance.** Original conceptual theory → author clarification (scope only) → v1 proxies and mathematical reductions → conditional formal bridges and countermodels → separately derived research → empirical hypotheses → possible applications. The last two arrows are research directions, not logical entailments. Ben Bae (OmarAGI) supplied the concept, direction and clarification; Lua assisted with reconstruction, formal proofs, comparisons, verification and writing. This was not independent human peer review.
