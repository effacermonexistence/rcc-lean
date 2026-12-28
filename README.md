# Safe Correction under Information Compression

**Ben Bae** (OmarAGI) · **Lua** (AI collaborator)

Technical report 1.3.0 · Lean 4.19.0 · [MIT code](LICENSE) · [CC BY 4.0 paper](REUSE.md)

[Read the paper (PDF)](paper/rcc.pdf) · [What is RCC?](RCC.md) · [Reproduce the proofs](REPRODUCE.md) · [Challenge a result](FALSIFY.md) · [Theorem index](THEOREMS.md) · [한국어](README.ko.md)

## Can an observer recover the present?

Even an observer given its entire causal past can miss **one bit next door**. In a reversible two-bit lattice, the neighbor’s bit at time T cannot always be recovered by T. At T+1, two local readings recover that exact earlier bit for T ≥ 1. The new present is still out of reach.

[**Read the causal result**](boundary/README.md) · [One-tick Lean proof](boundary/lean/Neighbor.lean#L86) · [All 331 declarations](boundary/INDEX.md) · [Joint build log](boundary/evidence/verification.txt) · [Download v1.3.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.3.0)

| Question | Answer | Lean |
|---|---|---|
| What remains after pooling every usable channel? | In the unrestricted Boolean model, a shared indistinguishable pair is necessary and sufficient for the absence of a universally exact rule. | [§8](boundary/lean/Compression.lean#L173) |
| Is enough information enough to compute? | Program expressivity and robustness across execution modes impose separate requirements. | [§9](boundary/lean/Robust.lean#L84) |
| Does being embedded automatically imply blindness? | No. A synchronized feedback device can recover all admissible current states. | [§10](boundary/lean/Feedback.lean#L139) |
| When does the RCC condition follow without assuming the four predicates? | Local updates, an independently variable site beyond the causal radius and persistence of the difference suffice when all readings are derived from the cone. | [§11](boundary/lean/PhysicalBoundary.lean#L88) |
| Can any finite extra message repair full synchronization on the unrestricted line? | No. More remote alternatives can always be constructed than there are labels. | [§12](boundary/lean/SideInformation.lean#L45) |

These statements specify the observer, time, available information and state space. They do not assume every human or AI satisfies the physical hypotheses. The [scope controls](boundary/lean/LineWorld.lean#L110) retain the cases where synchronization succeeds.

**Verification:** 46 modules, 331 distinct public Lean theorem declarations, including lemmas and countermodels. The 149 earlier declarations remain unchanged; 182 have been added. [Source and count reconciliation](boundary/README.md#source-identity-and-audit) · [Axiom reports](boundary/evidence/axioms.json).

## What the semantic audit verifies

[Semantic audit](SEMANTIC_FIDELITY_AUDIT.md) · [한국어 판정서](SEMANTIC_FIDELITY_AUDIT.ko.md) · [All original targets](fidelity/LEDGER.md) · [Revised proofs](fidelity/INDEX.md) · [Assumption graph](fidelity/DEPENDENCIES.md)

**Collapse is the parent structural phenomenon; an incorrect answer is not its definition.** The original countermodels still compile, but none directly falsifies the entire author-clarified claim. A hidden feature need not change the right answer, and pressure to respond need not force a commitment.

With forced decisions, a guarantee fails exactly when some terminal information class has no common valid response. A separate [closed branching core](fidelity/lean/RCCQuantifierBridge.lean) suffices to construct a recurring loss on one run per deterministic next-bit predictor. This is not a theorem of recurrence on every run or of seven inevitable signatures. The [counterexample register](fidelity/COUNTERMODELS.md) preserves the negative cases, including a constant policy that remains wrong even when shown new evidence.

The v1.2.0 layer checks **77 historical plus 72 additional public theorem declarations**. These include auxiliaries and countermodels. [Reproduction contract](fidelity/RUN.md) · [Clean build log](fidelity/evidence/verification.txt) · [Precise quantifiers](fidelity/QUANTIFIERS.md)

A system can forget **where to look** without losing any ability to evaluate evidence it is given. How expensive can that distinction be?

**RCC (Recursive Collapse Constraint)** describes a limit of an observer that has only a local view and can reuse its own earlier decisions as evidence. An answer can reappear in memory without becoming better supported. A practical question follows: when is it safe to replace a baseline answer? **REVAS** is the selection rule studied here. It adds an explicit objective: never turn a baseline success into a failure. [Four conditions, limits and countermodels](RCC.md)

## Evidence acquisition under compression

Suppose a receipt is at a designated location or absent. A controller can inspect one location per query. We construct a family in which **every compression preserves every passively achievable safe correction**, yet forgetting the location can raise the optimal worst-case search cost from one query to *n*.

For *n* routes, at most *k* retained symbols and depth budget *q*, there exists an encoding and an adaptive policy covering every improvement with no regression exactly when

$$n \le kq.$$

| Locations | Retained symbols | Minimum worst-case queries |
|---:|---:|---:|
| 100 | 100 | 1 |
| 100 | 10 | 10 |
| 100 | 1 | 100 |

These are consequences of the [equality-query theorem](study/RCCActive.lean), not measurements of a deployed model. A single cheap “does a receipt exist anywhere?” query would change the problem and remove the gap.

## Verify independently

With Git, Python 3.9+ and Lean 4.19.0 available:

```sh
git clone --branch v1.3.0 --depth 1 https://github.com/effacermonexistence/rcc-lean.git
cd rcc-lean
python3 verify.py
```

The checker compiles the proofs and replays the frozen pilot offline. No account, model weights, API key, external Python package or mathlib dependency is required. [Installation, direct compiler commands and expected output](REPRODUCE.md) · [Local verification record](boundary/evidence/verification.txt) · [GitHub Actions](https://github.com/effacermonexistence/rcc-lean/actions/workflows/verify.yml)

## Local language-model pilot

[See the paired results, prompts, decision traces and usage](experiments/route-memory/README.md). Eight routes, four retention levels, a supplied lookup and two search protocols. Qwen3.5 9B scored 64/64 with the lookup supplied. When allowed to search, it made no queries and scored 32/64. In a separate exploratory follow-up requiring search, it scored **16, 12, 10 and 10 out of 16** as retained route symbols fell from 8 to 1. This checks a concrete policy; it is not part of the Lean proof.

## A counterexample you can change

```sh
python3 examples/challenge.py
```

Two encodings match per-symbol gain and hazard counts. Both pass the no-evidence and full-evidence checks. A third disclosure, *“is the raw value 1?”*, separates them:

| Repairs attainable with no regression | Original view | Left | Right |
|---|---|---|---|
| No extra information | easy | easy | easy |
| Full information | easy, hard | easy, hard | easy, hard |
| One bit | easy, hard | easy, hard | **easy only** |

The program tries all five evidence partitions and enumerates the gates. Change [the five worlds](examples/five.json) or provide another instance. [How to report a counterexample](FALSIFY.md)

## Results and proof boundaries

The model fixes the possible worlds, baseline answer, candidate answer and criterion. **Safe** means never losing an individual success of the baseline. **Repairable** means a safe selector exists; it need not be an efficient deployed algorithm. The original boundary conditions are operationalized in [the assumptions audit](audit/RCCPremises.lean).

| Question | Finding | Formal source |
|---|---|---|
| Is incomplete access enough to force an error on a given task? | No. The missing distinction must matter to the answer. | [Premises](audit/RCCPremises.lean) |
| Do indefinite ambiguity and arbitrarily long error histories force repeated errors on one admissible run? | No. Two classes can share every finite prefix and differ on recurrence. | [Horizon](audit/RCCRecurrence.lean) |
| Which corrections can a safe gate make? | Exactly those gains whose observation class contains no hazard. | [Adoption](audit/RCCAdoption.lean) |
| Can a compressed view survive all future disclosures of a fixed source? | Yes, exactly under a hazard-support inclusion condition. There is a matching minimum symbol count. | [Alphabet](study/RCCAlphabet.lean) |
| How many whole-partition tests suffice for *m* raw values? | Exactly *m* in the worst case for a fixed universal battery with multi-valued outputs. | [Necessity](study/RCCBattery.lean) · [Construction](study/RCCRounds.lean) |
| Does passive preservation protect active search cost? | No. The family above has an unbounded multiplicative gap as *n* grows. | [Active search](study/RCCActive.lean) |

## Contribution and provenance

The contribution we put forward is the **combination of a one-sided correction objective, an exact disclosure-test criterion and the separation from active search cost**. Factorization, partial binary classification, graph coloring and decision trees are established tools. We give the reductions, rather than counting the use of those tools as novelty. [Prior work and equivalences](audit/PRIOR-WORK.md) · [Closest comparisons and open priority questions](study/COMPARISON.md)

The formal claims are conditional. Neither the inevitability of seven behavioral signatures nor a particular token saving or accuracy increase in an LLM follows from them. A prior result with equivalent hypotheses and conclusions would change the novelty assessment.

### Evidence trail

1. [Original formalization](audit/original/) — 12 declarations, original archive, checksums and build record.
2. [Assumptions and reductions](audit/) — 54 declarations **including** those 12, with countermodels.
3. [Contribution study](study/) — 40 declarations, 17 shared with the audit, 23 additional.
4. [v1.1.0 joint check](evidence/joint-verification.txt) — **77 distinct public declarations in 16 distinct modules**, including lemmas. Three shared modules are byte-identical. Finite enumeration is a separate check, not a count of discoveries.
5. [Fidelity layer](fidelity/INDEX.md) — nine additional proof modules, explicit hypothesis tests and negative controls. [Historical release](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.1.0).
6. [Observer and causal boundary](boundary/README.md) — 21 additional proof modules, four finite enumerators, [33 paired controls](boundary/controls.json) and an integrated theorem map. [Previous release](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.2.0).

[LaTeX source](paper/rcc.tex) · [Release archives](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.3.0) · [Checksums](SHA256SUMS.txt)

## Credit, citation and reuse

**Ben Bae · Lua (AI collaborator) · Omar AGI.** Ben Bae supplied the RCC concept and research direction. Lua assisted with formalization, proofs, counterexamples, experiments, writing and packaging. [Contribution roles and license scope](REUSE.md)

[Citation metadata](CITATION.cff) · [BibTeX for the paper and artifact](references.bib) · [Version history](CHANGELOG.md) · [Original v1.0.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.0.0)

This release includes all public verification inputs and the synthetic pilot prompts. Private product prompts, implementations and credentials are outside the package.

## Conclusion

Evaluating evidence, locating it and obtaining it before a deadline are different requirements. In the model above, preserving every possible safe correction for each supplied readout still permits an arbitrarily large increase in the cost of locating that evidence. Even exact retrospective recovery need not identify the present. Test the question and the deadline that actually matter.
