# Claim ledger and comparison with prior work

## Source and method

The source under review is **OMAR / LUA / RCC Engine v27.1**, text SHA-256
`ddebcc0371b12134cfbe7faba9e2f10f0864b8c8fc8f0e28b415548a88434c8a`.
The reviewed propositions are restated below. The private policy itself is not required for the proofs. The first set of proof sources is preserved [unchanged](original/). This is a bounded comparison, not an exhaustive novelty or patent search. A proof of an implication is a different object from a historical priority claim.

| Source passage | Operational reading | Verdict |
|---|---|---|
| Part 1C §§2–3, four conditions and boundary | A deterministic observer is limited to its final available view. Universal exactness is impossible if the domain contains a pair requiring distinct answers under the same view. | Proved; one hidden feature suffices for unrestricted Boolean tasks. The four conditions in the information-loss interpretation do not suffice for every restricted family. |
| Part 1C §§3, 5, structural possibility, recurrence and seven signatures | Eventual correctness on every admissible infinite run vs existence of recurring wrong answers on some run for each policy. | Different quantifiers separated by countermodels. Errors are not definitions of the seven signatures. No general derivation of those signatures, independence of all four premises, subjective self-knowledge, or empirical frequency is claimed. |
| Part 1C §§9, 14, verifier recursion | A reviewer gets the original view and a deterministic transcript computed only from it. | The attainable repair set is invariant. New evidence is useful to the extent it distinguishes relevant states. No assertion of statistical independence or limits on compute gains. |
| v27.1 semantic-verifier revision §§2–5 | The same validity predicate scores the baseline, candidate and delivered answer. Safety means never losing a correct baseline answer, not positive net score. | A necessary and sufficient separation condition; not a certification of a specific implemented verifier. |
| Derived research extension, not quoted from the source | Preserve the repair set under every readout of one fixed extra source, allowing both unrestricted and encoded policies to use that readout. | An exact pair test and a strict counterexample to endpoint-only testing. A conflict graph reduction is included. Novelty not established. |

## Reduction audit

### Observations and correctness

The mathlib result [Function.factorsThrough_iff](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Logic/Function/Basic.html#Function.factorsThrough_iff) states the familiar factorization condition for a nonempty codomain. Substitute the answer function for the function to be factored and the observation for the intermediate map. This is exactly the single-question statement in [RCCBoundary](original/RCCBoundary.lean), up to order and orientation. [RCCScope](original/RCCScope.lean) applies it by question. No mathlib import is needed for our self-contained proof.

### Local knowledge, refusal and deferral

Yoram Moses, [The Knowledge of Preconditions Principle](https://arxiv.org/pdf/1606.07525#page=8), Theorem 3.1, relates a necessary condition for an action determined by local state to knowledge of that condition. Here the action is adoption; its safety precondition is absence of a hazard. [RCCReduction.safetyAsKnowledge](RCCReduction.lean) uses universal quantification over the current observation class. This connection does not require identifying all of RCC with epistemic logic.

El-Yaniv and Wiener, [On the Foundations of Noise-free Selective Classification](https://jmlr.org/papers/volume11/el-yaniv10a/el-yaniv10a.pdf#page=6), examine error-free selective decisions and maximal coverage under agreement. [Mozannar and Sontag](https://arxiv.org/abs/2006.01862) study learning to defer. [Laroche, Trichelair and Tachet des Combes](https://arxiv.org/abs/1712.06924) address baseline-relative policy improvement in batch RL. These are related objectives, not identical assumptions: our floor compares correctness state by state, not expected reward, generalization error, or a learned risk estimate.

### Static repair and feature reduction

Let H be the hazards and G the gains. The pointwise repair set is G intersected with the lower approximation of the complement of H. [RCCReduction](RCCReduction.lean) proves that identity. It also proves, for the same selector, that protecting every baseline success and capturing every possible gain is precisely separation of two partial labels. Conversely any two disjoint classes can be encoded as a trial. Deleting neutral states leaves the original factorization problem. This is stronger evidence of reduction than a similarity in terminology.

Compare Miao et al., [Relative reducts in consistent and inconsistent decision tables](https://iip.tongji.edu.cn/2009INS_MDQ.pdf#page=4), §3.1, on preserving regions, decisions and relative discernibility. The one-sided objective here preserves the recoverable gains, not every decision class. Wang, Liang and Qian, [Attribute reduction: A dimension incremental strategy](https://dig.sxu.edu.cn/docs/2022-11/bb532204cdee4ffa9ccb52560f86953f.pdf), consider the addition of attributes. Their incremental update setting is relevant to the side-information question; this comparison does not assert an identity with our pair test.

### Infinite streams

Belot, [Absolutely no free lunches!](https://www.sciencedirect.com/science/article/pii/S0304397520305107), §3, Propositions 3.1–3.3, gives prior results on eventual next-bit prediction. Bousquet et al., [A Theory of Universal Learning](https://arxiv.org/pdf/2011.04483#page=17), §3.1, Theorem 3.1, explicitly specify realizability for every finite prefix. Here the eventual-zero restriction is on a single infinite stream. Applying a prefix-realizability theorem to the latter without examining the domain would change the problem. Alpern and Schneider, [Defining Liveness](https://www.cs.cornell.edu/fbs/publications/DefLiveness.pdf), give the safety/liveness topological context for the finite-prefix distinction. No discovery claim is made for adversarial diagonalization or that distinction.

### What is left to assess

[RCCFutureEvidence](RCCFutureEvidence.lean) derives a specific obstruction for **all later coarsenings** of a fixed source, relative to **repairs already attainable** on a possibly ambiguous uncompressed problem. [RCCGraph](RCCGraph.lean) proves that preserving these opportunities is proper coloring of a graph defined without the encoder. Compare [Koulgi et al.](https://scl.ece.ucsb.edu/sites/default/files/publications/d03_3_0.pdf) and [Malak](https://arxiv.org/pdf/2204.11927#page=2) on confusability and functional compression with side information. Graph coloring itself is not new. Here the edge test removes collisions already blocked by a hazard on the original view sharing an endpoint's raw value. Our criterion concerns possibility of correction, not bit rate or full source recovery.

The question for a priority review is whether that specific endpoint obstruction, equivalently the reduction to testing singleton/pair membership readouts, is already a known result or an immediate corollary in those literatures. An absence of a match in this limited review is not evidence of first discovery. In particular the extension is **not** a proof that compressing an actual model prompt preserves accuracy.

## Machine-checkable map

| File | Count | Role |
|---|---:|---|
| [Original sources](original/README.md) | 12 | One-step factorization, toy counterexamples, unrestricted streams |
| [RCCPremises](RCCPremises.lean) | 7 | Assumption dependence, scope and single-pulse countermodel |
| [RCCRecurrence](RCCRecurrence.lean) | 6 | Prefix transfer, recurrence separation, sequential fallback limitations |
| [RCCAdoption](RCCAdoption.lean) | 6 | Pointwise safe repair set and jointly attainable upper bound |
| [RCCChannels](RCCChannels.lean) | 6 | Recursion, added signals, fixed-policy and all-policy compression |
| [RCCReduction](RCCReduction.lean) | 6 | Lower approximation, two-way encoding and factorization |
| [RCCFutureEvidence](RCCFutureEvidence.lean) | 5 | Pair membership characterization and full-state limit |
| [RCCGraph](RCCGraph.lean) | 2 | Loop-free conflicts and exact coloring formulation |
| [RCCExample](RCCExample.lean) | 4 | Four-world example with an explicit selector |

These are counts of checked public declarations, not counts of independent contributions. The compiler log includes the logical dependencies of the public declarations, including those inherited from helper proofs.
