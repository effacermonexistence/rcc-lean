# RCC (Recursive Collapse Constraint)

**English** · [한국어](README.ko.md) · [简体中文](README.zh-CN.md) · [日本語](README.ja.md) · [Français](README.fr.md)

**What can an observer know about a system it is part of?** RCC studies the limits of inference for an embedded observer, such as a person or an AI agent.

> If two situations look identical through every channel available at decision time but require different answers, no rule using that information alone can guarantee the right answer in both.

**Ben Bae** (OmarAGI) · **Lua** (AI collaborator) · [Technical report v1.4.0 · PDF](paper/rcc.pdf) · [Theory](RCC.md) · [Verify](REPRODUCE.md)

## v1.8.0 · Maximum Sustainable Verified Self-Improvement Rate

On the fixed full tree, a decision every tick can be impossible while one decision per tick on average is attainable. Restrict either receiver state or sender lookahead to a finite bound per design, and the same number becomes an unattained supremum. We derive the exact rate under stated source, bandwidth, opportunity and lane assumptions.

[Paper · PDF](paper/sustainable.pdf) · [English · A–R](sustainable/README.md) · [한국어](sustainable/KOREAN.md) · [Formal results](sustainable/STATUS.md) · [Prior work](sustainable/PRIOR.md) · [Rebuild](sustainable/BUILD.md) · [Release](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.8.0)

## v1.7.0 · Can a system verify its own improvements?

A checker can prove successive improvements without new external facts. It cannot infer a fixed hidden verdict from two identical views that require opposite answers. We prove exactly when a trusted sender can supply a single code that meets every deadline on the specified tree. The test separates access to the truth from the capacity to deliver it.

[English paper](paper/endogenous.pdf) · [한국어 보고서](endogenous/KOREAN.md) · [A–H](endogenous/README.md) · [Lean](endogenous/Joint.lean) · [Review](endogenous/PRIOR.md) · [Counterexamples](endogenous/FALSIFY.md) · [Build](endogenous/BUILD.md) · [v1.7.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.7.0)

## v1.6.0 · How much evidence must arrive on time?

For the fixed branching schedule the full weighted cost inequality and its summability criterion now have a Lean 4.37.1 proof with a pinned Matveev dependency. The separate 4.19.0 regression suite checks the elementary reduction. A projection argument and the published Chubenko–Kurz construction narrow the 1,000-value test count to **20–29**, not an exact optimum. No new model study or priority claim.

[Paper · PDF](paper/rate.pdf) · [한국어](rate/KOREAN.md) · [Lean](rate/math/VerifiedRate.lean) · [Compiler output](rate/evidence/analytic.txt) · [Build](rate/BUILD.md) · [Priority](rate/PRIOR.md) · [Noise](rate/CHANNELS.md) · [20–29](rate/CUBE.md) · [Release](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.6.0)

Related proof: [Nairne’s forward sequence and the zero-extra-bit case](nairne/README.md). The weighted result covers every nondecreasing extra-bit schedule on this tree.

## v1.5.0 · What survives the priority audit?

The integer recurrence already appears in work on tree embeddings. We prove that its boundedness is independent of a positive initial seed, answering a question printed by Nairne. A separate hand proof closes the previous logarithmic gap for one deadline tree: the initial message count grows linearly with the horizon. The local model held every time; it did not realize the channel advantage. Neither formal correctness nor a bounded search establishes priority.

[Paper · PDF](paper/stream.pdf) · [한국어](stream/KOREAN.md) · [Prior art](stream/PRIOR.md) · [Proof status](stream/README.md) · [Code](stream/lean/) · [Local experiment](experiments/deadlines/README.md) · [Release](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.5.0)

## v1.4.0 · Can an intelligence improve faster than it can verify?

Yes, under specific conditions. A one-step change can require checking every protected task. There is a second limit even when transmission looks sufficient: 27 possible verdict histories fit in five bits, but the fourth deadline may already require 18 distinct prefixes where only 16 exist. The exact slot proof gives a finite lower bound. There is no universal slowdown theorem.

[RSI · PDF](paper/rsi.pdf) · [한국어 해설](REPORT.ko.md) · [Theorems 2 & 5](reductions/README.md) · [V(m,d,k)](verification-complexity/README.md) · [Partition costs](partition-separation/README.md) · [RSI model](self-modification/README.md) · [Prior art](prior-art/README.md) · [Falsification](counterexamples/README.md)

**What survived the audit?** The retention theorem reduces to Boolean consistency. With one existing hazard the verification problem is a known coding problem. Two deadline results remain [candidates for review](prior-art/ORIGINALITY.md), not established firsts. The bounds for 1,000 raw values, one hazard and binary tests narrow from 13–70 to **19–30**.

## Why “Recursive Collapse Constraint”?

Imagine an agent that sees only “Payment submitted.” The payment may have cleared or failed. The agent writes “Paid” in its notes. Later, it cites its own note as proof that the payment cleared.

- **Recursive:** one answer becomes an input to the next decision.
- **Collapse:** the agent treats an unsupported conclusion as a verified fact. Even if the payment happened to clear, the reasoning still failed.
- **Constraint:** rereading the same evidence cannot distinguish the two outcomes. A settlement record can.

This is why RCC asks what evidence a decision rests on, not just whether the final answer happened to be right.

## Four foundational conditions

| Condition | What it means for the observer |
|---|---|
| **Internal opacity** | It cannot fully inspect how it arrived at its answer. |
| **External blindness** | Its channels reveal only part of the surrounding system. |
| **Local frames only** | It has no single complete, stable, authoritative view across all situations. |
| **Forced prediction under uncertainty** | It faces pressure to decide even when the evidence is incomplete. |

The [formal model](audit/RCCPremises.lean) uses narrower tests. For instance, pressure to respond does not always compel a yes or no. The forced-answer proofs explicitly exclude abstention.

## The single boundary axiom

Pool the observer’s memory, sensors, tools and other evidence available **by the deadline**. The proposed axiom says that for every observer in the class under study, **the same two distinct states** are still indistinguishable across all its channels. The pair can differ from one observer to another.

$$
\forall O \in \mathcal{E}\;\; \exists s,t\in S_O:\quad s\ne t\quad\land\quad
\forall i\in I_O,\; V_{O,i}(s)=V_{O,i}(t).
$$

Here *O* is an observer, *I* its channel set, and *V* the reading of a channel in state *s* or *t*. If the pair exists, ask “Is the state *s*?” The two correct answers differ, but the observer sees the same input.

For a fixed view, all yes/no questions and unrestricted mathematical rules, this condition is [necessary and sufficient](boundary/lean/Compression.lean#L173) for the absence of a universally exact rule. The [four formal conditions imply it](boundary/lean/Compression.lean#L165). The [reverse fails](boundary/lean/Compression.lean#L116): information alone cannot force an observer to commit. We compress the conclusion, not all four meanings.

## v1.3.1 · Can failure remain possible without recurring?

**Yes.** An observer can lack a guarantee of permanent immunity and still have a flawless run. The foundation concerns structural incompleteness and the limits of guarantees under the four conditions. Collapse is the umbrella for structural inference failures arising from information constraints.

- **Q1** asks which states remain indistinguishable. **Q2** asks whether any rule can always be right. **Q3** asks whether the possibility of structural failure persists.
- **Q4** allows a different run for each later failure. **Q5** asks for one run with infinitely many failures for a given rule. **Q6** requires infinite failures on every infinite run. That last claim is not the foundation.
- **Q7** asks for probability one under a specified law. It does not rule out exceptional runs.

Part 1C §3 says “over open-ended operation, collapse signatures recur”. This is a separate claim about manifestations. The source does not fix a unique run quantifier, detector, rate or probability law. The audit preserves the statement and tests candidate readings without silently choosing one.

In the exact-history binary model, the same zero predictor on all streams can have zero, any finite number, or infinitely many structural losses. With all deterministic history rules, **every rule has a recurrent witness iff the admitted stream class is uncountable**. Under one fixed law with measurable singletons, **each rule loses recurrently almost surely iff no individual path has positive probability**. Lean checks a null-set formulation; the measure interpretation is separate.

[Seven propositions and scope](scope/README.md) · [한국어](scope/README.ko.md) · [Counts](scope/lean/RCCCounts.lean) · [Deterministic criterion](scope/lean/RCCRunSize.lean) · [Null sets](scope/lean/RCCNullRecurrence.lean) · [85 cases and controls](scope/COUNTERMODELS.md)

The reviewed cases do not establish a direct refutation of the clarified foundation. They do refute stronger readings. This distinction is not proof of the entire informal theory.

## Mathematical results

### Can an observer recover the present?

In a reversible lattice, each site stores two bits. Ask for one bit at the neighboring site at time *T*. Even the observer’s entire causal past may not determine it. **One tick later**, two local readings recover that earlier bit exactly for *T* ≥ 1. The new value still cannot be guaranteed. [One-tick proof](boundary/lean/Neighbor.lean#L86) · [How it works](boundary/README.md)

| Question | Result under the stated assumptions | Lean |
|---|---|---|
| Does embedding alone imply a blind spot? | No. A feedback device can distinguish all four synchronized current states. | [§10](boundary/lean/Feedback.lean#L139) |
| When does a blind spot follow from dynamics? | A remote difference can arise outside the causal radius and survive to the present. Local updates cannot yet convey it to the observer. | [§11](boundary/lean/PhysicalBoundary.lean#L88) |
| Can a finite extra message always recover the whole line? | No. There can be more remote alternatives than labels. | [§12](boundary/lean/SideInformation.lean#L45) |
| Is enough information enough to compute? | Program expressivity and stability across execution modes are separate requirements. | [§9](boundary/lean/Robust.lean#L84) |

The [scope controls](boundary/lean/LineWorld.lean#L110) include cases where synchronization succeeds. Applying the physical result to a person or an AI requires checking the assumptions for that system.

### When is a correction safe?

**REVAS** is the selection rule studied here. Its goal is to correct mistakes without losing any correct baseline answer. That goal is a design choice, not a consequence of the four conditions. If replacing the answer helps in one situation and harms in another that looks identical, a safe rule must wait for evidence that distinguishes them. [Adoption proof](audit/RCCAdoption.lean)

An agent can forget **where to look** without losing its ability to evaluate a receipt placed in front of it. Suppose the receipt is at one designated location or absent. Each query checks a single location. In this family every compression preserves all corrections attainable with supplied evidence. Finding the evidence is different.

For *n* possible locations, at most *k* retained symbols and a budget of *q* queries (positive integers), an encoding and adaptive search can capture every improvement without regression exactly when:

$$
n \le kq.
$$

| Locations | Retained symbols | Fewest queries in the worst case |
|---:|---:|---:|
| 100 | 100 | 1 |
| 100 | 10 | 10 |
| 100 | 1 | 100 |

A single query that checks every location would change the task. This is an [equality-query bound](study/RCCActive.lean), not a measurement of model tokens.

### What the proofs do and do not establish

A specific task can remain solvable if hidden distinctions do not matter. With mandatory decisions, a guarantee fails exactly when some group of indistinguishable situations has no common valid response. Persistent uncertainty does not alone imply [recurring errors](audit/RCCRecurrence.lean). A [closed branching core](fidelity/lean/RCCQuantifierBridge.lean) gives a sufficient condition for one recurrent run per deterministic predictor, not for every run or every proposed behavioral signature.

**Local pilot, separate from the proofs.** On eight synthetic routes, Qwen3.5 9B scored 64/64 when given the lookup. With optional search it made no queries and scored 32/64. In an exploratory follow-up requiring search it scored **16, 12, 10 and 10 out of 16** as retained symbols fell from 8 to 4, 2 and 1. [Prompts, actions and usage](experiments/route-memory/README.md)

## Lean verification

**Lean 4.19.0 · 108 modules · 797 distinct public theorem declarations**, including supporting lemmas and countermodels. The count is not a measure of novelty.

**v1.8.0:** 634 + 163 = 797 (Lean 4.19.0) · [Lean 4.37.1 · +24](sustainable/evidence/analytic.json) · [JSON](sustainable/classification.json)

**v1.7.0:** 536 + 98 = 634 (Lean 4.19.0) · [Lean 4.37.1](endogenous/BUILD.md) · [JSON](endogenous/classification.json)

**v1.6.0:** 481 + 55 = 536 (Lean 4.19.0) · [Lean 4.37.1](rate/BUILD.md) · [JSON](rate/classification.json)

**v1.5.0:** 443 + 38 = 481 · [N0–N5](stream/PRIOR.md) · [JSON](stream/classification.json)

**v1.4.0:** 369 + 74 = 443 · [N0–N5](prior-art/ORIGINALITY.md) · [JSON](prior-art/classification.json)

**v1.3.1:** The 331 declarations from v1.3.0 remain intact. This correction adds 38 declarations and 12 paired controls. The 85 audit entries are cases and controls, not 85 refutations.

[All declarations](sustainable/INDEX.md) · [Axiom reports](sustainable/evidence/axioms.json) · [Build log](sustainable/evidence/verification.txt) · [GitHub Actions](https://github.com/effacermonexistence/rcc-lean/actions/workflows/verify.yml) · [Download v1.8.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.8.0)

## Reproduce or challenge a result

With Git, Python 3.9+ and Lean 4.19.0 installed, check the frozen research release:

```sh
git clone --branch v1.8.0 --depth 1 https://github.com/effacermonexistence/rcc-lean.git
cd rcc-lean
python3 verify.py
```

The checker compiles the proofs and replays recorded pilot decisions offline. No account, API key, model weights, Mathlib or external Python package is needed. It must reject the claim that one symbol and one query suffice for two locations. [Instructions and direct Lean commands](REPRODUCE.md)

**Try a counterexample without Lean:**

```sh
python3 examples/challenge.py
```

Two encodings have the same gain and hazard counts per symbol. They agree with no evidence and with full evidence. Ask only “Is the raw value 1?” and they separate:

| Repairs without regression | Original view | Left | Right |
|---|---|---|---|
| No evidence | easy | easy | easy |
| Full evidence | easy, hard | easy, hard | easy, hard |
| One bit | easy, hard | easy, hard | **easy only** |

The program enumerates all five partitions and the selection rules. Edit a copy of [the five worlds](examples/five.json). To [challenge a claim](FALSIFY.md), give the theorem, assumptions, smallest witness and expected result.

<details>
<summary>Proof guide and evidence trail</summary>

The first 12 declarations are part of the audit’s 54. The study shares 17 of its 40 with the audit, giving 77 distinct declarations. The semantic audit added 72, then the observer studies added 182.

[Foundations](audit/original/) · [Assumptions](audit/) · [Study](study/) · [Fidelity](fidelity/INDEX.md) · [Causal results](boundary/README.md)

In the fixed-source model, preservation under every later disclosure is characterized by inclusion of the relevant hazard sets. For a source with *m* values, exactly *m* multi-valued tests are needed in the worst case.

[Safe corrections](audit/RCCAdoption.lean) · [Minimum alphabet](study/RCCAlphabet.lean) · [Test lower bound](study/RCCBattery.lean) · [Matching construction](study/RCCRounds.lean) · [Search cost](study/RCCActive.lean)

[Semantic audit](SEMANTIC_FIDELITY_AUDIT.md) · [Original claims](fidelity/LEDGER.md) · [Countermodels](fidelity/COUNTERMODELS.md) · [Quantifiers](fidelity/QUANTIFIERS.md) · [Assumption graph](fidelity/DEPENDENCIES.md)

[Historical log](evidence/joint-verification.txt) · [Reproduction contract](fidelity/RUN.md) · [Fidelity log](fidelity/evidence/verification.txt) · [Source accounting](boundary/README.md#source-identity-and-audit) · [33 paired controls](boundary/controls.json)

[Theorem guide](THEOREMS.md) · [LaTeX](paper/rcc.tex) · [Checksums](SHA256SUMS.txt) · [Changes](CHANGELOG.md)

[v1.0.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.0.0) · [v1.1.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.1.0) · [v1.2.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.2.0)

[한국어 가정 검토](audit/AUDIT.ko.md) · [한국어 연구 결과](study/FINDINGS.ko.md) · [한국어 판정서](SEMANTIC_FIDELITY_AUDIT.ko.md)

[v1.3.1 · Q1–Q7](scope/README.md) · [v1.3.1 · 12 paired controls](scope/controls.json) · [v1.3.0](boundary/INDEX.md) · [v1.3.0 · Lean](boundary/evidence/verification.txt) · [v1.3.0 · axioms](boundary/evidence/axioms.json) · [v1.3.0 · GitHub](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.3.0)

</details>

**Contribution and credit.** The proposed contribution connects safe correction, exact tests for future disclosures, the cost of finding evidence and the limits of obtaining it in time. It uses established factorization, graph coloring, counting and decision-tree methods. [Prior work](audit/PRIOR-WORK.md) · [Comparisons and priority questions](study/COMPARISON.md)

Ben Bae (OmarAGI) supplied the RCC concept and research direction. Lua assisted as an AI collaborator with formalization, proofs, counterexamples, experiments and writing. The public research materials include synthetic pilot prompts, not private product code or credentials.

**Ben Bae · Lua (AI collaborator) · Omar AGI**

The research materials may be used commercially under the terms below.

[Code: MIT](LICENSE) · [Report: CC BY 4.0](REUSE.md) · [Cite](CITATION.cff) · [BibTeX](references.bib)
