# When can an embedded observer know the present?

**English** · [한국어](README.ko.md) · [简体中文](README.zh-CN.md) · [日本語](README.ja.md) · [Français](README.fr.md)

[Home](../README.md) · [Theory](../RCC.md) · [Q1–Q7 · v1.3.1](../scope/README.md) · [English paper](../paper/rcc.pdf)

This chapter retains the v1.3.0 counts. For the 369 declarations and recurrence correction in v1.3.1, see the [scope audit](../scope/README.md).

**Ben Bae (OmarAGI)** · **Lua (AI collaborator)** · **Omar AGI** · RCC 1.3.0

[Report, §§8–13](../paper/rcc.pdf) · [Joint theorem index](INDEX.md) · [Reproduce](../REPRODUCE.md) · [Challenge a claim](../FALSIFY.md)

The observer belongs to the system being described. Count all information it can jointly use at the decision time. Can one decoder recover the whole state **at that same time**, for every admissible situation?

## A one-tick experiment

On the integer line every site x stores two bits. All initial assignments are allowed. Each tick, the first bit is the XOR of its right neighbor's two old bits. The second is the left neighbor's old first bit. Site 0 observes. Ask for the first bit of site 1 at time T.

| Time allowed | Target bit | What is possible? |
|---|---|---|
| Through T | Site 1 at T | Not always identifiable, even from the entire backward cone. |
| Through T+1 | Site 1 at T | Exact for T ≥ 1, using two readings at site 0. |
| Through T+1 | Site 1 at T+1 | The instantaneous obstruction holds again. |

For any initial field, toggle only the first bit at site T+1. The change cannot reach site 0 by T, yet it changes the target at site 1. At T+1, XOR the new first bit at site 0 with its value at T−1. This recovers the bit at site 1 at T. [Read the proof](lean/Neighbor.lean#L86) or run [the finite ring comparison](checks/sync.py). The twin can change with the deadline. This is not an assertion that a particular policy repeatedly errs along one actual run.

## Four steps in the argument

1. **Joint information.** With one fixed observation and unrestricted mathematical decoders, failure of perfect accuracy on all Boolean questions is equivalent to a shared pair of different states with identical observations. The archived four predicates imply that pair. The reverse fails: no property of observations alone can force a policy to commit. A separate lossless formulation keeps the commitment requirement explicit. [Compression](lean/Compression.lean) · [Question-dependent sensing](lean/MenuCriterion.lean).
2. **Computation.** Which questions can the available programs answer? When one reference mode is always legal, robust accuracy factors into separation, nominal expressivity, and stabilization. The exact formula-tree threshold is a gate count, not a token estimate. [Mode dependence](lean/Robust.lean) · [Calibration](lean/Calibration.lean) · [Threshold](lean/Results.lean).
3. **Embedding.** Coupling need not cause blindness. A two-bit controller can reconstruct a third, external bit from its registers on a synchronized four-state support. Include unsynchronized initial states, and the answer changes. Retaining the full history and retaining only the last observation also differ. [Loop and counterexample](lean/Feedback.lean) · [History](lean/History.lean) · [Open future](lean/Horizon.lean).
4. **Causal obstruction.** Local updates, a separately variable initial site outside the decision radius and preservation of that difference imply a residual pair. Joint data must be obtained from the backward cone. The two observer states agree but their environments still differ **now**. Neither the archived four predicates nor residual blindness is assumed in this derivation. [Propagation](lean/CausalCone.lean) · [Physical conditions and theorem](lean/PhysicalBoundary.lean#L88).

## How far the conclusion travels

The exact radius test requires all initial assignments, at least two values, injective global updates and access to the full cone. For arbitrary admissible inputs, recovery from the ideal cone is possible iff agreement on its initial ball determines the present. [Restricted inputs and erasure](lean/LineWorld.lean) demonstrate why finite speed alone is insufficient. A freely designed extra label for N mutually indistinguishable preparations with distinct present states must have at least N possible values. This is about recovering the whole state, not a particular bit. [Side-information bound](lean/SideInformation.lean).

The [signal theorem](lean/IncomingWave.lean) also covers an unbounded past. The continuous wave equation calculation in §13 is a separate analytic illustration, not a Lean PDE proof. Applying these conditions to all humans, AI systems or the actual universe would require an independent argument about applicable dynamics, initial data, observer boundaries and admissible channels. This package does not assert that universal step.

## Source identity and audit

The earlier release checks 149 distinct public theorem declarations. The four local studies were **cumulative**, so their standalone totals cannot be added. The joint release uses the following disjoint increments:

| Study snapshot | Additional modules | Additional declarations | Finite comparison |
|---|---:|---:|---|
| [Questions](https://github.com/effacermonexistence/rcc-lean/releases/download/v1.3.0/RCC-Four-Only.zip) | 3 | 24 | [Sensors](checks/questions.py) |
| [Observer](https://github.com/effacermonexistence/rcc-lean/releases/download/v1.3.0/RCC-Observer.zip) | 7 | 71 | [Modes, gates, compression](checks/observer.py) |
| [Embedding](https://github.com/effacermonexistence/rcc-lean/releases/download/v1.3.0/RCC-Embedding.zip) | 5 | 44 | [Coupled states](checks/embedding.py) |
| [Synchronization](https://github.com/effacermonexistence/rcc-lean/releases/download/v1.3.0/RCC-Sync.zip) | 6 | 43 | [Rings and side labels](checks/sync.py) |

The snapshots preserve standalone source, explanations, commands, and receipts. [SOURCES.json](SOURCES.json) maps the archive digests and the additional sources. In the joint build only the import of the extracted CountLemma in CapacityTest changes: it points to the original [RCCRounds](../study/RCCRounds.lean#L33) instead. The proof of injectionSize is the same. The checker verifies both input and integrated digests. All previous Lean sources remain byte-identical.

The top-level verifier builds **46 modules and imports 331 distinct public declarations** including lemmas and countermodels. See [compiler transcript](evidence/verification.txt), [declaration positions](theorems.json), [paper map](paper-map.json), [axioms](evidence/axioms.json), [project dependency graph](evidence/kernel.json), [paired tests](controls.json) and [negative diagnostics](evidence/controls.json). The graph records generated artifacts as well as source declarations; compiler-only entries outside the logical closure are not proof premises. None of these counts is a count of discoveries.

Code under [MIT](../LICENSE), exposition under [CC BY 4.0](../LICENSES/CC-BY-4.0.txt). [Attribution](../REUSE.md).
