# What would break the result?

[Definitions](README.md) · [Paper](../paper/endogenous.pdf) · [Control propositions and witnesses](controls.json) · [Compiler rejections](evidence/rejections.json)

Every impossibility statement in this version specifies the information boundary, target, success criterion and time horizon. The following are witnesses against **stronger interpretations**, not evidence that those interpretations were part of the original RCC text.

| Assertion to attack | Witness / discriminator | Status |
|---|---|---|
| Any partial information makes exact verification impossible | Constant true verdict on a mixed hidden-bit cell, `Origin.outsideNotNeeded`. | Lean |
| A closed machine cannot learn a new fact relative to its starting interface | Read the previously inaccessible resident bit, `Source.memoryUseful`. The combined internal state is not the starting view. | Lean |
| Any novel split suffices | Reveal the first of two bits, target both, `Origin.splitNotEnough`. | Lean |
| External origin or independence guarantees truth | Constant outside signal; erasure supports overlap even though the informative branch reveals the bit. `outsideUseless`, `helpsNotExact`. | Lean |
| No member can answer, so neither can the team | Each sees only one bit; pooling determines XOR, `Origin.jointOnly`. | Lean |
| Any certificate can overcome a hidden conflict | An unsafe twin can replay the same admissible witness at the same verifier view, `Origin.untrusted`. A trusted sensor restricting which witnesses are possible breaks the premise. | Lean implication |
| Access implies effective verification | Each index describes a total Boolean rule. Flip its own diagonal value. The full input suffices abstractly, yet every listed rule misses an input, `Origin.diagonal`. | Lean |
| Every pointwise safe move can be selected under ignorance | A common hidden bit requires opposite actions. A third, uniformly safe option changes feasibility, `Game.incompatible` and `safeAlternative`. | Lean |
| All finite plans always glue | Pick an arbitrary finite fuel count once. No finite count lasts forever. `Game.noCompactMenu`. | Lean |
| No infinite strict self-certified chain exists | Program n covers tasks i<n and checks the next index. `Game.autonomous` and `Control.selfUpdate`. | Lean |
| Every system can grow forever | An integer potential bounded above cannot increase strictly every step, `Control.saturation`. | Lean |
| Full separating access always gives a finite worst-case probe depth | Equality probes on naturals separate every pair but every fixed binary tree has finite capacity, `Probe.separate` and `noUniformDepth`. | Lean |
| Unlimited wire solves origin | One sender view, no informative hint, conflicting full paths, `Cost.emptySource`. | Lean |
| Full origin solves the wire | Identity view, no extra symbols, fixed initial capacity: combine `infiniteLaw` and `insufficientTotal`. With a second bit per step `Cost.stored` succeeds. | Lean components |
| Total bits settle deadlines | H=8, two extra bits, early K=1, late K=2, `Cost.timingMatters`. | Lean |
| Matching mean rates means no deadline failure | Two two-tick stages and period two need four ticks to return an answer. `Time.fastButLate`. | Lean |
| Bounded residual uncertainty means zero ambiguity | A unit-lag matched stream leaves one unresolved bit at every positive horizon, `Frontier.boundedButUncertain`. | Lean |
| Reachability can be dropped from the lower bound | Require just one fixed path. One constant initial label and constant packets suffice even at g=0. | Direct construction |
| A helpful stochastic signal must give exact information | With probability one half an erasure, else the true bit, uniform prior. Optimal accuracy rises from one half to three quarters; zero-error fails. | Probability by hand, support in Lean |

## Falsification protocol

1. To challenge necessity, give the actual hint map and sender map, all admissible paths, legal transcript alphabets and deadline decoder. A runtime receiving private side state at the decoder is a different problem. To challenge sufficiency, keep a full path image, truthful one-time helper, anticipatory sender, unrestricted maps, fixed alphabets and all deadlines. A proof of noncomputability alone attacks an effective strengthening.
2. Inspect `recordAt` and `Timely`. They include the initial signal and exactly the first t letters by depth t. Exhibiting an arithmetic packet budget without actual disjoint prefix allocations would not answer the packet question. Check the first changed time index, not a decoded trajectory viewed in hindsight.
3. Challenge the robust policy criterion with an observable state and full successor sets. If two hidden histories with the same claimed information state allow different continuation contracts, the state was not sufficient. A policy using hidden history is not an admissible witness.
4. A counterexample to the queue identity must use the same single-server FIFO stages, constant processing times, independent stage resources and unrestricted buffers. A resource bound says nothing about whether its inputs are correct. A counterexample to list counting must preserve full possible target count and all allowed reports.
5. A theorem-level objection should identify an exact declaration, its type, a violated definition or dependency, or a source that proves the same proposition. Model behavior without a justified mapping is a separate empirical issue.

The 18 new paired controls verify accepted well-typed witnesses, then demand a type error for the opposite type with the same witness. They are regression checks of the harness, **not** an automated search for semantic contradictions. The first historical negative control separately tests a false numerical comparison. The substantive counterexamples are the constructions above.
