# RCC · When the active version is hidden

**Ben Bae · Lua (AI collaborator) · Omar AGI**  
[한국어 연구 보고서](REPORT.ko.md) · [Scope and stopping rule](SCOPE.md) · [Proof index](INDEX.md) · [Replication](DATA.md) · [Offline lab](Sandbox.html) · [Parent study](https://github.com/effacermonexistence/rcc-lean/tree/5f4d74f7924f0095a96a798d65809efed341059a/research/rcc-split-effect)

**How far can a safety argument follow a system that changes itself?** Consider one authorized irreversible action. After a change of controller, the current meter, timing model and reliability profile may be unknown. Every version can be correct in isolation and the combination still impossible to read. We give an exact admission test for a family, then treat switches during a longer observation using a second, explicitly segmented model.

This work concerns a fixed operational obligation: do not repeat a paid action and, in the decision problem, recognize loss in time to retry. It is not a claim about unrestricted recursive self-improvement, general desirability of an action or actual hardware. Distinguish three quantities: time for a verdict, number of observation blocks, and number of software iterations.

## 1 · A minimal failure

Two possible versions use a common pre-action reference r=0. In A the effect size is 1 with zero background variation. In B the effect size is 3 with variation up to 1. Both have immediate noiseless readout and one tick per sample. A reading of 1 may be **an effect in A or no effect in B**, forever. Each version alone needs one reading. Neither waiting nor smarter computation on that same input resolves the ambiguity. A trusted distinction between the versions does. See [foreverAmbiguous](proof/BlindFleet.lean) and [hides, noService](proof/VersionChain.lean).

## 2 · One version per recovery window

A finite list X is the set of modes allowed under the observed label. One mode is fixed but hidden during a window. The reader sees the reference r and the raw prefix, not the mode, underlying verdict or an external clock. It must work uniformly over all natural r. The model uses the parent [timed bit channel](proof/SampleClock.lean) and [calibrated sensor relation](proof/Calibrated.lean) unchanged.

Mode i has:

- Dᵢ old-work resolution slots, Vᵢ visibility lag slots, dᵢ = Dᵢ + Vᵢ. If old work pays, the ideal level changes from 0 to 1 at a permitted onset from 0 through dᵢ. Otherwise it remains 0.
- At most aᵢ bit errors on a paid history or bᵢ on an unpaid history, plus eᵢ visible erasures, over the entire word. Slots start at 0.
- The reported bit times Gᵢ plus a natural background y with |y−r| ≤ Jᵢ. A wrong bit is flipped before adding the background. Erasures are explicit. The background is otherwise unconstrained.
- Each sample takes τᵢ ≥ 1 physical model ticks. A retry reserves δᵢ more ticks. In the deadline specification a retry is a single extra action with that latency reserve. The receiver must still be authorized to act.

The decision is three-valued: wait, suppress, retry. Every emitted decision must be correct on every legal prefix. In each actual mode and outcome there must be a sample count within the relevant budget at which the reader resolves every legal word. The sample count may be a proof witness depending on the hidden world; the program cannot consult it. A verdict is latched once; repeated identical recommendations do not constitute fresh permissions.

### Ordered-pair test

Compare **paid in i** with **unpaid in j**. Define

> Bᵢⱼ = bⱼ if |Gᵢ − Gⱼ| ≤ Jᵢ + Jⱼ, and 0 otherwise.  
> Nᵢⱼ = dᵢ + aᵢ + Bᵢⱼ + min(eᵢ,eⱼ) + 1.

**Exact overlap.** At length n there is a common reference and a raw word compatible with both explanations iff

> Gᵢ ≤ Jᵢ + Jⱼ **or** n < Nᵢⱼ.

**Uniform deadline.** A common reader exists for budget T iff, for **every ordered pair** i,j in X including the diagonal,

> Gᵢ > Jᵢ + Jⱼ **and** max(τᵢNᵢⱼ, τⱼNᵢⱼ + δⱼ) ≤ T.

[VersionTwins.exactOverlap](proof/VersionTwins.lean) · [UniformWindow.universal](proof/UniformWindow.lean) · [Executable checker and reader](proof/VersionRead.lean)

**Why the formula is asymmetric.** A positive level in i cannot be mistaken for a negative level in j when the gap holds. It can be disguised as an erroneous positive in j only if the two positive bands overlap. Erasures are visible in both explanations, so they cost the smaller budget. At most dᵢ slots precede the latest positive onset. Only the lost branch needs time for a new execution.

**Tightness.** If the gap fails, use an immediate positive and a common constant raw level at an appropriate reference. Otherwise use dᵢ initial zeros, Bᵢⱼ common positives, aᵢ zeros and min(eᵢ,eⱼ) erasures, truncated to the required length. The positives spend the negative world's error budget, the later zeros spend the positive world's budget. The construction uses an actual common level for every paired symbol. Conversely, count readings inside the paid-mode positive band. A shared word must contain enough of them to explain success but cannot exceed Bᵢⱼ of them on the lost side. This gives the length bound. See `clashBound`.

**Construction.** The executable reader maintains two conservative tests. It waits if both sides survive or neither survives; it acts only when one side survives. The tests need not recognize the exact language of each particular word. Given a true mode, taking the maximum N across its opposite alternatives suffices. Necessity follows by feeding any earlier proposed verdict a shared word. With one known mode and τ=1, [BlindFleet.reduction](proof/BlindFleet.lean) proves equivalence at the existence level to `Calibrated.exactCost`.

|Example|A alone|B alone|Hidden union|
|---|---:|---:|---:|
|Overlapping absolute readings|1|1|No finite T|
|Onset at most 2 vs up to 2 false positives, same amplitude|3|3|5|
|Change B's positive amplitude from 1 to 2|3|3|3|
|Onset at most 2 vs 2 ticks per sample|3|2|6|

These are exact worst-case model ticks for these fixtures, not measured device latencies. A clock visible to the reader, tighter correlations or a known fixed small reference can change the result.

### What can change indefinitely?

A proposed new mode is admitted only if it passes its own test and both directed tests with every existing mode that shares its label. `BlindFleet.extend` characterizes that step exactly; `forever` preserves feasibility over every finite prefix of arbitrary proposals. `tagLaw` equates feasible trusted groupings with separating conflicting versions, given exact rosters. This does not require one label per version or assume that labels are costless. Admission may reject a proposal; there is no theorem that useful upgrades will continue.

[VersionChain.neverTwice](proof/VersionChain.lean) connects even a waiting reader to the prior [single-key plant](proof/SplitPlant.lean): assuming actual roster membership, truthful sensor correspondence within bounds, resolution of old work and exclusive enforcement, exposure (effects plus pending unit) never exceeds one. `integrated` adds decision feasibility under the installation rule. `progressIff` needs resolved observations plus the parent's service condition. Its synthetic report witness is a mathematical simulation, not a sensor supplied to the reader. A permanent wait is a counterexample to unconditional service, not a violation of the at-most-once invariant.

## 3 · Switching during an investigation

We now fix one underlying outcome over many public blocks. Each block has its own reference, known sample count, hidden mode and reset error budget. Conditional on a mode path and that outcome, all legal combinations of block records are allowed. This is a final-log inference model, not per-slot physical control. A block is a new interrogation of the same fact; no actuator runs between blocks in this abstraction.

[SegmentRule.law](proof/SegmentRule.lean) says that for each possible paid path and each possible unpaid path, some block must distinguish their ordered pair. Otherwise choose one common record per block to defeat any decoder. If modes may vary freely across blocks, `free` tightens this to **one block that separates every pair**. With correlated choices the stronger condition is unnecessary: two alternating profiles can work even though the independent choice with identical per-block options fails. `reset` shows that renewing a one-error budget every one-sample block can defeat even complete-log inference, whereas two contiguous samples under one such budget suffice.

### A stopping rule, not another layer of reviewers

For a graph of S schedule states, fixed block width and all infinite walks allowed by its initial states and edges, [ScopeCut.exact](proof/ScopeCut.lean) proves:

> Recovery of the fixed bit from the entire infinite log is possible iff it is possible from its first **S²+1** blocks.

Among S²+1 consecutive ambiguous ordered pairs some pair repeats. Replaying the loop creates two admissible infinite schedules with a shared log. No extra waiting can fix that pair. This is a worst-case bound on blocks, **not** on the cost of constructing the graph or proving the graph covers the world. The graph must include memory that constrains future changes. A graph with no infinite walks makes the universal property vacuous; require an actual walk for application.

**A family requires quadratic order.** [LongCycle.delay](proof/LongCycle.lean) uses two deterministic cycles of lengths h and h+1, with h positive. There are 2h+1 schedule states and only four possible measurement profiles. Every individual profile resolves in one sample. In the hard ordering the only distinguishing block is where the two special positions coincide. The first such block is h(h+1), by divisibility. Thus 21 states can require exactly 110 single-sample blocks. The general upper constant is not claimed tight.

**Where the stopping rule fails.** [LimitLab.terminalLog and noCommonDeadline](proof/LimitLab.lean) allow arbitrary finite postponement followed by a revealing mode. Every such pair eventually separates, but no common finite horizon suffices. Excluding the never-switch path by a promise is not an ordinary edge constraint on the original finite graph. `bypass` separately shows why reading perfectly cannot repair an extra uncontrolled physical output.

## 4 · Review

[Scope and prior art](SCOPE.md) · [Independent checks, data and falsifiers](DATA.md) · [Reuse terms](notices/REUSE.md). To replicate in an empty extraction run `python3 -B verify.py` with Lean 4.19.0 and Python 3.12. No external services are used. The inherited citation files describe the earlier paper, not a new release.
