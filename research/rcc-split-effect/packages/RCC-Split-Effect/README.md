# RCC · Recovery when the effect and the record cannot commit together

**Ben Bae · Lua (AI collaborator) · Omar AGI**  
[한국어 보고서](REPORT.ko.md) · [Proof index](INDEX.md) · [Replication & falsification](DATA.md) · [Offline lab](Sandbox.html) · [Commit Recovery](https://github.com/effacermonexistence/rcc-lean/tree/5e2bc3043fff1dd80fbc861379d05e43313260cc/research/rcc-commit-recovery)

## Question

An authorized, irreversible, single-unit command may already have taken effect when the writer dies. The next controller has no transaction shared with the effect. **When can it decide whether to send one replacement, without either losing or duplicating the effect?**

The answer depends on what can actually be learned and enforced. A local record can be indistinguishable on two runs requiring opposite actions. In our bounded model there is an exact joint limit on the magnitude of the observable change and the time available. We then give a separate repeated-recovery guarantee that allows unsuccessful deliveries, arbitrary client-journal contents and changing observation budgets. Neither theorem proves that a physical installation satisfies these premises.

## 1 · What the journal cannot tell us

Consider the cuts immediately before and after one effect but before its acknowledgement is made durable. The journal is blank in both. In one case the correct extra action is 1; in the other it is 0. [Interface.cut](proof/Interface.lean) instantiates these states using the new transition function and rules out a terminating deterministic plan consulting arbitrary stable functions of the journal alone. This is a counterexample to **journal-only recovery**, not to a receiver with persistent duplicate suppression.

More generally, a passive tool plan can issue new queries based on past answers. If it terminates correctly on every state, each state must have a finite list of queries whose answers exclude every opposite verdict. Proof: replay its actual finite path in any other state agreeing on those answers. [Interrogate.finiteWitness](proof/Interrogate.lean) is a necessity statement. In `pairwise` and `noTotalSearch` a completed effect leaves a detectable mark at one arbitrary natural-number address; no effect leaves none. Every opposite pair has a separating query. Yet a terminating negative decision examines only finitely many addresses and can always miss a mark. The quantifier order matters.

Even perfect instantaneous status need not be enough. Suppose old requests may land arbitrarily late. On the lost run a serving deterministic policy must eventually retry after a finite zero prefix. A run with the same zeros and a later commit contradicts safety. [FinishCut.unbounded](proof/FinishCut.lean) does not require a common timeout. It assumes no other separating signal and an extra, non-idempotent action. A genuine cancellation certificate or a change of actuator semantics would change the problem.

## 2 · Timed single-replacement model

The target is one eventual effect per **immutable key**, not one send. Prior work contributes a bit v: no eventual old effect (0), or one (1). Before acting, the observer receives a stream indexed from tick 0. With v=1 the ideal sensor becomes positive at p+q, with 0≤p≤D and 0≤q≤V. With v=0 it remains negative. D bounds the time for previous work to reach its final outcome; V bounds additional visibility lag. The latest onset D+V is permitted. No time in a producer log is silently substituted for either bound.

A sample is 0, 1 or a visible erasure. The entire observation has at most e erasures. It may also have up to a wrong non-erased bits in the old-success world, b in the old-loss world, including errors before onset. Fault positions and backgrounds may be chosen adversarially. The policy sees only prefixes; n samples cost n time units. It can wait, decide early or decide at the final tick. A decision is interpreted as latched once; repeated identical answers are not additional sends. `within` requires a correct decision on every allowed input, no contradictory irreversible decision at any prefix, and enough slack for a replacement on the loss branch. A replacement is **assumed** to add exactly one effect, without altering old work, within δ additional time units. We require the full δ of slack. Authority is assumed to remain available for this one-shot task. Withdrawal is modeled separately in §4.

**Sharp time law.** Let T be the deadline and

> N = D + V + a + b + e + 1.

A deterministic prefix policy for this model exists **iff T ≥ N + δ**.

- **Upper bound.** Ignore the first D+V slots. In the next a+b+e+1 samples, a success forces at least b+1 positives, whereas a loss permits at most b. Send the replacement iff the number of positives is ≤ b. This policy decides after N samples.
- **Lower bound.** For the first D+V samples both worlds can show zeros. Append b positives, a negatives and e erasures. The loss world spends its b errors and the latest-onset success world spends its a. The resulting common prefix has length N−1. It can be truncated for shorter horizons or extended on either side with correct bits. On the loss continuation no earlier irreversible send is safe. A policy must therefore have time for δ after sample N even if a no-send verdict could be made later.

[ReadCut.exactDelay](proof/ReadCut.lean) uses the earlier `Repair.criterion` on the more permissive suffix-only model. [SampleClock.attainable and online](proof/SampleClock.lean) put the common prefix inside the full onset-and-error model. [FinishCut.sharp](proof/FinishCut.lean) proves both directions with asymmetric deadline slack. Reads describe the old signal, not feedback from the newly sent unit. The sender never receives v as an input.

## 3 · An aggregate meter instead of a completion bit

Consider a reported level of zero or G plus a nuisance contribution. A flipped bit changes the indicated level before nuisance is added; an erasure remains an erasure. All numbers are natural. This is a specified sensor model, not a theorem about arbitrary analog readings.

|Information available|Exact condition in addition to T ≥ N+δ|
|---|---|
|Uncalibrated, nuisance ranges over [0,H]|G > H|
|Trusted pre-command reference r, nuisance y with abs(y−r) ≤ J, all r allowed|G > 2J|

[Meter.joint](proof/Meter.lean). If G>H, threshold at H recovers the reported bit. If G≤H, a constant reading of G can mean no effect with nuisance G, or an immediate effect with zero nuisance. Such a pair persists at any horizon. The time lower bound transfers by encoding each bit with zero nuisance.

[Calibrated.exactCost](proof/Calibrated.lean). Add J to a reading and subtract r. On valid inputs the result has nuisance in [0,2J]. Conversely choosing r=J embeds the entire absolute experiment with H=2J. Both maps preserve prefixes. The executable rule is simply **reading > r+J**. This necessity is uniform over references and allowed nuisance histories. A special known reference close to zero, temporal correlations or an additional identifying sensor may reduce the cost.

Example: r=100, J=1 and G=3 separate [99,101] and [102,104]. At G=2 both can yield 101. With D=2, V=1, a=b=e=1 and δ=2 the exact worst-case budget is 7+2=9. At six samples the common word `00010–` has legal opposite continuations. The numbers are model ticks, not measured seconds.

## 4 · Repeated recovery with a changing controller

Now relax the successful replacement premise. A fresh offer can be lost, land immediately or remain pending. One recovery round has the following order.

1. Resolve all old pending work: it either lands or is **irrevocably** canceled. A stale writer cannot later execute outside the model. The observation period may overlap resolution, but its late samples must refer to the resolved outcome.
2. Decode the current recovery window; send at most one unit if still authorized and no settled effect is detected. A single grant cannot be exercised concurrently by another writer.
3. Let the external outcome be lost, landed or queued. The local acknowledgement can be any bit. State changes and new readers may occur before the next round, subject to the same conditions.

For committed count P and pending bit Q the initial exposure P+Q is at most one. If the old unit finishes, the settled count S increases only by that unit; cancellation adds nothing. When S=1 decoding suppresses all offers. When S=0 one dispatch can add at most one to exposure. Consequently **P+Q ≤ 1 is inductive**, not an assumption on every future state. The journal is never read by the decision function.

[SplitPlant.safe](proof/SplitPlant.lean) and [Restart.historical, eventual](proof/Restart.lean) separate safety from progress. The count eventually stays at one iff it was initially one or some round has a pending completion or a permitted immediate-success opportunity. This disjunction uses the fact that, if already paid, no further success is needed. An initially empty system can lose every dispatch forever. This is not an unconditional liveness theorem.

[Interface.guarantee](proof/Interface.lean) and [SplitLab.throughChanges](proof/SplitLab.lean) connect the aggregate readers to repeated rounds. Reader bounds, levels and reference values may vary, but each observation must remain valid for the **same real obligation**. The model assumes a sound physical-to-meter relation, not an omniscient client. `SplitLab.rebase` exhibits a duplicated effect if a post-effect reading is reused as a new baseline.

If permission is off from round t, there can still be one residual completion at that round. Counts are stable from round t+1. A working permanent cancellation of remaining work gives stability from t. These are **round indices**, not a wall-clock shutdown guarantee. `Restart.lastEffect` and `Interface.witness` attain the extra round. A grant stop is not a queue fence.

`Restart.simulation` projects counts at round boundaries into the previous [OneSink](proof/OneSink.lean) model. Each step stutters or maps to one abstract consumption. This is a history projection after proving the bound, not an implementation of atomic commit, full call/return linearizability or a proof that each physical dispatch is authorized by an actual human.

## 5 · Why this is useful and where it stops

The previous design assumed an atomic effect and consumed marker. This alternative **moves** the trust obligation: serialized access, a real drain or cancellation boundary, a stable reference, valid reporting bounds, nonduplicating single dispatches, and a permission gate that a replacement cannot bypass. It does not remove the obligation. The two designs are not ordered by universal strength.

The sharp thresholds combine elementary distinguishability, asymmetric repetition decoding, prefix replay, interval separation and induction. The claim here is a checked composition and its counterexamples under the stated interface, not mathematical priority. Evidence of read latency, calibration, physical writer exclusion, the absence of alternate actuators and real-world shutdown response would require a separate correspondence case.

To reproduce: extract the archive into an empty folder, then run `python3 -B verify.py` from the study root with Lean 4.19.0 and Python 3.12 including SQLite. See [data and challenges](DATA.md). [Reuse terms](notices/REUSE.md) include the original attribution and earlier paper's citation metadata, not a new release.
