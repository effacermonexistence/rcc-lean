# RCC · When does a safe decision arrive?

**Ben Bae · Lua (AI collaborator) · Omar AGI**  
[한국어 연구 보고서](REPORT.ko.md) · [Lean index](INDEX.md) · [Sandbox & reproduction](DATA.md) · [Offline replay](Sandbox.html) · [Parent](https://github.com/effacermonexistence/rcc-lean/tree/f226891893fc3bae5c724f8ad041ae507f4a2525/research/rcc-hidden-version)

The previous study gave a finite cutoff for a particular class of finite schedule graphs. This study removes the finite-state hypothesis for a fixed binary obligation. It also asks when proof about one observable interface can transfer to another. There is no assumption that an arbitrarily improving system is itself finite, that it honors an unmediated stop signal, or that an external device has been measured.

## 1 · Three questions, three quantifier orders

Let P be the set of possible observation streams on which the old attempt ultimately paid one unit and U the set on which it paid none. They need not exhaust all streams or be disjoint. A reader observes only the first n symbols, not the true label. It may wait or give an irrevocable verdict. Correctness is required for **every** legal stream and at **every** answer. A repeated recommendation is not another dispatch.

Write cl(P) for the set of streams each of whose finite prefixes occurs in P. The witness in P may differ from prefix to prefix.

|Question|Necessary and sufficient condition|
|---|---|
|Can the complete stream identify the label?|P and U are disjoint.|
|Can one causal reader give a correct answer after finite time on every actual stream?|P misses cl(U), and U misses cl(P).|
|Can it do so by observation n?|The two sets of length-n prefixes are disjoint.|
|Can a safe gate authorize a retry eventually on every loss, without needing to declare success?|U misses cl(P).|

The first row allows inspection of the entire infinite stream. The second requires every actual stream to have **its own** finite certificate against *all* opposite explanations. The third requires a common horizon. The fourth is asymmetric: the price of uncertainty can be paid by waiting forever on success, but not on a real loss.

[Horizon.full, each, common and early](proof/Horizon.lean) and [RetryBoundary.law and split](proof/RetryBoundary.lean) formalize these equivalences. A correct answer on a shared prefix would contradict the opposite case. For the converse, answer when exactly one label is compatible. This constructs an optimal mathematical reader; determining which prefixes are possible can itself be noncomputable. The results concern observation, not an algorithm with bounded computation or latency. The positive examples below have concrete readers.

## 2 · A stronger negative result about the actual parent model

[LimitLab](proof/LimitLab.lean) allows a delay of arbitrary finite length before the reliable mode starts. Each early block permits a fresh false negative. The earlier result distinguishes a decoder on the full log from a common deadline.

[PromiseGap](proof/PromiseGap.lean) imports **the same promised paths and calibrated block evidence**, without replacing them by a looser example. One legal unpaid run reports zero forever. For each n there is a legal paid run showing the same first n blocks, then revealing the effect. Consequently every sound reader is silent at every finite time on the actual unpaid run. Even a request for **some** individual finite stopping time fails there. A full-log verdict remains possible. This strengthens the negative conclusion; it does not refute the parent.

Swapping which class requires an affirmative action changes the one-sided answer, not the two-sided answer. [RetryBoundary.differs](proof/RetryBoundary.lean) proves this asymmetry for the same two classes. A generous or adaptive timeout cannot substitute for evidence of settlement.

## 3 · What replaces a finite-state assumption?

Assume only that after each prefix there are finitely many possible next **paid-side observations**. The alphabet, number of hidden states and even the number of initial unpaid observations may be infinite. [ConeTree.exact](proof/ConeTree.lean) proves:

> Some uniform finite horizon exists **iff** cl(P) and cl(U) are disjoint.

Proof sketch. If opposite streams agree arbitrarily far, begin with an empty prefix extendable to arbitrary common depths. Among its finitely many paid-side successors at least one still has that property. Iterate, retaining consistent prefixes, and read the resulting diagonal stream. Every prefix occurs on both sides. Conversely, a common limit defeats every bound. Interchanging the labels gives the symmetric argument. Unlike the finite graph cutoff, this existence result gives **no numeric deadline** or enumerator. If both classes contain their own prefix limits, full-log identifiability already implies a uniform horizon under this branching condition. These hypotheses suffice; they are not individually necessary for every bounded example.

**Separations and cost.**

- A positive terminal report for either outcome after d blanks works in d+1 samples, with no common deadline when all finite delays are allowed. Under d ≤ H, the sharp uniform price is H+1. Both terminal messages carry information. Silence is not a negative report. See [DecisionSignal.price](proof/DecisionSignal.lean).
- Announce the arbitrary d in an additional coordinate of every sample. Both sets are now closed; the first coordinate branches infinitely at the root. The loss of a common deadline survives. Knowing d alone does not reveal the verdict. See `closedStated` and `noBoundStated`.
- [GrowingHistory](proof/GrowingHistory.lean) sends n independent paid flags over a four-symbol alphabet. A subsequent unary query asks for flag j. Each run is decidable in finite time; there is no fixed horizon. At the header boundary, even granting n and the future query index to the receiving reader, the exact handoff needs 2ⁿ distinct states (n bits). The proof reduces to [ReplayMemory.minimum](proof/ReplayMemory.lean). Hence no fixed finite summary works for every n with no other information path. This is not a general memory lower bound for learning agents.

## 4 · When does sandbox safety transfer?

For a simulator S and a target R with the same observations and ticket semantics, let Pₛ and Pᵣ denote paid streams. A gate maps a finite prefix to a retry recommendation. Its only safety duty here is never to recommend retry after an old attempt that will pay.

> **Every gate safe in S is safe in R iff Pᵣ ⊆ cl(Pₛ).**

[SandboxBridge.transfer](proof/SandboxBridge.lean). If coverage holds, any target-paid prefix occurs in a paid simulation and is blocked there. If not, a gate can authorize on missing paid prefixes. That gate is safe in the simulator and fails on the target. This is a statement about **all** such gates, not necessity for one fixed implementation. It requires prefix coverage, not equality of complete histories or equal frequencies.

Under coverage, some common safe gate serves every target loss iff Uᵣ misses cl(Pₛ) (`useful`). To bound actual effects one also needs `represented`: at most one additional physical unit, and any such unit has an actual grant on that stream. The model does **not** infer that linkage from a control panel. `count` then proves the total count is at most one. There is a real trade-off: enlarging the paid simulation language can improve safety coverage while eliminating a finite certificate for service.

A timeout safe under maximum delay H can duplicate an effect as soon as H+1 is permitted. A gate waiting for an explicit negative settlement remains safe and serves every loss in the two-sided settlement model, without a universal time limit. That negative signal must mean genuine finality, not “not seen yet.”

## 5 · A discrete-event implementation and its limits

The virtual plant has two power domains: command permission stops at s, stored energy permits queued work strictly before s+r, and the reporting path remains powered in the reference. Old work resolves at d, including irrevocable cancellation, and its terminal observation arrives at d+v. The reader sees the message and current grant, never the hidden outcome. A transfer authorized at d+v takes b more ticks to arrive.

[VirtualRail.reference, service, checked](proof/VirtualRail.lean) prove at most one effect and the precise success condition for all natural times in the stipulated model. With old work unpaid, service requires both d+v < s and d+v+b < s+r. A late report need not imply a late effect. Residual work can occur in the last powered slot. [TwinLab.strict, noPanelOnly and finiteTrap](proof/TwinLab.lean) exhibit a separate unobserved writer and, for any finite set of tested inputs, another mathematical plant matching that entire campaign yet failing beyond it. No model of adversarial intent is required.

The [Python sandbox](rail.py) implements an event loop rather than the Lean closed form. A Lean executable checks its logs; a separate Python oracle checks them again. Kernel-replayed examples and the complete data are described in [DATA.md](DATA.md). Even complete agreement establishes correspondence only on these virtual runs. For a field claim, target stream coverage, truth of cancellation, exclusive actuation, real time and power bounds, and independent measurement coverage require their own evidence.

## 6 · Reduction and attribution

The full-stream and finite-prefix characterizations use elementary indistinguishability and the prefix topology. Compare the strong-monitorability discussion in [*The Infinite, in Finite Time*, §6.2.6](https://arxiv.org/pdf/2608.23096#page=29). We work relative to two admissible stream sets; distinctions can disappear under assumptions about all streams. The diagonal argument is a finitely branching tree argument, not a new compactness principle. The memory reduction uses a previously formalized distinguishability argument. The parent-model witness, transfer interface, and end-to-end simulation are the particular contributions offered for review, with no priority claim.

For the distinction between implementation verification and validation against a real referent, see [NASA-STD-7009B §4.2.5](https://standards.nasa.gov/sites/default/files/standards/NASA/B/1/NASA-STD-7009B-Final-3-5-2024.pdf#page=29). This is a methodological reference, not a claim of conformance or endorsement.

[Reuse terms](notices/REUSE.md) and earlier citation metadata are retained. This is a research branch, not a numbered release.
