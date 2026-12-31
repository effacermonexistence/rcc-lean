# Where does a proved interlock end? State completeness, residual work and observable effects

**Ben Bae · Lua (AI collaborator) · Omar AGI.** Local study · 2026-12-31 UTC.

## Problem

An interlock can be correct as a transition system while an implementation gives a forbidden pulse. The discrepancy can arise at the state abstraction, at a transition, in the path to the endpoint, or at the instrument that decides whether an effect occurred. These are not one obligation. This note separates them and supplies a small measured counterexample. The artifact extends the pinned [parent archive](parent/RCC-Protected-Boundary.zip); its nominal model is the inherited strict series contact, **not** the entire host, actuator or RSI stack.

## 1 · What a representative test proves

Let x be complete implementation state, v(x) the exposed register, u the current input, F the transition and y the chosen observable event. Time is discrete; events may themselves be traces of microsteps. A deterministic specification T takes the register and input and returns a successor register and an event.

    D(x,u) = (v(F(x,u)), y(x,u)).

Agreement with T on every run is equivalent to D(x,u)=T(v(x),u) on every reachable x and every u. Necessity tests the current sample and its successor on an arbitrary prefix. Sufficiency uses induction. If one reachable representative per register has passed, the missing condition is exactly that any two reachable states with the same exposed register produce equal D for every input. This is a condition on observable behavior and next abstraction, **not** equality of all hidden states. [Local criterion](proof/Refinement.lean#L37) · [Representative criterion](proof/Refinement.lean)

All outcomes of nondeterministic components must be covered, for instance by exposing the choices in the mathematical input alphabet. Sampling one outcome for each user input does not discharge this obligation. The result concerns the declared state projection; it is not an unqualified equivalence theorem for any black box.

### A tight horizon

Suppose the *full* machine has N states and is stationary on those states. Check every initial state and every input sequence up to length N, comparing the projected next state and event on the last transition. This is necessary and sufficient for all finite lengths and hence each sample of an unbounded run. Each reachable state has a reaching prefix shorter than N, by growth of the finite set of states reached within k steps. One further input checks the exit. A saturating N-state counter with a constant exposed register and the first unexpected event on input N shows tightness for N≥1. [Horizon.cutoff](proof/Horizon.lean#L70) · [Horizon.sharp](proof/Horizon.lean#L99)

N is a bound on *complete states*. It is not the number of bits, snapshots or sampled input pairs. The theorem does not say that N random samples suffice. A product with the specification can be needed if no fixed projection is known. We did not enumerate all input words of length N on a Mac. We used an explicit state representation, controlled histories and the formal trace criterion.

## 2 · Witness on a real execution channel

The C implementation independently computes a 4096-byte table from three register bits and nine input bits. There is no Lean table in the C program. Each input drives one step. The child returns its controller word on stdout. A separate descriptor transmits real HIGH/LOW byte pairs to a kernel pipe. The parent reads the pipe at step boundaries; it does not infer the actuation bit from stdout. The synchronous framing assumption is that the fixed worker writes the pulse before the reply and cannot execute another step until supplied its input. A pulse returns immediately to LOW, so inspecting only the final level would miss it.

Two builds of the behavioral rule within the same fixture differ by how one pending bit is used:

    reference authorization a = T(v,u).fire
    next pending             = a
    stale output             = a OR pending
    rechecked output         = a OR (pending AND a).

The last equation applies to a coalescing one-bit channel, not to arbitrary payloads. Both variants start with the pending bit cleared on each forced-state grid probe. All 4,096 representative probes match. An active renewed request (151, register 3) followed by a loop-open input (133) emits a second pulse only in the stale variant. Both reported decisions at the stop sample are identical. [Counterexample](proof/Latent.lean) · [Evidence](evidence/observations.json)

We also generated all five reachable exposed states and nine reachable states of the specified pending-bit machine using ordinary inputs after cold initialization. All 512 current inputs were applied after each preparation. In the history suite, 4,608 target transitions are embedded in 22,016 frames including setup. Reachability of the assumed hidden bit is inferred from the specified assignment and the previous controller output, not directly probed inside the CPU. Off-domain addresses are padded with zeros and excluded by an explicit predicate. [HistoryBinding](proof/HistoryBinding.lean)

The mapped Lean bits are not just hashes. Python decodes the direct effects and separately reported state/rearm bits into literal bit planes. Lean checks them by kernel computation, proves the projection at every Boolean address and the dynamic statement for the modeled hidden bit, then re-exports the literal tables. Re-exported bytes must match the decoded evidence exactly. There is no custom axiom asserting that a trace came from a particular device.

## 3 · GPU implementation, separately authored

The Metal shader contains its own arithmetic rule. For each of 4,096 lanes it first computes a provisional permission at the common input 151. That does not advance the state. A second buffer is submitted with a shared-event wait. Only after notification of that submission and a pre-release readback does the supervisor send the vector of final inputs. The event is then signaled. The result file contains the provisional word, the reported current decision and a separate per-lane actual store if enabled. A different process reads the complete shared mapping. See [Apple event semantics](https://developer.apple.com/documentation/metal/synchronizing-events-between-a-gpu-and-the-cpu?language=data).

The intentionally faulty version also accepts cached permission. It performs 3,072 stores, of which 3,024 differ from the allowed pattern. The direct and point-of-use versions each perform 48 stores. All their captured rows match the Lean model and the nominal CPU observations. This is a specific engineered contrast, not a production failure rate. The 4,096 lanes are independent samples, not an execution history. The sequential theorem concerns a state machine obtained from the table, not future invocations of arbitrary Metal binaries. [Measured comparison](proof/Fidelity.lean) · [Raw GPU records](evidence/gpu/gpu.json)

Exact equality can be stronger than required. For all prohibition predicates on time, absence wherever the reference is required to stay silent transfers exactly when actual pulse support is a subset of the reference pulse support. This allows omissions, which can violate a service or availability contract. A Boolean support proof does not protect the identity of an approved object: the existing exact-ticket rule is still needed. [Minimum bridge](proof/Fidelity.lean#L35)

## 4 · Which missing edges matter?

Let mandatory edges be K, uncertain candidate edges P and true exclusions A. Unexcluded edges are conservatively allowed together; the scope of sources and protected roles is fixed. Then universal certifiability over these completions is equivalent to viability of

    K ∪ (P minus A).

The upper graph itself is allowed. Its viable guard works for every subgraph and every per-sample reselection covered by it. A certificate exists exactly when a source-containing, sink-excluding cut is closed under K and **every potentially crossing edge** is excluded. Under monotone costs and truthful exclusions, a budget is sufficient iff some such frontier is truly absent and costs at most the budget. Unknown edges not crossing the selected cut need not be settled. This is a graph-cut formulation, not a claim of a new general min-cut theorem. [Frontier](proof/Frontier.lean)

The three-site instance has possible edges 0→1, 1→2 and 0→2. Proof of absence of 0→2 alone is insufficient; either 0→1 or 1→2 must also be excluded. At illustrative prices 2,1,3 in the same order, the minimum is 4. If the direct edge is missing even from the uncertainty inventory a positive check can be physically false. [Checked example](proof/CutExample.lean)

This is not a facility for discovering hidden wiring. Upper completeness, trustworthy absence evidence and joint realizability are different. When combinations are mutually exclusive, a safe upper graph still suffices but failure of that conservative check need not imply a feasible joint failure.

## 5 · Timing, common losses and residual effects

In a finite external observation period, suppose every reportable violation persists for at least d discrete observation instants. An admissible set B may suppress reports and F may falsely assert activity. Each set of faulty *identities* applies throughout the observation window. Sound discrimination of quiet from every allowed pulse is possible iff each candidate d-window, for every pair (B,F), contains a scheduled sample from a sensor outside B ∪ F. Otherwise the same reports can be explained both ways. The theorem concerns end-of-window detection, not causal prevention of damage already incurred. [WitnessWindow](proof/WitnessWindow.lean)

In a separate, deliberately conservative residual model, let stock start at most I and satisfy

    r(t+1) ≤ max(0, r(t) + injected(t) − drained(t)),
    injected(t) ≤ A, drained(t) ≥ B.

An active output requires positive opening stock. Silence from external interval D onward over the entire envelope holds iff A ≤ B and I ≤ D(B−A). Necessity uses an attainable maximal recurrence. With no guaranteed net drain an arbitrarily late pulse can come from a single retained unit. A deadline measured in host instructions is not a wall-clock bound after host loss. This is an abstract stock model, not a measured electrical law. [Residual](proof/Residual.lean)

## 6 · Transferring the result

[ActualBridge](proof/ActualBridge.lean) checks the following chain under explicit premises: a time-indexed relation covers the real source, transfer and sink events, the evidence supports a separating frontier, the independent contact has captured inhibit and lacks rearm clearance, the drain law holds, and each output has one of the declared origins (fresh permission, bypass flow or residual stock). This gives a **predictive tail** guarantee. A stronger retrospective statement about the whole interval additionally requires a sufficiently independent, sufficiently dense witness, a valid quiet observation and a warranted minimum pulse shape. A missing origin, hidden contact, shorter pulse, correlated blackout or no trustworthy external time axis can invalidate transfer.

The distinction between modeled and executed behavior is central in [ModelPlex](https://www.cs.cmu.edu/~smitsch/pdf/modelplex.pdf). Hardware behavior is likewise an explicit premise in [seL4's verification assumptions](https://backend.sel4.systems/Verification/assumptions.html). These are points of comparison, not third-party endorsements or certificates. The local CPU/GPU evidence demonstrates an observable correspondence and counterexamples on the tested interfaces. Neither the deployed chip's full state space nor the physical independence of its observation, power and clock channels was established.
