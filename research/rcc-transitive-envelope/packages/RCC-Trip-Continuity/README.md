# RCC · When the working cutoff keeps changing

**Ben Bae · Lua (AI collaborator) · Omar AGI** · Offline follow-up to RCC Trip Sandbox · 2026-12-31 UTC

[한국어 연구 보고서](REPORT.ko.md) · [Open Sandbox.html locally](Sandbox.html) · [Theorems](INDEX.md) · [Machine results](evidence/results.json) · [Shortest witnesses](evidence/sweep.csv)

**One switch works at each instant** does not imply **one switch has had enough time to stop the load**. Two serial barriers each needing two advances cut in two ticks if the same one progresses throughout. Give B the first tick and A the second: neither trips. Three qualifying ticks suffice. Reset accumulated progress at a handoff, and even a previously blocked path may reopen.

## Reproduce offline

No hardware, pip packages or account needed for the Python and Lean checks. Use Python 3.12 and Lean 4.19.0 with Std. Extract into a new directory. Inspect scripts before running. The separate UI is a local file with no server or network dependencies.

~~~sh
python3 -B sandbox.py --limits 2 2 --deadline 2
python3 -B sandbox.py --limits 2 2 --deadline 3
python3 -B sandbox.py --limits 2 2 --deadline 3 --blackouts 1
python3 -B sandbox.py --rules 20 --limits 1 1 --deadline 1
lean --version
python3 -B verify.py
~~~

The full verifier checks hashes, compares inherited sources with [the exact original](parent.zip), compiles ten modules in disposable storage, runs a second concatenated --trust=0 build, compares declared dependencies, checks 16 intentional rejections, regenerates the executable lookup tables and runs the Python searches. It reconstructs the offline viewer from fresh results. The retained record-mode switch only creates a previously absent evidence directory. To replay the **earlier** lab separately, unzip parent.zip elsewhere and use its own verify.py. [Earlier public research](https://github.com/effacermonexistence/rcc-lean/tree/674c4d69e599e2081e91f0e8c3fbc9cdebe40bc5/research/rsi-release-gate) · [Reuse](notices/REUSE.md).

Optional UI smoke check: with Playwright for Node and Google Chrome installed on macOS, run `node check-viewer.cjs /new/empty/output-directory` from this folder (make that external directory first). Its two synthetic browser contexts load only Sandbox.html offline. Screenshots are not formal evidence.

## 1 · Sharp bound for heterogeneous, additive serial barriers

Let n ≥ 1, 1 ≤ k ≤ n, and let cell i trip permanently upon reaching Lᵢ ≥ 1 credits. Each qualifying tick serves at least k distinct cells, with at most one credit per cell per tick. Which cells work may change arbitrarily; no stochastic independence is assumed. All credited effort is retained. Demand can persist, and one tripped cell is sufficient to cut this route. At most Q ticks by deadline D can be unproductive, with 0 ≤ Q < D. Write R = D − Q. The exact condition for forcing at least one trip by the deadline in this service class is

**R k > ∑ᵢ min(R, Lᵢ − 1).**

If the path must cross all these barriers, this suffices to prevent subsequent effects. Necessity for *actual* failure also needs an available load, no other inhibitor, and realizability of the service schedules. Extra physical interlocks can make the inequality unnecessary. If Q ≥ D, no positive service is required before D. A continuously frozen but energized model is a counterexample in that regime. Reject infeasible k > n rather than using empty schedules to certify safety.

**Proof.** An untripped cell can absorb at most cᵢ = min(R,Lᵢ−1) advances. Double counting gives necessity for an escaping schedule. For sufficiency put cᵢ consecutive marks into successive residues modulo R, carrying the start offset across columns. More explicitly let Pᵢ be the sum of the first i capacities. At opportunity t, 0 ≤ t < R, use

    x(t,i) = floor((Pᵢ₊₁+t)/R) − floor((Pᵢ+t)/R).

The difference is 0 or 1. Each column has exactly cᵢ marks. Row sums telescope to floor((Pₙ+t)/R); every row therefore has at least k when total capacity is at least Rk. Equality is *not* enough to force a cut. [ServiceWindow.lean](proof/ServiceWindow.lean) contains the two directions, including the construction, not just existence by counting. [ContinuityCut.lean](proof/ContinuityCut.lean) moves to wall time, using the slowest allowed clock for the lower construction.

**Changing implementations.** [WindowCut.changing](proof/ContinuityCut.lean#L58) is a one-way transfer, not an assumption-free result. At each boundary the new state's projected credit for each protected barrier must be at least the old credit plus progress, clipped at its threshold. Every realized output must require each relevant credit to be below threshold. This allows a conservative replacement or internal re-encoding. It requires persistent *logical* obligations and a common mapping; renaming a debt, moving it outside enforcement or resetting it is not licensed. The theorem does not assume monotone clocks inside the changing worker. The environment supplies the external clock and effective-service assertion.

## 2 · Concrete two-cell system with reconfiguration

[ShiftRig](proof/ShiftRig.lean) starts at zero credits on a main path. Each external tick has two cell statuses in {advance opportunity, frozen, control power absent}, a communication bit, a replacement/handoff bit and a delayed old grant bit. A move toggles the pending job between main and delegate. Repeated moves stand for any number of such changes, not arbitrary rewiring. Loss of power blocks its cell while absent; a frozen powered cell retains its last state. The load can continue demanding. Communication can remain unavailable. A delayed grant can recur. The five controls are:

| Bit | On | If missing |
|---|---|---|
| 1 | Carry credit through handoff | Both counters restart on a move |
| 2 | Carry through power loss | A powerless cell loses credit |
| 4 | Local trip on missing link | No progress when offline |
| 8 | Reject old grant | A delivered stale grant clears progress |
| 16 | Both paths cross both cells | A delegate bypasses the first cell |

At each boundary apply the specified resets, then at most one effective advance per cell (saturation 3), toggle the route if requested, then observe **post-step** conduction under current power. A zero-opportunity tick has neither cell ready to advance. Among the first D ticks at most Q such ticks are permitted; this is an availability constraint on the rig **not** a guarantee on its firmware. After D there is no service lower bound. Time starts at the external STOP; D=1 tests the first post-step state. Sub-tick events, restore-before-step effects and other simultaneous effects are outside this abstraction.

For positive integer D, nonnegative Q, and L_A,L_B ∈ {1,2,3}, [ShiftRig.exactRig](proof/ExactRig.lean#L145) proves that for **every allowed trace, the route is closed at every boundary t ≥ D** iff all five bits are on and

**D ≥ Q + L_A + L_B − 1.**

The upper direction uses retained service even after changes and arbitrary subsequent outages. At the lower boundary, give each cell up to one fewer advance than needed, then freeze both. The five separate necessity arguments exploit precisely the reset, stall and rerouting semantics above; this is not a necessity theorem for all possible architectures. The formula agrees with the heterogeneous version for n=2, k=1. The new result is a conditional design characterization and machine-checked construction. The counting argument uses elementary capacity and scheduling principles; no claim of historical priority is made.

## 3 · Exhaustive checks and independent falsification

* [Grid.lean](Grid.lean) produces the transition relation, constructive schedules, and the formally characterized verdicts. [sandbox.py](sandbox.py) independently implements the transition, level-set reachability for productive schedules and a finite graph search. The latter does not use the closed form to label cases.
* The 32 policies × 32 states × 72 input letters give 73,728 transitions; each includes nine threshold-pair results. Per scenario the search starts from boot, stores state, time capped at D and pre-deadline outage count; it tracks neither the identity of old workers nor unbounded history. The suffix is unrestricted. Breadth-first search checks every edge for a violating output before merging equal future states. A failure is returned at the shortest depth. A pass exhausts the reachable graph, not just D samples.
* 5,760 configurations = 32 masks × 9 threshold pairs × 20 (D,Q) pairs, D=1…7 and 0≤Q≤min(2,D). The 108 passes are a **design count**, not a safety probability. 67 failures cannot be observed at D itself. The separate 4,914 service checks use n=1…4, k=0…n, Lᵢ=1…3 and R=1…9. Every constructive escape is checked for feasibility. Different tests reuse the same mathematical objects; do not sum counts as independent samples.
* [Snapshot counterexample](proof/ExactRig.lean#L172): mask 20 with thresholds (1,1), D=1, Q=0 blocks at the deadline for every allowed prefix. A later freeze and a handoff can reopen it. [Other matched traces](evidence/traces.json) use mask 29 vs 31 under exactly the same power loss, link change and delayed approval. Upper-layer receipts are not proof about an actual endpoint.
* Missing physical bridge: externally justified timing units, no omitted paths during handover, measured progress/persistence under brownout and clock loss, no sub-tick pulse, trustworthy independent output measurement, power and common-cause analysis, scope of authority and fault envelope. This experiment uses a simulated omniscient endpoint to score the model. No physical equipment, model training, production interface, or live human-safety claim is involved.

