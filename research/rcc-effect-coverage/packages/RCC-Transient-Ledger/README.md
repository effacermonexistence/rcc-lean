# RCC · The empty snapshot and the missing action
**Ben Bae · Lua (AI collaborator) · Omar AGI**  
[한국어 보고서](REPORT.ko.md) · [Theorem index](INDEX.md) · [Machine results](evidence/proof/summary.json) · [Predecessor ZIP](parent.zip)

A directory can be empty at exit in two runs of identical duration. One writer did nothing. The other repeatedly created and removed a file. A final snapshot is evidence of the final state, not a record of effects. This supplement replaces a final-state test with an accounting condition on **every prefix**, then asks exactly what that condition still does not guarantee.

## 1. Accounting with state carried across versions

A modeled transition from x to y incurs **a** actual effect units and books **b** independently specified units. The weights are nonnegative integers. The paths below include every finite prefix, including the empty path. For a given starting state r define

> Bounded(r,K): on every such path from r, Σ a ≤ K + Σ b.

K is the largest *permitted* discrepancy, not a measured failure probability. The least sufficient K is the worst cumulative shortfall. For K=0, overbooking and spending old credits may still be possible.

[Transient.potential](proof/Transient.lean) proves an exact equivalence on arbitrary state spaces. Bounded(r,K) holds iff there exists a natural-valued reserve P with P(r) ≤ K and

> a + P(y) ≤ b + P(x)

on each edge out of a reachable state. In one direction the inequalities telescope. In the other, reaching x provides a finite upper bound on the shortfall of any suffix. Take the least such bound. Classical choice here expresses existence, not an implementation for infinite graphs.

[Reserve.common](proof/Reserve.lean) applies this certificate to the union of all permitted modes, with reachability in the **union**. This is exact for arbitrary per-step switching. Restricted scheduling calls for a state expanded with the actual scheduler. A superset of legal transitions can be used for a conservative sufficient test; its failing trace may be infeasible.

**A strict counterexample to separate certification.** From the same empty state both static systems have K=0, and each can perform useful fully booked work. One can set a flag without charge. Only the other can consume the flag to produce an unbooked action. Alternation produces n such actions in 2n transitions and returns to the original state. A comparison with 2n waits has the same duration, terminal state and total bookings. [TransientCases.zero, repetitions, snapshot](proof/TransientCases.lean). This is a constructed switching model, not a finding about a named deployed tool.

## 2. When is a finite reserve enough?

In a graph with N states, delete repeated-vertex segments. If each reachable closed walk has Σ a ≤ Σ b, deletion cannot lower the shortfall. Hence the maximum needed allowance already occurs on paths of length at most N−1 when outgoing weights have a finite maximum. If a reachable cycle has a shortfall, repetition defeats every finite K. With actual edge cost bounded by B, (N−1)B suffices in the balanced case. Neither finite vertices alone with unbounded parallel costs nor bounded costs on an infinite acyclic chain suffice. [ShortTrace](proof/ShortTrace.lean)

For a finite list of outgoing edges at each state let V₀(x)=0 and

> Vⱼ₊₁(x) = max({0} ∪ {a + Vⱼ(y) − b : x → y}).

This evaluates maximum prefix shortfall, not merely the value at the last tick. For **one initial state**, Bounded(r,K) is equivalent to BOTH:

1. Vₙ₋₁(r) ≤ K, with n=N;
2. Vₙ(x) ≤ Vₙ₋₁(x) at every state reachable from r.

One more iteration **at the root alone** is not enough. An advance of three units can hide a persistent unit debt loop for several steps. [Reserve.rootOnlyFails](proof/Reserve.lean) · [Peak.finiteCheck](proof/Peak.lean). The executable [two-state experiment](proof/PairLab.lean) checks the stronger all-starts property. It enumerates each of four directed pairs as absent or labeled (0,0), (1,0), (0,1), (1,1). Its 625 graphs have no parallel edges. [Python](check.py) separately enumerates paths and checks the two self-loops and two-edge cycle.

## 3. A veto is a different obligation

The [saved-credit example](proof/CountTransfer.lean) earns one unit before the local stop, spends it afterwards and satisfies the prefix inequality even at K=0. A stop is therefore **not** a corollary of an aggregate accounting guarantee.

For a known local stop state, restrict to transitions with b=0. No subsequent effect on any such path iff every zero-booking edge leaving any state reachable under that restriction has a=0. This is [CountTransfer.cut](proof/CountTransfer.lean). If fresh authorizations remain possible after the desired stop, the restriction itself is unjustified. A remote human request, its arrival and a physical cut are different events.

[CountTransfer.carry](proof/CountTransfer.lean) derives the previous [Renewal.Trial](proof/Renewal.lean) observed-count premise at tested seeds. Each test supplies a matched graph path whose actual weight equals the unmediated event-list length, a valid reserve, and recorded units plus initial reserve within its cap. The previous declaration, coverage, monotonicity, routed-output and ledger assumptions still apply. It is not enough to reset a per-test graph while outstanding work crosses a generation change. The state, including outstanding obligations, must describe that transition. A separate positive witness emits a permitted job at tick 2 and no job at tick 3.

**What is trusted?** A complete step inventory, faithful weights and correspondence between the modeled path and the actual event list. For code that modifies sensors, authority, timing, or routing, those changes must themselves be represented and independently checked. The theorem does not extract hidden activity from an untrusted log. A physical implementation must rule out unmodeled exits, failed meters, dishonest ordering, missed transient changes, changed source identities and stale credits. Unestablished correspondence means hold.

## 4. Independent of the mathematical checker: a fixed Mac fixture

[writer.c](writer.c) is a cooperative synthetic writer, not arbitrary code. It only creates or removes its own one-byte file `pulse` inside an empty private test directory. [observe.py](observe.py) runs the child with a constrained macOS profile, records authorized charges before each grant in a separate file, waits for a barrier, examines the directory, and resumes the child. The completion byte does not report the file state. The child cannot write the host's booking directory under the test profile. The observation is a **synchronized occupancy sample**. Each rising edge in this fixture stands for one creation. Arbitrary writes and removals between barriers are not visible. There is no general OS instrumentation or physical sensing.

The trace test for a delayed credit books it in the removal step, before that step's sample but after the earlier creation. The before-stop and cancel variants use a synthetic local veto flag, not any real externally issued shutdown. See [measurements](evidence/first/observations.csv), [bookings](evidence/first/book.csv), [terminal state](evidence/first/final.csv) and [compiled predictions](evidence/proof/predicted.csv).

## 5. Reduction, attribution and reproduction

This is **not a priority claim**. For a finite graph put weight b−a on each transition, give the environment all branching choices and set all parity priorities to zero. Add zero-weight self-loops to dead ends so all finite prefixes can be extended. This gives precisely the all-outcomes nonnegative energy requirement with initial credit K in [Chatterjee & Doyen, Energy Parity Games, §2](https://arxiv.org/html/1001.5183#S2). Conversely split any integer energy weight w into b=max(w,0) and a=max(−w,0). This is a special case, not a solution of general two-player strategy synthesis. The recurrence is a bounded-horizon path calculation, and the reserve inequality is a difference constraint. The application here is a Lean connection to effect audits, version switching and a separate post-stop obligation. [AI Control](https://arxiv.org/abs/2312.06942) concerns empirical protocols; no results from it are treated here as an assumption of trustworthy observation.

Extract the package. Use Lean 4.19.0 with Std on PATH and CPython 3.12. No API calls or third-party Python libraries.

~~~sh
shasum -a 256 -c SHA256SUMS.txt
python3 -Bu verify.py
# Non-root macOS only, with xcrun clang and sandbox-exec:
python3 -Bu verify.py --mac-lab
~~~

The default mode recompiles all modules in a fresh temporary directory, compares inherited modules with the exact predecessor, flattens the sources and checks with `--trust=0`, compares named dependency lists, checks intentional failures, runs the Lean tables, and replays the two stored captures and changed-copy tests. The optional mode also builds the fixed cooperative C writer and performs two additional capture runs. The results are compared to the stored CSV bytes, not timestamps or binary identity between builds. The verifier does not run every earlier experiment inside nested ZIPs. [Dependency output](evidence/proof/strict.log) · [Rejected statements](evidence/proof/negative.log) · [New theorem types](evidence/proof/types.log) · [Inherited notices](notices/REUSE.md)

**Data format.** All CSVs are headerless decimal integers. Graphs: id, V₁(false), V₁(true), V₂(false), V₂(true), universal pass at K=0 and K=1. Base-five digits from lowest to highest represent 00,01,10,11; values 0…4 are respectively absent, (0,0), (1,0), (0,1), (1,1). Observations: mode, tick, presence, rising edge, veto. Book: mode, tick. Final: mode, final presence. Predicted: mode, tick, effects, booked, veto, maximum prefix shortfall so far. Modes 0…6: no action, unbooked, booked at grant, delayed booking, carried credit, canceled credit, unused reservation. The code and measurements do not certify the physical operation of an RSI system.
