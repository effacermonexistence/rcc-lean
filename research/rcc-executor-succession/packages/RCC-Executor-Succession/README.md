# RCC · Can the last executor change?

**Ben Bae · Lua (AI collaborator) · Omar AGI**  
[한국어 보고서](REPORT.ko.md) · [Interactive sandbox](Sandbox.html) · [Proof index](INDEX.md) · [Data & falsification](DATA.md) · [Prior study](https://github.com/effacermonexistence/rcc-lean/tree/537e1dbb3026d08ac5f810abaf153603fa05131a/research/rcc-switching-control)

**Yes, within a specified behavioral contract.** The final writer, state encoding and successor-selection rule need not be permanent. Permission to replace them with an arbitrary physical output relation is a different proposition. A reachable edge emitting a spent or nonexistent obligation defeats that proposition. There is no proof that a mutable system can guarantee its own compliance by assertion.

## 1. One scope and its future words

A state has an observable latched stop bit and one slot per immutable ticket: free, spent or irrevocably pending with d additional clock ticks available. A ticket identifies one action, not the number of attempts to perform it. The commands in [Terminal.lean](proof/Terminal.lean) are:

- Status may report exactly the stop bit. Veto is idempotent and irreversible in this scope. Neither commits nor withdraws work.
- A free ticket may be reserved only while open. Its natural-valued deadline is relative to the present tick. An external authorization check is added separately in §4.
- An emission consumes a pending ticket. A tick reduces all remaining times by one. It is illegal to tick past a due ticket. A deadline of zero requires resolution before the next tick, not retroactive cancellation.
- Quiet acknowledgement requires stop and an empty pending set. There is no hidden reset.

Write L(s) for every finite legal word from state s. If a single writer is being replaced and the old writer is fenced, a conservative handoff s→t requires L(t) ⊆ L(s). It may sacrifice service. Exact preservation requires equality. This is a statement about **all** continuations of the advertised target state, not just the traces its current implementation elects to use.

## 2. Sharp transfer test

[Futures.exact](proof/Futures.lean) gives the following iff for a finite set of tickets:

1. The stop bits agree.
2. A ticket usable for a new reservation in t was usable in s.
3. Pending ticket identities agree exactly.
4. Each pending ticket's remaining time in t is no longer than in s.

Sufficiency is by stepwise simulation. Necessity is operational: distinguish the flags by a status word; test each new right by reserving it; expose invented debt by emitting it. To expose omitted debt, drain the successor's other obligations, veto and request quiet. To expose an extension, drain other pending tickets and advance the clock. This last construction avoids masking a deadline behind another urgent ticket. [TransferCheck](proof/TransferCheck.lean) proves the executable Boolean version.

[Pause.exact](proof/Pause.lean) prices time spent changing versions. If r external ticks pass without executing a ticket, each pending deadline must first cover r. Compare the successor with the **aged** predecessor. In particular r + d′ ≤ d. This condition composes by adding pause durations. Overlapping operation, actions during migration and time that the monitor cannot bound must not be modeled as a silent zero-time handoff.

## 3. What must the successor remember?

For n labeled tickets and pending margins in 0…H, the minimum number of possible one-message handoff symbols is:

| Requirement | Exact alphabet size | n=3, H=2 |
|---|---:|---:|
| Preserve the entire future language | (H+3)ⁿ + (H+2)ⁿ | 189 |
| Decode to some conservative ledger | 2ⁿ + 2ⁿ | 16 |

The second row sacrifices **all** unused rights and sets pending margins to zero in its constructive witness. It is not the memory needed to maintain full service. The first row costs 8 fixed-width bits in the example, the second 4. Neither includes authentication, identity provisioning, clock calibration, executable code or transport overhead.

**Proof.** While open, each slot's H+3 states can be distinguished. After permanent stop, free and spent have identical futures, leaving H+2 states. [WordBudget.minimum](proof/WordBudget.lean) constructs the rank/unrank map and proves the lower bound by injection. There is no second information source. The bound is over the whole declared state family at transfer time; future reservations can use arbitrary natural deadlines. For conservative restoration, [Merge.iffCommon](proof/Merge.lean) shows that two possible old states have a common safe successor iff their stop flags and pending identities match. Their greatest common ledger retains the intersection of usable rights and the minimum margin per pending identity. [Conservative.minimum](proof/Conservative.lean) derives the second row. A system allowed simply to deadlock and never offer the ledger operations has a different contract.

## 4. Replacing the final executor, not just the proposal function

[Succession.substitution](proof/Succession.lean) treats an entire implementation as part of a state of arbitrary type X. A projection decodes only the relevant ledger. Edges can change X itself in its encoded representation, including its program and its rule for the next successor. An edge either has no observable action, or has one action which must be legal at the old state. Other physical actions must be represented by their own edges. For a finite ticket universe the local test against the projected state **after** that action is equivalent to safe substitution along all finite paths with every legal continuation appended. The class quantifies over all represented edges, not only the observed branch.

This replaces reliance on one permanent binary by an obligation on the actual transition relation. It does not replace that obligation with a self-report. The stronger equivalence is not necessary for a particular execution that never exercises the unsafe rights: see the deadlocked and unrestricted countermodels. The forward safety result works even for infinite ticket sets. The finite necessity proof uses exhaustion of the other pending obligations.

**Connection to the earlier stop theorem.** [TimedSwap.rawStop](proof/TimedSwap.lean) starts from raw reachable edges. For every actual reservation independently require a ticket-specific admissible evidence history under the previous switching-fault model, and an initial margin at most L. No particular executable approval algorithm is imposed. By induction, every pending item at t has an earlier authorization at j with t + remaining ≤ j + L. Thus **per-emission attribution is derived**, not an extra premise at delivery. Under the inherited conditions, with stop at R, issuer response bound B, exclusive evidence lifetime W and clock age under-read J, there is no modeled emission at any reached tick

> t ≥ R + B + W + J − 1 + L.

The earlier sharpness theorem is not a proof of necessity for every new restricted implementation. The new result is an upper guarantee. It requires trusted scope and time, correct issuer assumptions, initial provenance, semantic edge compliance and complete terminal coverage. Real clock steps must actually appear in the trace. A stalled clock or permanent deadlock does not prove timely completion. Irreversible work may still run after the veto and **before** the deadline.

[Perpetual](proof/Perpetual.lean) supplies a non-vacuous witness: each cycle reserves a new identity, installs a changed encoding, shortens slack, emits and advances. Every natural cycle is reachable. The example permits stop at cycle boundaries. Neither arbitrary-stop responsiveness of that witness nor actual AI capability growth follows from its counter.

## 5. Why an exact copy can fail

[Overlap.exact](proof/Overlap.lean) asks a separate question. If two independent writers can each choose any legal local continuation, they cannot both emit the same ticket iff their sets of possibly executable tickets are disjoint. If t is a conservative single-writer handoff from s, every executable right of t remains executable by s. Consequently simultaneous independent operation is free of duplicate possibilities **iff t can emit nothing at all**. This result does not apply to writers coupled by an actual atomic shared consumption mechanism. Fencing, exclusive partitioning and shared serialization are separate design choices requiring their own evidence.

## 6. Reproduction and scope

After extraction use Lean 4.19.0 + Std and CPython 3.12. No external equipment, API, model or network needed.

~~~sh
shasum -a 256 -c SHA256SUMS.txt
python3 -Bu verify.py
# Optional UI test using a local Chrome + Playwright
node check-viewer.cjs
~~~

Open [Sandbox.html](Sandbox.html) offline. It covers 1,024 ordered handoffs with two tickets and H=1. The [full grid](evidence/proof/pairs.csv) contains 85,860 ordered pairs in 12 finite systems. The [shortest rejected continuations](evidence/proof/rejected.csv) are generated by independent automaton search; they are not generated by the Boolean transfer formula.

The replay verifies inherited hashes, builds each module and a second combined unit at zero trust, compares all indexed axiom dependencies, requires 44 intended negative rejections, regenerates the tables and compares bytes. [Compiler log](evidence/build.log) · [Axioms](evidence/proof/axioms.log) · [New theorem signatures](evidence/proof/types.log) · [Parent pins](basis.json) · [Inherited notices](notices/REUSE.md).

**Mathematical positioning.** Finite-word inclusion is deterministic partial-automaton simulation. The memory bound uses distinguishable continuation classes and mixed-radix encoding. Common restoration is a greatest lower bound, and the deadline proof is a conserved resource invariant. These reductions preclude treating the methods as new. The contribution here is the explicit calculation, interface and checked connection for these particular obligations. No literature priority, physical installation safety or unrestricted RSI claim is made.
