# RCC · When is a retry safe after a change of control?

**Ben Bae · Lua (AI collaborator) · Omar AGI**  
[한국어](REPORT.ko.md) · [Lean index](INDEX.md) · [Audit & replication](DATA.md) · [Interactive offline examples](Sandbox.html) · [Incoming research](https://github.com/effacermonexistence/rcc-lean/tree/121d11713973f1ef15080dd73ab992bd3a68f83e/research/rcc-cross-meaning)

**An approved command, a completed effect, and permission to try again are three different things.** Even an exact report that nothing has happened yet cannot tell a lost request from a delayed one. A blind retry repairs the first and duplicates the second. We give conditions for observation-based repair and a different design in which replay is harmless even if the sender never learns which attempt succeeded.

This is a conditional mathematical study in RCC (Recursive Collapse Constraint). It uses the approval and effect models in the linked research directly. The safety property below concerns explicitly modeled effects per ticket, not the content of a command or all behavior of a self-modifying system.

## 1 · The two-step failure

Suppose tickets A and B have been issued. The observer sees the bit “B was live if and only if A was paid on this transition.” Two authorized paths through the same lifted site have identical readings:

|Path|First payment|Remaining|Second payment|Remaining|Bits|
|---|---|---|---|---|---|
|I|neither|A, B|A|B|0, 1|
|II|B|A|neither|A|0, 1|

The first update safely retains both tickets. **Feeding that union back as the exact ledger** makes the second bit look like proof that A was paid. In path II, it is not. Keeping fewer possibilities can make the observer discard a real obligation.

[AmbiguousPrefix.counterexample](proof/AmbiguousPrefix.lean) uses the original lifted authority site and the legal reserve/emit steps, with a new synthetic payment rule and sensor. Evidence is total and the original authority premises still hold. Separation does not. This refutes a tempting extension of [Effect.least](proof/Effect.lean), not that theorem or its exact-prefix theorem.

## 2 · The sharp distinction: equality versus inclusion

For a reachable transition e let L(e) be the exact obligations before payment, including new issues. Write F(e) for its paid set, Q(e) = L(e) ∖ F(e) and O(e) for its possible readings. Compare only pairs sharing a reading r. Assume the actual transition is represented; missing evidence must be represented as a reading if it can occur.

**Exact input.** The prior result needs equality: an exact update at L exists iff L(e) = L(f) implies Q(e) = Q(f). The least one-step safe output is the union of Q(e) at exactly the given L and r.

**Upper-bound input.** A single-set reader instead receives D with just L(e) ⊆ D. Define

> U(D,r) = ⋃ { Q(e) : r ∈ O(e), L(e) ⊆ D }.

This is the smallest output among all readers required to cover every compatible event given any such upper bound. It is increasing in D. With known new issues the upper-bound guarantee composes on every finite replay prefix, even without separation. It need not clear a completed ticket promptly.

**Joint criterion** ([Envelope.joint](proof/Envelope.lean)). A reader that never drops a real debt on any upper-bound input **and** is exact whenever its input is exact exists iff

> L(e) ⊆ L(f) implies Q(e) ⊆ Q(f) for every pair sharing a reading.

*Proof.* Give the reader D = L(f). Robustness for e forces it to include Q(e); exactness for f forces it to equal Q(f). Conversely, the union above covers the real event, and inclusion ensures all candidates at D = L(f) contribute only elements of Q(f). The actual event supplies the other inclusion. This is a relational characterization, not an efficient enumeration algorithm.

The condition is **strictly stronger** than equality-based separation. Add a bit reporting whether B was paid to the example. With exact L, A and B are now decidable. But on the second transition path II has smaller L and still owes A; path I has larger L and owes only B. Both have the same enriched reading. No function of (D,r) can meet both requirements (`Envelope.strict`). A flag distinguishing exact from approximate inputs changes that interface.

**Full observation history.** Retain reachable pairs of actual state and debt, advancing only consistent pairs, and take the union for display. [Belief.least and readout](proof/Belief.lean) give minimal conservative retention at each history and exact recovery iff all surviving pairs agree on debt. `Envelope.historyBetter` exhibits an attainable reading where the one-set rule must retain a ticket but history rules it out. It uses a separate sensor that loses the step number. This is a comparison of information interfaces, not a claim that memory of every past state is necessary.

## 3 · The right bit for a blind retry

Let x range over full continuations compatible with a decision. N(x) is the eventual number of effects due to **old** attempts, including late commits. Choosing one extra execution adds exactly one effect without changing N. For every feasible reading r we require

> N(x) + retry(r) = 1, where retry(r) ∈ {0,1}.

[Repair.criterion](proof/Repair.lean) is an iff: N must be at most one on all represented pairs, and constant across the worlds sharing each reading. Subtract the same retry bit for necessity; for sufficiency retry when a compatible world needs it. The bit is unique on realized readings. With N ≤ 1, safety alone permits retry only when **all** compatible worlds require it. Repeating an ambiguous reading finitely many times cannot fix a pair for which that same repetition remains possible. No ability to observe the future is assumed: N is the specification, not an available oracle. General existence uses classical reasoning.

[EffectTransfer.joint](proof/EffectTransfer.lean) connects the settled single-unit case to `Effect.combined`. For each live ticket the completed unit and the decision to execute once more must be exclusive and exhaustive. With no unresolved attempts this is exactly tracking the remaining debt on the live set. Under inherited qualification and evidence, coverage plus separation is necessary and sufficient for the joint mandate, reading and repair specification. The original receipt twins defeat it. Outside this interface, a “not paid yet” bit is insufficient, and safe retention is not safe execution.

## 4 · Paying for partial evidence

Fix n distinct reporting identities, with at most a arbitrary reports in a success explanation and b in a failure explanation, besides losses described by h. A side label may depend **only** on that loss history, not the outcome. Labels may be ambiguous; require a permitted label for every admissible history. For every pair h,g sharing a possible label, count the identities that survive **both** histories. [Tagged.criterion and joint](proof/Tagged.lean) require and suffice for this count to exceed a+b, for the binary report model with both outcomes realizable at equal live input. If the count is too small, partition the survivors into two permitted error sets to construct a common panel. Otherwise a common honest reporter would have to say both things.

- With public loss positions the condition reduces to n > a+b+H. With no side label it becomes n > a+b+2H, for H the inherited effective loss budget.
- At H=1, n=a+b+2, **exactly n loss-only label values** are needed ([SidePrice.minimum](proof/SidePrice.lean)). Two different singleton losses cannot share a label. A label naming the lost position suffices; a history with no on-roster loss can borrow any position's label, so no extra value is necessary.
- At a=b=1 the original lifted site therefore needs five paths with hidden losses, or four paths with an additional four-valued trusted label (two fixed-width bits). This excludes protection and acquisition cost of the label. Four copies of one common-mode sensor need not implement four independent fault positions. [RecoveryLab.price](proof/RecoveryLab.lean)

**Further reduction (paper argument).** With a finite roster and all subsets of at most H lost positions admissible, color the loss sets. Put an edge, including possible loops, between sets whose union leaves ≤ a+b survivors. The minimum loss-only label alphabet is the chromatic number, with a loop meaning impossibility. A valid labeling induces a coloring by choosing one permitted label per set; a coloring gives a deterministic label. It suffices to color maximal loss sets because each smaller set can inherit a superset's color. At n=a+b+H+1, all distinct H-subsets conflict and none conflicts with itself, giving exactly binomial(n,H) values. This last general counting argument is not a Lean theorem here. The H=1 boundary is formalized; H=2 at n=5,6,7 gives 10,4,1 by exhaustive computation.

## 5 · Make duplicated requests harmless instead

[OneSink](proof/OneSink.lean) models one serialized effect boundary per immutable logical key. It tests only `spent` and `retired`. The historical count is ghost state, not a sensor. The **assumed atomic step** both executes and marks the key or does neither. Transfers preserve past effects, never reopen a retired key, and carry the mark of every still-live key. Under unchanged history and monotone retirement, preserving these marks is equivalent to preserving the invariant (`keepIff`). This is not a proof that independent replicas automatically serialize.

[EndToEnd.firstHit and eventual](proof/EndToEnd.lean) show a count ≤ 1 at all times and permanent count 1 iff a non-retired offer reaches the sink at least once. No fairness is smuggled in. `combined` adds the specific `Rotation.terminal` assumptions and a witness tying **each active offer** to an allowed emission for that key within Δ ticks. No effect changes from

> R + B + (w + skew) − 1 + policy lag + Δ

onward, with Lean natural arithmetic. This is an upper bound. The link is per offer, not a proof of one common physical trace. Alternatively a durable receiver fence suffices from the moment it holds (`fenced`). A producer stop alone does not fence queued work. Neither bound proves completion before the deadline.

[ReplayMemory.minimum](proof/ReplayMemory.lean): if all subsets of n unretired keys can already be spent and any one can arrive next with no other evidence, the exact reader needs **2ⁿ states**, achieved by n bits. A merged pair differs on a key whose next decision would have to be opposite. This excludes the space for identities and fencing. Restricted schedules, permanent retirements or external memory change that price.

## 6 · What to challenge

Two independently writable copies can spend the same key. Rolling back just the spent mark can duplicate an effect. Splitting the write in either order admits a duplicate or a miss. These are explicit counterexamples to removing design constraints, not failures of the conditional invariant. For measured local examples, the scope of all checks and the relationship to existing work, see [the audit](DATA.md).

To reproduce in an empty extraction, run `python3 -B verify.py` in this directory with Lean 4.19.0 and Python 3.12. The viewer is standalone and offline. No release, device, account, model or service is required.

Code and documentation: [reuse terms](notices/REUSE.md). This package's new study is distinct from the earlier paper cited in the inherited notices.
