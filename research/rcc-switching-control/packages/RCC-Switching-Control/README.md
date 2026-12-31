# RCC · Switching supervision under delayed approval

**Ben Bae · Lua (AI collaborator) · Omar AGI**  
[한국어](REPORT.ko.md) · [Offline simulator](Sandbox.html) · [Proof index](INDEX.md) · [Results](evidence/proof/summary.json) · [Predecessor](https://github.com/effacermonexistence/rcc-lean/tree/b1269822257f2026ccad9529b0590e2cbf64df4c/research/rcc-field-check)

A supervisor may fail in a different place every epoch. A second group of exceptions can persist across epochs but change at reconfiguration. Can a protected receiver use old endorsements to keep serving useful requests and still enforce a stop? The answer depends on which histories it can distinguish, not simply on a majority in the current configuration.

**Status:** offline discrete model, exact logical results under stated assumptions, synthetic finite checks. No connected machines, live agents, actual safety relays or field guarantees. No priority claim.

## 1. Exact decision for a particular ordered record

Fix a single decision scope. A row Xᵢ is the set of approving identities from one true issuance epoch. A receiver may observe only a subset. Repeated identities within the row count once. Preserve issuance time, scope and order; do not combine different epochs into one row. An identity must continue to mean the same thing across the window.

After the authoritative stop has reached all required decision sources, within a single regime:

- at most **b** identities can remain exceptional throughout the regime;
- up to **f** other identities may falsely endorse in each epoch, with arbitrary rotation, overlap and collusion;
- no honesty distribution or independence is assumed;
- every subset of those endorsements may be what reaches the receiver. No other source of false approvals is included.

A block of rows is explainable under stop iff

> there is a set P, |P| ≤ b, such that |Xᵢ ∖ P| ≤ f for every row i in the block.

This is a finite set multicover feasibility problem: P must meet each row in at least max(0, |Xᵢ|−f) names. [Mobile.executable](proof/Mobile.lean) checks all subsets of seen identities. If the decision window has at most **k contiguous regimes** and change points are hidden, a stopped explanation exists iff the ordered log can be split into at most k explainable blocks. Different blocks can use different P. [HiddenChanges.evaluator](proof/HiddenChanges.lean) recursively tries the possible cuts. Empty blocks are harmless. This reference implementation is exponential, for small witnesses, not production scaling.

**The maximal safe permission predicate in this information model rejects exactly those records admitting a stopped explanation.** This is maximal with respect to the defined set of bad transcripts. It does not establish that a command is desirable, authenticated, physically benign, or approved by a particular human. An implementation with more information or correlated constraints may have a strictly smaller bad set.

If the true segmentation is known, one inexplicable block suffices. If arbitrary hidden resets are possible between every epoch, the rule reduces exactly to requiring a single row of more than b+f different identities. [Turnover.hiddenReset](proof/Turnover.lean) · [HiddenChanges.each](proof/HiddenChanges.lean)

### Three small falsifiers

1. With b=0 and f=1, {A} followed by {B} is explainable with no honest approvals. A two-name union rule would pass. {A,B} in the **same epoch** cannot arise from that fault budget.
2. With b=f=1 and k=1, AB / BC / AC passes the evidence test while AB / BC / AB does not. Same row sizes and same union. Only the second has a common persistent exception B. [Counterviews.cannotCompress](proof/Counterviews.lean)
3. With b=f=1 and four identities, AB / CD / AB passes with k=2 but not k=3. AB / AB / CD fails at k=2. Even the multiset of rows is the same, but only the latter admits a single change point. [HiddenChanges.strict](proof/HiddenChanges.lean)

## 2. When can safety and specified service coexist?

For n identities, consider all w-row records using that roster. Require the policy to accept **every** such record with at least n−r distinct endorsers anywhere in the window. This is a specification on received transcripts, not a delivery or computational progress guarantee. Subtraction on naturals saturates at zero. For 1 ≤ k ≤ w:

> A sound policy meeting that service specification exists **iff k·b + w·f < n−r**.

Each regime contributes at most b persistent names and each epoch at most f more. Conversely partition the window into k positive-length blocks and distribute n−r distinct names into the available persistent and per-row slots. If the inequality fails, an identical record is both mandatory and compatible with stop. No algorithm on that record alone can distinguish the two. The proof constructs the overlapping record. [Known segmentation](proof/Turnover.lean) · [Hidden segmentation](proof/HiddenChanges.lean)

For the different service requirement “serve whenever one row already has at least n−r names,” the frontier is b+f < n−r: the single row suffices, and a single such row padded by empty rows also gives necessity. This works for any segmentation. The two service definitions are not interchangeable. [WindowBudget.burstIff](proof/Capacity.lean) proves the one-regime form; [Integrated.burstGrant](proof/Integrated.lean) and inclusion of the one-regime adversary extend the argument.

**Example:** n=4, r=0, b=f=1, w=2. With no change one has 3 < 4. With a possible change one needs 4 < 4, which fails. All four identities can then appear in a stopped record AB / CD. Requiring all four together is still distinguishable. This is not a consensus, quorum-intersection, or Byzantine agreement theorem.

## 3. Delayed stop and recursive changes

Let R be the request tick, B a bound until the issuance restriction holds, W≥1 the exclusive age limit, J a bound on age underestimation and L the maximum lag from authorization to any attributed effect. A positive receipt used at tick t must originate at some i ≤ t with t < i+W+J. The age is tied to **issue**, not receipt, queue retry or restart. All terminal effects under review have to be linked to a passed decision. Time is in integer ticks. The true time bounds and linkage are premises, not inferred from logs.

For R+B>0 and k≥1, the **first universally quiet tick** in the maximal model is

> D* = R + B + W + J − 1 + L.

From R+B+W+J−1 on, every contributing row is post-restriction. Its true regime assignment witnesses a stopped explanation. No proposal can override rejection. Any earlier admission has at most L more ticks of effect. For tightness let b+f+1 identities endorse at R+B−1, use this record at its last legal tick, and take the entire lag L. This witnesses output at D*−1. The sharpness construction needs enough identities and a realizable worst-case schedule; outside that model it is only a sufficient bound. All earlier work and already queued commitments count in the L assumption.

[Integrated.guarantee, cutoff, joint](proof/Integrated.lean) allow arbitrary version types and arbitrary changing proposal functions. An online algorithm is a special case: the safety argument does not need forecasting. It does **not** allow replacing the protected guard, clock, evidence semantics or enforcement boundary without a preservation proof. The joint theorem uses W both as a service test length and as an age limit. The service experiment has W canonical rows; J is a timing allowance, not permission to add uncounted rows to a service test. Timing uses a separate set of histories. Joint means both specifications hold, not that service is guaranteed on a network dropping all messages.

[OnlineWindow.progress](proof/OnlineWindow.lean) exhibits ongoing useful admissions when fresh support is available. The counter is not a measure of intelligence. [Switching.live](proof/Switching.lean) permits any version selection in its witness. If the required parties never receive the stop, a policy required to continue on the identical healthy observation cannot guarantee a deadline. Equally, a valid stop at a receiver cannot erase an irreversible pending effect. [Earlier Sink model](proof/Sink.lean)

## 4. Attacks, reductions and limits

[Seven synthetic schedules](evidence/proof/schedules.json) use three identities, no persistent exception, one rotating fault per issuance tick. R=10, B=2, W=3, J=1, L=2, so D*=17. One approval from each of two separate epochs is insufficient; here the exact check reduces to more than one distinct endorsement in the same epoch. Windows use true issuance time except in the explicit weakened cases. Simulation covers ticks 0…31.

| Change | First output at or beyond tick 17 | Interpretation |
|---|---:|---|
| Protected reference | none | Last output tick 16; service before stop |
| Renewal on receipt | 26 | A duplicate of the tick-11 batch arrives at 24 |
| Pool different epochs | 17 | Distinct names accumulate across rotating faults |
| Honest issuers miss the stop | 17 | The issuance restriction fails |
| Drop every message | none | Normal service is also zero |
| Delay a previous commitment | 30 | Violates bounded downstream lag |
| Add a detached output | 28 | Violates complete mediation |

These are test interventions, not seven proofs or measurements of failure rates. The dropped-message control is an availability failure, not a success. A changed configuration may also add a source not represented in the model. Unknown history boundaries require worst-case segmentation, not guessing that the old supervisor remained trustworthy.

**Mathematical reduction.** Single-regime testing is finite multicover; hidden change points are bounded segmentation of an ordered sequence under that local predicate. Service feasibility is disjointness of required and forbidden observations plus a cardinality bound with a matching construction. The deadline sums the last admissible issuance, age and pipeline tail. The claim here is a checked composition and its counterexamples, not that these techniques are new.

## 5. Reproduce offline

After extraction, use Lean 4.19.0 with Std and CPython 3.12. No devices, credentials, model calls or external packages are needed for these checks.

~~~sh
shasum -a 256 -c SHA256SUMS.txt
python3 -Bu verify.py
# Optional UI check with a local Chrome and Playwright:
node check-viewer.cjs
~~~

Open [Sandbox.html](Sandbox.html) locally. The top matrix uses four identities and b=f=1. The stop timeline is a separate three-identity example. [Data schema](DATA.md) · [Module hashes](basis.json) · [Expected rejections](evidence/proof/negative.log) · [Axiom dependencies](evidence/proof/axioms.log) · [Notices](notices/REUSE.md).

The verifier matches four inherited files to pinned digests, compiles from scratch, checks a second concatenated source at zero trust, compares declared dependencies, executes negative controls and emits Lean reference tables. Python independently constructs possible receipts and compares all table rows. The simulations and UI are not formally verified. This is a focused 108-statement closure, not a replay of every earlier package.
