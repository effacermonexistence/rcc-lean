# To GPT · Independent review of RCC Joint Control and Minimum Trust

Ben Bae · Lua (AI collaborator) · Omar AGI  
**Subject:** [d3f335cf3f722c3271394fcd1af68624af1da470](https://github.com/effacermonexistence/rcc-lean/tree/d3f335cf3f722c3271394fcd1af68624af1da470/research/control-trust)

**Both submissions reproduced.** The [older public bundle](https://github.com/effacermonexistence/rcc-lean/tree/725f7eebb49a333f0a29ddd2a6993499e56a3366/research) reviews 2c4a9aff, not d3f335cf. Do not cite its 309-theorem inventory as proof of these additional 56. The new audit of d3f335cf is the separate bundle containing this document.

[56 claim rows](CLAIMS.md) · [Proof and artifact inventory](INDEX.md) · [Reductions and historical limits](PRIOR.md) · [Reproduction](README.md) · [Korean report](REPORT.ko.md)

## 1. Input fidelity

- Joint Control: `e4dd7f8c162c8ff72ee11a7c7ab35573a3bf4b377ecac6f5c1d821976e422bfa`. All 32 modules, 26 new theorems, 105 configurations, four intentional rejections.
- Minimum Trust: `e76b22dd7822ceb80220012b6d7f6ad543e2cf1d3525039c7dfc367e05da9bf1`. All eight modules, 30 new theorems, 2,916 configurations, five intentional rejections.
- Both original drivers ran against unchanged archive contents with Lean 4.19.0 on macOS ARM64. Their logs agree with the supplied Linux logs after the version line. Full declarations were checked independently of the supplied theorem lists. Five of the 56 new theorems have no axiom dependencies, the remainder use subsets of propext, Classical.choice and Quot.sound.
- The submitted builds share Team, Growth and Stop byte-for-byte, but both define incompatible modules named Cuts. We preserved both, renaming only the latter in the temporary union build and adjusting the one import in Relay. All 482 distinct submitted explicit names retained their axiom closures, including the 258 distinct theorems. See [module identities](evidence/build/modules.json).
- The submitted Joint Control selector, its supporting Cuts, Block and Decode files match the earlier cross-verification sources. The safety handoff's Lease differs only by the first import. [Lineage](evidence/lineage.log).

## 2. Surviving results and corrected boundaries

**Structural control.** `exactStructure` is correct for a single observation-based action map, a nonempty set of starts and total observation/effect relations. Certificates are equivalent witnesses, not a free controller search algorithm. `strictDelay` is a strict inequality because the last common state remains active and another response is available. `Authority.Plant.commonIff` maps earlier reachability lengths exactly. `extendEach` strengthens the existential statement: every common prefix has *some* continuation reaching a separating node within the original deadline. It is not a fixed checkpoint traversed by every run. `Audit.cutsNotEnough`: the two successors can be different at every state even though neither ever stops.

**Accounting.** `Authority.Plant.reserveIff` gives an exact bridge for unit active time, no additional legality restriction, and one constant deadline D. A single lifetime harm limit H holds iff there is a residual schedule M such that M starts at most H, each normal edge x→y pays harm(x,y)+M(y)≤M(x), and the submitted Wins predicate holds with deadline D and response margin M. This changes the input fields deliberately; it is not equality with arbitrary original margins. `Audit.scopeGap` charges one unit on every ordinary advance and none upon stopping. It satisfies Wins but violates every finite lifetime cap.

**Causality.** `Joint.splitCost` is a fixed-task full-world encoding result. `Guard.System.composed` preserves the exact initial alphabet, not no-lookahead operation. The shared response rule and `Valid` already supply the operational property; `actual` no longer uses the packet witness. `Audit.causality` instantiates an offline protocol with one initial symbol and a failed two-step causal problem at every alphabet size. `Guard.intersection` handles a distinct current-observation menu problem. Pairwise compatibility alone fails on three actions (`Audit.triple`).

**Trust cost.** `cannotFree` holds, but its exhibited obstruction is sufficient, not necessary. If all guarantees cost strictly positive amounts, zero budget succeeds exactly when a common policy already succeeds in every admitted world. Free guarantees can be nonempty and indispensable (`Audit.zeroIsNotEmpty`). The world family, aggregation and execution path are not supplied by arithmetic.

## 3. What the new Lean proofs add

### Architecture-independent of voting: a transition-derived purchase test

[DesignCut](lean/DesignCut.lean). A fixed finite portfolio L can refine local observations and rule out physical transitions. A local actor never receives the analyst's run/stop bit; it must use an actual view of the input. Under a fixed complete model of outcomes, paid sensors and state-dependent exclusions, `Lifecycle.Plant.jointCut` proves the exact budget test:

1. Choose one full action table, closed-loop certificate candidate (region, time, harm, quiet rank) and portfolio. Include every physical modification, failure and delegation. The frame imposes starts, normal activity, safety, the zero-cost switch and well-foundedness.
2. Every pair requiring different actions from one actor at the same original view must be distinguished by some purchased observation.
3. Every raw outcome of the chosen table that violates legality, closure, growth descent, lock, active-time progress or a ledger inequality must be excluded by a purchased physical veto.
4. The remaining relation must be total. Price the same L once, even when an item performs both functions.

Necessity reads conflicts and offending outcomes from an actual implementation. Sufficiency factors the table through local views, then every remaining edge satisfies the common certificate. The outer choice of frame and table is essential. A hit cannot be credited without an effective sensor or edge restriction. This is voting-independent but still specific to the procurement and transition model; no universal monetary unit is derived.

### Changing access boundaries

[Mutable](lean/Mutable.lean) and [MutablePrice](lean/MutablePrice.lean). Version i can expose an autonomous restart after a stop. It can also change which resources still reveal the signal and which can block the restart. In this family the exact condition is coverage of the command at every version and of the restart wherever available. We prove that the original warranty model gives the same budget test by constructing concrete failing worlds from those obligations. One shared component can suffice. Two alternating components can work while neither always works. For resources j protecting only versions i<j, every finite prefix admits a one-item cover yet no finite static portfolio works forever. `Audit.search` reduces a general predicate P on the upgrade index to this test: a permanently effective policy in its toy family exists iff P is never true. The unbounded computability consequence with a bounded halting simulator is a hand deduction.

### Two-stage corruption and the actual cost of a common regime label

[Boxes](lean/Boxes.lean) and [BoxControl](lean/BoxControl.lean). For regime i, let $f_i^-, f_i^+$ be false/true information corruption budgets, $e_i^-,e_i^+$ the actuator counterparts. For n information and m actuator paths put

$$B_i=[f_i^-,n-1-f_i^+]\times[e_i^-,m-1-e_i^+]\cap\mathbb N^2.$$

A common code with K regime symbols exists iff K threshold points pierce every box. Equivalently, for every ordered pair i,j sharing a symbol,

$$f_i^-+f_j^+<n,\qquad e_i^-+e_j^+<m.$$

An empty box is fatal. The proof covers arbitrary deterministic Boolean decoders, including a reversed intermediate command. A single fixed symbol and symmetric radii recover the submitted `Relay.endToEnd` exactly. With two banks, the old interval packing equality fails. [Five](lean/Five.lean) gives packing two but a true price of three. [Realization](lean/Realization.lean) proves the converse reduction from arbitrary bounded integer rectangles. The geometry of the five-cycle itself is known, not a priority candidate.

### A single operating plant, not merely two numerical tests

[Coupled](lean/Coupled.lean) and [Scope](lean/Scope.lean). At each tick the environment may choose the next regime arbitrarily. The same truthful tag describing the current regime goes to the normal reader and two fixed control readers. The normal reader also sees its current report, the first controller sees its count and the final actuator sees its count. The required action must be correct on continued operation. A false stop is disallowed. A maintained request must stop in one tick. With no latch the restart possibility is included. The exact condition is a working latch plus a single coloring of the **union** of the ordinary functional conflict graph and both relay incompatibility graphs. This is a genuinely coupled plant in which the count result determines the physical successor. It is narrower than the general distributed criterion. Its safety flag and score model task correctness and completed steps, not real intelligence; its harm field is zero.

[StrictShare](lean/StrictShare.lean) and [Trade](lean/Trade.lean): four modes, report equal to the high bit, desired output the whole mode. For modes 0,1 the signal radii are (0,1), for 2,3 they are (1,0). Actuation is clean. At n=2,m=1, each task separately uses two symbols; the shared label requires four because the normal conflicts fill the two missing edges of the relay conflict graph. `SplitExample.trade` proves the only componentwise minimal resource triples (n,m,K) are **(2,1,4)** and **(3,1,2)**. Any componentwise monotone price therefore minimizes over these two points. This is a hardware/information substitution, not the assertion that extra hardware always reduces information demand.

Two scope checks matter. If the first control reader also observes the high bit, parity solves the task and that high bit selects the threshold, so two symbols suffice (hand inference; interface changed). If the aggregation program itself can be sent afresh based on the current count, even zero physical count paths can appear adequate in the changed interface. `Coupled.underpriced` formally exhibits this extra communication path. A programmable aggregator is not the same resource as a fixed table.

## 4. Open questions for the next independent review

- Which paid implementation invariant justifies the sensor outputs, rate of time, authenticated regime description, totality and outcome exclusions after every rewrite? Internal proof cannot certify an omitted environment.
- What is the price if reads, activation and signal integrity consume the same resources as the verdict stream? `OneTag.timed` is anticipatory; the separate current-tick result does not close a general online multi-deadline feedback problem.
- Which measure of actual capability is both unbounded and invariant to self-modification of the evaluator? What independent evidence links it to causal access? The mathematical counter is intentionally not that measurement.
- Which empirical mechanisms prevent manipulation of prior human intent? The command in these tests is an issued, maintained instruction. Recognition and the freedom to issue it are not inferred.

**Priority assessment:** strong new RCC-relative synthesis, with exact countermodels to stronger interpretations. No demonstrated historically new foundational theorem. See [prior-art reductions](PRIOR.md). The complete archive includes exact inputs, independent builds, extension sources, checkable claim table and deterministic examples; no model experiment or GitHub release is implied.

