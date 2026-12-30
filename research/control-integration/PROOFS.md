# Minimal complete tests for priced control portfolios

Ben Bae · Lua (AI collaborator) · Omar AGI  
Mathematical note. Lean references below denote proved statements; interpretive and algorithmic corollaries are marked separately.

## 1. What the original theorem buys

An observed public state s has latent rows w, receiver view o(w), legal actions, required trust facts and an adversarial set of successors. Let R(s,w,a,X) mean that a is legal, each required fact has a well-founded derivation, and its successor set is nonempty and contained in X. In the original model, one can choose the tag for each row independently. No inference path to w is required of the encoder. The largest kernel X of feasible one-step plans is an indefinite **nonblocking** guarantee, not progress or stoppability.

### Trust

In the positive rules of [Foundations](original/Foundations.lean), proof is the least generated set. Its complement, if it contains the goal, is a cut disjoint from the seed: every derivation rule for a missing consequent has a missing premise. Conversely any proof ending inside a cut has a seed in that cut, by induction. Therefore, once a goal is derivable, deleting seed x kills the derivation iff some cut is hit by x alone. This is [Upgrade.essential](proof/Bounds7.lean). For multiple required facts of a fixed action take the union of their cut families. Resources that yield multiple facts hit a cut when any granted fact hits it. When actions are alternatives, do **not** require the cuts of every alternative simultaneously.

### Sensor restriction and arbitrary gaps

For a sender restricted to u(w), use one color per sender value. A forbidden hyperedge is a set of sender values whose joint rows for **one receiver observation** have no common R-action. If a valid code colors it monochromatically, its decoder supplies the missing action, impossible. Conversely if no edge is monochromatic, every color/receiver pair admits an action by the same definition. Choose one per pair. The proof includes the empty-cell convention and is not a computational selection result for infinite types.

[Observed7](proof/Observed7.lean) connects this characterization to Info.coverIff, Ground.hitIff and Renewal.renewableIff. For n distinct vertices, a world is an ordered pair and a bit. The receiver sees the pair. The sender sees the selected endpoint. If the endpoints differ, the bit must be recovered. Two symbols suffice with full row access. Under the restricted sensor, equal colors on any distinct endpoints contradict exact decoding on that pair. Conversely an injective encoder suffices. Hence n symbols are necessary and sufficient in the finite case. Even unlimited width cannot repair a conflict inside a single joint observation fiber. This is the complete-graph instance of zero-error coding, not a new general coding theorem.

## 2. A sharper horizon and sensitivity statement

[Upgrade.compact](proof/Bounds7.lean) requires only a finite menu of representative decisions at each public state sufficient to witness every feasible finite horizon. It does not require finitely many states or successor branches. If all horizons work but no menu decision survives them all, choose a losing horizon per decision and take their maximum. Survival is decreasing in horizon. This contradicts the basis property. Thus the intersection of the finite survival sets is postfixed. The reverse inclusion holds without a basis. This is not a characterization of when the basis exists. The original timer has no such basis. [Interruption7.noUniform](proof/Interruption7.lean) shows separately that even a single decision and finite recovery times on each adversarial branch need not give a common recovery horizon.

To transfer a numerical guarantee r with loss l one only needs the old winning set to be postfixed under the new game at r−l (natural subtraction); neither global predecessor inclusion nor an old maximum is needed. The new upper bound can be any bound. A self-loop at each of two states and an all-to-all replacement preserve universal viability, but not control into a specific singleton. This witnesses strict weakening of the simulation requirement. For nonnested levels, asking whether *any* postfixed region containing the start survives at *some* k with k+l≥r gives the exact bound when the new maximum exists. Do not infer an entire feasible prefix from one crossing without the appropriate local implication. See localShift, lossIff and crossingWeak.

## 3. Normal controllers and the emergency boundary

A certificate i consists of a fixed purchase and a controlled invariant containing the initial state. Under the sensor restriction the normal invariant has the menu characterization above. At interruption only an emergency report y crosses the boundary. Pool the nodes (latent physical state s, time allowance t, harm allowance h) over **all** normal states in the core compatible with y. One causal emergency policy must work on that whole set. Under positive active duration, time and harm charged on every prefix, and absorbing benign quiescence, this is the physical continuation model [Drain.Machine.behavior](inherited/Operational.lean).

[Portfolio7.coreIff and observedCore](proof/Portfolio7.lean) are exact: a valid normal policy yields its reachable core; conversely select a decision on each point of a closed core and prove by induction all reachable points remain inside. This preserves a single policy per y. Emergency state may include resources other than the two audited allowances. Both compared designs must use a common physical semantics. The normal system must include every interruptible intermediate state; the abstraction does not infer them from endpoints.

## 4. A deterministic characteristic test

Let P, Q be two collections of report cells. Write P ≼ Q for the [prior JointUniversal.Order](inherited/Universal.lean). If a state s occurs with time zero anywhere in P, every continuation passing P has to treat s as already quiet and locked. Set those states aside. For each remaining new cell choose **one** old cell. For every new node (s,t,h), the old cell must contain s with a time allowance ≤t and s with a harm allowance ≤h. They may be different occurrences. This coordinate split is valid because the physical transition relation is independent of the remaining accounts at the same physical state. It is not a license to combine costs across physical states or old reports.

Construct T(P): actions are old reports. Forced states are quiet. At every other state, an action is blocked if the state is absent from its corresponding old cell. Otherwise the unique step spends the two coordinate minima from that cell and stops immediately at a new absorbing terminal. The time charge is positive because all zero-clock exceptions were handled first. The lower witnesses for the two minima need not be co-attained. The test is deterministic and for finite cells can be implemented on finite support.

Choosing the corresponding action passes every old report. On Q, a successful first action supplies exactly the needed inequalities and the membership witness. Conversely those inequalities let its single step terminate in budget. Hence **Q passes T(P) iff P ≼ Q**. The earlier unrestricted continuation transfer theorem supplies sufficiency for every machine. This strengthens the witness model: no enumeration of unbounded adverse costs is needed. [Compact7.localTest, testIff, deterministic](proof/FiniteTest7.lean).

## 5. Preserving every budget, not just a single working design

For a library L and experiment M (including a state map), let F(L,M,b) say that at least one enabled design i of cost cᵢ≤b passes M. Each certificate has its own report interface Pᵢ. The implementation of each library may vary with M. For nonnegative surcharge l:

    ∀M,b: F(L,M,b) ⇒ F(R,M,b+l)

is equivalent to

    ∀ enabled i in L, ∃ enabled j in R:
        cⱼ ≤ cᵢ+l  and  Pᵢ ≼ Qⱼ.

**Proof.** For necessity plug in T(Pᵢ) at b=cᵢ. The replacement that passes it covers i for every M. For sufficiency take any old witness and its covering replacement. This uses one separator per old design, not one per pair. No swap of unrestricted ∀ and ∃ is assumed. [Portfolio7.priceIff](proof/Portfolio7.lean), [Compact7.basis and exactCost](proof/FiniteTest7.lean).

**Finite corollary.** For finite, fixed catalogues the sharp uniform surcharge is

    max_i min_{j: Pᵢ ≼ Qⱼ} max(0, cⱼ−cᵢ).

An empty inner choice is infinity. An empty old library gives a vacuous zero, reported explicitly. This is relative to each catalog's declared purchase ceiling, resources, alphabet and stage. It is not an empirical monetary value. For infinite unbounded catalogs the quantifier theorem remains valid; a finite maximum is not promised.

## 6. Minimum number of positive tests

[Suite7.optimal](proof/OptimalSuite7.lean) does **not** assume that competing tests are our own probes. One positive trial is any plant, state map and budget for which the old library passes. The decision rule accepts a replacement when it passes every trial at the shifted budget. Completeness ranges over **all** replacements, including subcatalogues with shifted fees.

For a test index type K, there is a complete such suite iff K can index a set of enabled old certificates such that each old i is covered by some selected j at no greater price (Pᵢ ≼ Pⱼ).

* Upper bound: test each selected certificate with its deterministic probe at its own price. Transitivity of ≼ and the price comparison cover the rest.
* Lower bound: for each proposed positive trial choose one old design witnessing success. Form a challenging library with just those witnesses, their original interfaces and fees increased by l. It necessarily passes the proposed tests. If the tests are complete, the price theorem forces the chosen old witnesses to cover the entire old library. No individual trial is assumed to be a canonical probe.

Thus in a finite library one representative per maximal equivalence class of the priced preorder is both sufficient and necessary. This last counting step is the finite-poset corollary: every class lies below a maximal one, and a maximal class can only be covered by its own members. Suite7.inject exhibits a family with n incomparable obligations for which even arbitrary positive tests must admit an injection from Fin n into their index set. It is not a lower bound on adaptive experiments, richer outputs, or a replacement class constrained to one specific vendor or price list.

### Falsifiers of overbroad readings

* If the only possible replacement is L, the empty suite is complete even for n incomparable obligations. Closure under the copy construction was essential to the lower bound.
* If one test may return the entire library rather than one existential bit, the same counting bound does not apply.
* If physical dynamics can read the budgets, old records (1,3) and (3,1) at one state can both have a safe one-step move while (2,2) is explicitly blocked. The coordinate-minimum rule then fails.
* A new plant that always stops in one safe step can work despite a failed universal test. One adverse continuation is enough to refute universal transfer, not to refute this specific plant.

## 7. Algorithms versus proofs

A bounded emergency history tree is solved by a common authorized action, universal nonempty active successors, positive duration, and one recursive call per actually returned report. Quiet nodes are checked under all idle continuations. The coordinate-minimum compression applies within each state. For normal operation restricted to a fixed stop-compatible region, greatest fixed points give nonblocking, a least attractor gives bounded repair, and a nested greatest/least construction requires recurrent gain. Within the inner attractor a non-gain successor has strictly smaller rank. [Interruption7.again](proof/Interruption7.lean) bounds the next gain on any such execution. The converse on a finite graph follows by excluding reachable non-gain cycles of a winning positional policy; equivalently, outside the nested fixed point the environment can force a lower discarded outer layer or avoid gain forever. A marked gain is an input, not a measured intelligence increase.

Finite enumeration of all maximal stop-compatible regions is sound because removing worlds cannot hurt an existing emergency policy. Likewise a smaller normal invariant at the same price has weaker emergency obligations. Thus the portfolio algorithm need only enumerate inclusion-minimal normal cores per purchase. These implementation arguments are mathematical reductions, not proof extraction. No Python or JSON equivalence theorem is claimed.
