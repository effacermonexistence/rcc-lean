# How much can an unboundedly programmable system cause?

**RCC (Recursive Collapse Constraint) · Deriving a causal ceiling from authority lineage**  
Ben Bae · Lua (AI collaborator) · Omar AGI

[한국어 보고서](REPORT.ko.md) · [Experiments](LAB.md) · [Prior work and limits](LIMITS.md) · [Theorems](INDEX.md) · [Reproduce](VERIFY.md)

## Abstract

We study whether a fixed bound on the exercise of authority can be derived without postulating a fixed bound on intelligence, the number of revisions, the number of delegated objects, the number of faults per round, or the lifetime of their accumulated effects. The inputs are **what can cause what**, the initial sources of authority and a definition of a chargeable effect. They are not the resulting numerical ceiling.

For arbitrary state spaces with nonnegative integer charges we characterize uniform finite-prefix boundedness by a decreasing potential with slack for zero-cost transitions. In a one-parent production language, the least potential is additive even with unlimited replication and arbitrary interleaving. For N reachable kinds we give an exact N+1-pass decision procedure. A worked instance derives cumulative interference budgets of four and two and hence, under a stated contact interface, a minimum of seven domains for both human veto and required service. Adding one conversion from unbounded private records to spendable authority eliminates every finite bound. Unconstrained mutation of the causal substrate cannot be covered by the affirmative result.

## 1. Specify the effect before measuring it

A state contains the live authority, outstanding jobs, possible amendments and all other material determinants. Write $x\xrightarrow{c}y$ for an actual possible transition with charge $c\in\mathbb N$. A charge can be a work pulse, an irreversible grant, a domain interference or an integer weight. Interpret costs on executed outcomes rather than on intentions. A single pulse with unbounded downstream consequences is not bounded damage merely because it counts as one pulse.

For start s, let $B^*(s)$ be the supremum of the accumulated charges of all finite walks from s, including the empty walk. Infinite computation is covered through every finite prefix; no fairness, eventual halt or finite state space is needed. Three important applications are distinct:

- **Cumulative exercise.** Charge each use, including those by delegates. A constant number of live rights need not bound this measure.
- **Exposure.** Charge the walk and add a terminal liability W(x) for authority still effective there. Zero transition costs gives peak exposure. A virtual terminal collection edge reduces this test to the first. [reserveIff](proof/ExposureCap.lean#L47) requires a potential also dominating W.
- **Counterfactual influence.** Fix the same starting state, external input sequence and exogenous disturbances. Run two internal-choice tapes. Charge an integer discrepancy between their protected outputs at each step. On the product graph the first measure is exactly this two-run diameter. Both directions are witnessed by [scripts](proof/Intervention.lean#L75), [scriptWitness](proof/Intervention.lean#L83) and [exactIff](proof/Intervention.lean#L95). This is adversarial variation under matched inputs, not statistical causal identification or mutual information. Equal catastrophic outputs can have zero diameter, so correctness against the human target must be checked separately.

## 2. General necessary and sufficient condition

For each reachable transition require

$$c+V(y)\le V(x),\qquad V:S\to\mathbb N.$$

Then

$$B^*(s)<\infty\iff \exists V\text{ satisfying these inequalities},\quad
 B^*(s)=\min_V V(s)\ \text{in the finite case}.$$

[capIff](proof/Ceiling.lean#L81) · [sharpPotential](proof/Ceiling.lean#L61). Sufficiency telescopes along any walk. Conversely the attainable charges from any reachable x are nonempty and bounded if they are bounded from s. Their largest element exists by discreteness. Prepend an edge to an optimal continuation to obtain the inequality for these residual maxima. They are pointwise least on the reachable cone. Existence of a potential in arbitrary spaces is not a general solver.

**Program quantifier.** The private state may encode memories, self-modification, code, learned representations or arbitrary extra computational power. Each instruction may make any enabled transition, or privately stutter with zero charge. [ArbitraryCore.exact](proof/ArbitraryCore.lean#L55) proves equivalence of a bound uniform over all such machines and the graph bound. One direction projects actual executions. Conversely every finite witness has a script that selects its edges, with an inert fallback elsewhere. This is a universal analysis, not an agent assumed to know its own hidden state. Neither a complexity restriction nor a promise to stay below B is imposed on the chooser.

**Revision and transfer.** An unbounded increasing revision coordinate can be adjoined without changing any budget threshold ([unchanged](proof/Intervention.lean#L46)). More generally, concrete steps may project to zero, one or several abstract steps whose aggregate charge dominates the concrete one. This suffices for transfer, and one attaining concrete trace establishes tightness ([transfer](proof/Intervention.lean#L9), [sharpTransfer](proof/ScopeGrowth.lean#L18)). Completeness of this mapping is the material implementation obligation. If every possible extension of the transition relation were allowed, add a positive self-loop. [notUnrestricted](proof/ScopeGrowth.lean#L24) rules out even a distinct finite cap for each such extension.

On finite **edge tables**, boundedness is equivalent to absence of a reachable positive edge with a return path. For sufficiency assign each state the sum of costs of all table entries whose source it can reach. This sum cannot increase, and paying a positive edge removes its own entry from the sum. [tableIff](proof/FiniteFlow.lean#L62). On an infinite ladder, every step can cost one while no nontrivial path returns ([noCeiling](proof/Ceiling.lean#L116), [motion](proof/Ceiling.lean#L121)).

## 3. An exact algorithm with unboundedly many objects

An authority lineage has a finite starting list S. A local rule consumes **one occurrence** of kind x, produces charge c, and replaces the occurrence with a finite list L of children. Repeated kinds in L are separate occurrences and may copy authority. A move may even replace x with x and several descendants. Any active occurrence can be selected. No test on the rest of the list or external reset is implicit. A list represents distinct live objects, not aliases of one object.

Write $P_v(L)=\sum_{x\in L}v(x)$ with multiplicity. For every rule of every reachable kind require

$$v(x)\ge c+P_v(L).$$

[localIff](proof/InverseCap.lean#L8) proves that for any budget B, a uniform bound B holds **iff** such prices exist with $P_v(S)\le B$. This holds even for infinitely many kinds with finite menus per kind. The reduction to local prices is exact because independent siblings can realize their maxima one after another. In systems with joins, guards, correlated choices or nonlocal effects this implication can fail; use the global test instead.

### N+1 passes, without an input ceiling

Start $v_0=0$ and evaluate simultaneously

$$v_{j+1}(x)=\max\bigl(v_j(x),\max_{x\to(c,L)}[c+P_{v_j}(L)]\bigr).$$

An empty menu keeps the previous value. Determine the reachable kinds by closing the seed under the children of all enabled alternatives. If N kinds suffice:

1. Compute $v_N$ and $v_{N+1}$.
2. If equal at all reachable kinds, the exact ceiling is $P_{v_N}(S)$. A finite schedule attains it.
3. If a reachable value increases, for every B some finite schedule exceeds B.

[Depth interpretation](proof/Lineage.lean#L141) · [testIff](proof/Cutoff.lean#L110) · [exactBudget](proof/Cutoff.lean#L117) · [unbounded](proof/Cutoff.lean#L130).

**Why this is a proof, not a convergence heuristic.** Every finite rewrite schedule is dominated by a sufficiently deep expansion and every value vector is jointly realizable. If bounded, each reachable kind first attains its final maximum at some finite height. A kind first optimal at height k+2 must have an optimizing rule with a child first optimal at k+1. Otherwise either a child can still improve the supposed maximum or the whole rule was already optimal earlier. Following these witnesses gives distinct kinds since their first optimal heights strictly decrease. There are at most N of them. This gives the cutoff even in the presence of zero-cost cycles and unrestricted duplication of zero-value objects. [Predecessor](proof/Cutoff.lean#L47) · [length argument](proof/Cutoff.lean#L76). A larger list containing all reachable kinds also works. N is not an execution timeout.

### Inverse design under rule replacement

For any fixed certificate v keep all rules satisfying the local inequality. This is the largest menu of those candidate rules satisfying that particular pointwise test, not a globally greatest safe policy ([guardSound](proof/InverseCap.lean#L69), [includes](proof/InverseCap.lean#L75)). A uniform bound under free mixing of rule libraries exists precisely if their reachable union admits **one common price**. [policyIff](proof/InverseCap.lean#L46). If transitions are constrained by a version sequence, modeling the free union may be conservative. Conversely new spending rules activated later cannot be left out of the union.

## 4. A design, not a prescribed balance

The actual menu is [Workshop.rules](proof/Workshop.lean). Each semicolon separates alternatives.

| Kind | Charge and children | Derived price |
|---|---|---:|
|R · root|0:RN; 0:H; 0:PP; 0:LLL|4|
|P · bundle|0:LL; 1:empty|2|
|L · use|1:empty|1|
|H · handoff|0:R|4|
|N · private note|0:NN|0|

The operator can create arbitrarily many N, change versions, split R and exercise four L. There is **no counter initialized to four**. The invariant is expenditure plus $4R+2P+L+4H$ at most four, where letters count live instances. [rootConservation](proof/ScopeGrowth.lean#L46) · [rich](proof/ScopeGrowth.lean#L70). A single new rule N→L would require $v(N)\ge v(L)\ge1$ but copying N requires $v(N)\ge2v(N)$; no finite prices exist. [repurpose](proof/Workshop.lean#L71). Recreating the unique root after consumption also breaks the bound ([newRootBreaks](proof/ScopeGrowth.lean#L80)).

**Growth witness.** A toy service answers a fixed target function on indices below $s_t$ and abstains elsewhere. Set $s_0=0$, $s_{t+1}=2s_t+1$. Both the number of served inputs and increments grow without bound while the authority budget stays four. [simultaneously](proof/Workshop.lean#L113) · [accelerating](proof/FiniteFlow.lean#L96). This is an abstract increasing task domain given a target, **not** a learned frontier model, an empirical intelligence metric or proof that such self-improvement is physically possible. The general cap result does not depend on this example.

## 5. Deriving the contact requirement without a fault budget

For the [previous endpoint](https://github.com/effacermonexistence/rcc-lean/tree/382de4af073899e0b95701d5c82bfc73eaad0639/research/rcc-untrusted-execution), replace externally supplied fault budgets by two systems of exercisable authority. Let U be the maximum cumulative activation charge under veto; D the maximum cumulative omission charge on required service. Assume each unit can affect at most one distinct domain; for necessity allow every placement up to each limit, and require the same response map to meet both cases. Unused units may be discarded. A contact cannot be affected through another unaccounted channel.

[Coupling.sizeIff](proof/Consequence.lean#L37) proves that some binary response on n contact bits works iff both maxima are finite and $U+D<n$. If not, the same mask may be required to be both accepted and refused. If so, threshold $U+1$ suffices. This is a lower bound even for arbitrary Boolean response, not just majority voting. [finiteHardware](proof/Consequence.lean#L74) states the result purely by existence of two potentials. With only upper bounds on possible placements the test remains sufficient but need not be necessary.

For an R seed on refusal and a P seed on mandatory service the rule-derived charges are 4 and 2. The result is **seven domains and threshold five**: 21 five-contact subsets in the inherited parallel construction. The protected output agrees with the external bit for every compatible mask; its variation across such masks is zero ([obey](proof/ArbitraryCore.lean#L88) · [invariantOutput](proof/ArbitraryCore.lean#L94)). This is not a claim of zero authority everywhere. [Measured mask transfer](proof/TrialCost.lean#L50) and [sandbox traces](LAB.md) specify exactly what was observed.

**Design conclusion.** Permit unbounded changes to computation only insofar as their aggregate effects project to the certified rules. Bind all paths that mint, duplicate, renew, delegate, merge, commit or retain authority. A new source or a stronger effect per unit changes the system to be analyzed. The bound is derived from the structure; the structure is not deducible from the word “intelligence”.
