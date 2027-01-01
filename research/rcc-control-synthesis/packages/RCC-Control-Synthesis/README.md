# RCC · From incomplete observation to interruptible improvement

**Ben Bae · Lua (AI collaborator) · Omar AGI**  
[한국어 연구 이야기와 수학적 결론](REPORT.ko.md) · [Reading map](SOURCES.md) · [Interactive story](Sandbox.html) · [Lean index](INDEX.md) · [Data and reproduction](DATA.md)

## Abstract

An agent can retain an incomplete picture of the world and still be able to act correctly. The hard case is when the same evidence permits incompatible obligations. What changes when actions have multiple outcomes, control rules can be replaced, verification takes time, and a human must still be able to stop the process?

We characterize the existence of a deterministic **first-response** controller in a specified class of systems. The main test asks for a safe region, resource reserves and well-founded progress relations such that every state has a finite observation prefix admitting a common action over its entire remaining class. It is necessary as well as sufficient. Seven separate clause-deletion countermodels establish irredundancy of this presentation. A second characterization treats distributed normal operation and a distinct intervention channel. In a two-code example, verification time can grow without bound while the intervention deadline stays fixed, provided the time during which intervention is blocked remains bounded appropriately. This distinction concerns a modeled interface, not a certification of deployed AI.

## 1. The question that unifies the studies

A payment has no receipt. One possible history lost the command. Another executed it just before the writer failed. Sending a second unconditional payment is necessary in the first case and destructive in the second. If all the evidence so far is identical, no deterministic reader can take opposite actions at this instant. A reversible hold may preserve safety; a hold forever may abandon a real obligation.

The [foundational account](https://github.com/effacermonexistence/rcc-lean/blob/dbd7d9def5937d0085e393a3bf0665b34c89c773/RCC.md) identifies internal opacity, external blindness, local frames and pressure to predict. These motivate the model. They are not four independent mathematical premises of the theorem below. For unrestricted exact answers a task-relevant observational collision suffices for impossibility. The [original countermodel](proof/RCCBoundary.lean) retains hidden internal and external bits and still answers a visible question perfectly. The [recurrence audit](https://github.com/effacermonexistence/rcc-lean/blob/dbd7d9def5937d0085e393a3bf0665b34c89c773/scope/README.md) also matters: structural exposure is not infinite realized error on every trajectory.

## 2. Main theorem: a certificate without an oracle policy

Let S be true decision states, including any hidden mode, prior obligations and relevant history. Let S₀ be a nonempty initial set. At state s, the reader can see successive prefixes of a stream x(s). A deterministic rule maps a prefix to wait or an action. Its **first** answer at length n is binding. The same rule is used at every decision; any usable carried memory must enter the view. Before that answer the observation is passive. Active experiments are actions with new successor states, not free information.

For each state, length and action the plant specifies the set E(s,n,a) of possible successor states. The externally fixed law L(s,n,a,t) judges each realized outcome. A judge cannot remove an illegal successor by calling it impossible. The model includes a family of natural charges cⱼ(s,t) with initial lifetime caps Bⱼ and externally defined postponement relations Pₖ(s,t). If an outcome, duration, choice or obligation must affect a charge or a postponement test, preserve it in the states. The obligation index must follow the same duty across versions.

**Operational target.** From every initial state and at every reachable decision point, the policy must answer in finite observation time, have at least one successor, and allow only legal outcomes. Every finite path must respect each cumulative cap. No reachable infinite tail may postpone a fixed duty forever. This last clause does not enforce a numeric deadline. A halted state can be represented by a legal zero-effect absorbing step.

**Certificate.** Find a region I, credits mⱼ : S → ℕ, and well-founded strict-descent relations Rₖ (not necessarily numeric rankings). Require S₀ ⊆ I and mⱼ(s) ≤ Bⱼ at every seed. Define

> C_I(s,n) = { y ∈ I : x(y) and x(s) agree for the first n readings }.

Here the subscript denotes the chosen region I. A move a is eligible at (y,n) if E(y,n,a) is nonempty and every t in that set satisfies all four conditions:

1. L(y,n,a,t);
2. t ∈ I;
3. cⱼ(y,t) + mⱼ(t) ≤ mⱼ(y) for all j;
4. Pₖ(y,t) implies Rₖ(t,y) for all k.

Write A(y,n) for this menu, relative to the **same** I, m and R. Then the remaining condition is

> **∀ s ∈ I, ∃ n < ∞ : ⋂ { A(y,n) : y ∈ C_I(s,n) } ≠ ∅.**

[Spine.exact](proof/Spine.lean) proves that this certificate exists **iff** the operational target is realizable. The state-dependent n appears in the proof, not in the reader's input. A fixed or state-dependent deadline can additionally constrain L. The formula does not imply a uniform finite sample bound, bounded memory, a computable solver or a finite-cost proof search.

**Necessity.** Take I to be the states reachable under the working reader. For each charge use [UCB.reserve](proof/UCB.lean) to recover a remaining-credit potential. Use [UCB.boundary](proof/UCB.lean) for well-founded progress. If another reachable state shares the first decisive prefix, all shorter decisions also agree, so its first decision must have the same length and action. This supplies one move that covers the entire class, including every admissible outcome.

**Sufficiency.** At each prefix choose a move if a common eligible one exists, otherwise wait. For every state in I the set of such lengths is nonempty; take its least member. The reader acts there, even if another certificate witness supplied a later length. Every outcome stays in I, every charge is covered by the credit drop, and an infinite postponement would give infinite descent. The mathematical choice over arbitrary menus is classical. The reader does not query s, m or R as hidden runtime data.

**What is not modeled by default.** If waiting itself can cause harm, spend credit, or block a stop, those effects must enter E and L for the chosen delay, or waiting must be expanded into explicit transitions. Arbitrary unmodeled preemption, changing the semantics of the external law and observation of hidden facts are not consequences of this theorem.

## 3. How minimal is it?

[SevenCuts.intact and irredundant](proof/SevenCuts.lean) first establish equivalence to the intact schema, then exhibit a losing plant accepted after each single deletion.

|Omitted requirement|What goes wrong|
|---|---|
|Seed inclusion|An empty region hides an illegal initial state.|
|Common choice|Two hidden states need opposite actions. A state oracle succeeds; the reader cannot.|
|Response existence|There is no successor. Every purely universal check over successors passes vacuously.|
|Legality|A forbidden self-loop remains closed and cheap.|
|Successor closure|A legal first step enters a state from which every action is illegal.|
|Resource accounting|A unit-charge self-loop spends beyond a zero cap.|
|Well-founded descent|A legal zero-cost loop postpones the same duty forever.|

This is **deletion-minimal in the stated presentation**, not a proof that every equivalent language needs seven axioms. Accounting is tested as one grouped condition; the progress condition combines a well-founded relation and its use. Changing what is required changes which clauses are necessary. The four conceptual RCC conditions and these seven certificate checks answer different questions.

For a single required answer, a conflicting pair of worlds is enough. For multiple acceptable actions it may not be: the menus {1,2}, {0,2}, {0,1} meet pairwise but have empty common intersection. [CutsAndRates.sharp](proof/CutsAndRates.lean) gives the m-action obstruction needing every one of m worlds. One rejecting state per action suffices in general. With infinitely many actions every finite sample can work while the full cell fails.

## 4. Exact bridges, not just analogies

|Study|Precise relation established here|
|---|---|
|Original RCC|[OriginSpine.foundation](proof/OriginSpine.lean) specializes to equal observations requiring equal answers using the archived `RCC.exactCriterion`.|
|REVAS|[adoption and hazard](proof/OriginSpine.lean) recover [FullRepair](proof/RCCAdoption.lean): every gain and every baseline hazard must have different pre-decision views. This is a feasibility statement, not measured model uplift.|
|Finite versus infinite observation|[PrefixControl](proof/PrefixControl.lean) recovers the [Horizon](proof/Horizon.lean) online and fixed-horizon criteria. A full-log answer can still fail this test. Two-sided reading requires the one-sided retry condition in both directions.|
|Physical outcomes|[ActualCut.exactPolicy](proof/ActualCut.lean) recovers the nonblocking [Reality](proof/Reality.lean) case. It checks **all** effects even when several effects have one successor. The extra-route [rail countermodel](proof/TwinLab.lean) cannot be repaired by a better panel reader.|
|Progress and cost|[UCB](proof/UCB.lean) handles a given design. Here the first-response policy is synthesized existentially from the finite-prefix intersection, reserves and progress constraints.|
|Distributed control|[ProtectedGrowth.exact](proof/ProtectedGrowth.lean) instantiates the prefix test for each local actor and for the common stop response. It extends the [earlier joint control witness](proof/Control.lean) with finite local realizability.|

## 5. A separate joint criterion for interruption

In the distributed model every normal actor sees its own stream. A stop request at any normally reachable state switches to a common response rule on a different stream. An observer may not pool the private streams of the other actors. A limit predicate specifies which prefix lengths are affordable in each state. A proposed state-to-action label is implementable by a local first-response rule iff each state has some prefix at which the same label **and that reading length** are allowed throughout its cell ([readIff](proof/PrefixControl.lean)).

[ProtectedGrowth.exact](proof/ProtectedGrowth.lean) combines that test with these requirements: the same normal region is closed, safe and nonblocking; the external natural score never decreases; no infinite normal tail can consist entirely of steps without strict progress; and from that region the same stop response works on its entire response closure. Two local reserve inequalities cover response time and residual exposure, with positive time while running and absorbing zero-cost halt. The result uses [Team](proof/Team.lean), [Growth](proof/Growth.lean), [Stop](proof/Stop.lean) and [Control](proof/Control.lean) directly.

The consequence [sustainedStop](proof/ProtectedGrowth.lean) is unbounded normal score on all infinite normal paths and, after intervention, a permanent halt within the response-step bound with the stated cumulative time and exposure budgets. This is conditional on the response relation actually modeling delivery, preemption and effects. Applications need a nonempty initial population. Arbitrarily many improvements in normal operation and bounded intervention are not contradictory: they quantify over different continuations of the same reachable history.

## 6. A sharp example and a negative result

[Ladder.price](proof/Ladder.lean) studies a two-code controller. At generation g, the valid code can be either bit. A wrong normal choice stalls at the same state. A right one advances one level and the next mode can change freely. A wrong stop choice also stalls. Both wrong outcomes are present in the transition relation. The external score is the generation counter.

Let D(g) be the blank normal samples before a mode becomes visible, B(g) the normal reading budget, J(g) the blocking interval before stop processing can start, R its additional blank slots, T the stop deadline and M the exposure budget. A running response is billed J(g)+R+1 ticks and two exposure units; a halted one costs zero. These tariffs are **inputs to the example**, not laws of physics. The exact criterion is

> **∀ g, D(g)+1 ≤ B(g) and J(g)+R+1 ≤ T; also M ≥ 2.**

Necessity uses the reachable two modes at every level and the impossibility of permitting a perpetual stall. Sufficiency reads the first nonblank bit and accounts for the response cost. Take D(g)=g and B(g)=g+1:

- Immediate preemption J(g)=0 permits fixed T=R+1 and M=2.
- A serial lane modeled by J(g)=g misses every fixed finite T at some generation.
- Capped blocking J(g)=min(g,k) works iff T ≥ k+R+1 and M ≥ 2.

Under the extra assumption of one tick per normal sample, no overhead and no overlap, N advances take N(N+1)/2 ticks in the first schedule, versus N ticks when D=0. [CutsAndRates.separating](proof/CutsAndRates.lean) proves that under the same stop deadline one can have unbounded score with or without a bounded mean time per advance. Neither score is a measure of frontier-model intelligence. A logically separate interrupt path is one realization, not a proof of independent wiring or a requirement for a particular chip.

## 7. What this synthesis does not subsume

The [reading map](SOURCES.md) preserves ten release pointers and selected downstream studies. Weighted channel laws, information acquisition costs, the parallel maximum-rate calculation, calibration assumptions and empirical observations keep their own models and proofs. In particular the [v1.6 weighted deadline law](https://github.com/effacermonexistence/rcc-lean/blob/dbd7d9def5937d0085e393a3bf0665b34c89c773/rate/README.md) uses its fixed product tree and a sender permitted to anticipate the finite path. It is **not** a theorem about the causal first-response controller above. The [v1.8 study](https://github.com/effacermonexistence/rcc-lean/blob/dbd7d9def5937d0085e393a3bf0665b34c89c773/sustainable/STATUS.md) distinguishes its resource regimes from arbitrary serial verifier rewrites.

Observation-based games already have a substantial theory; compare [Chatterjee, Doyen, Henzinger and Raskin](https://arxiv.org/abs/0706.2619). The distinction between agreement on a complete stream and decisive finite prefixes belongs to the theory of [runtime monitoring](https://arxiv.org/pdf/2608.23096#page=29). Well-founded ranks, invariants and resource potentials are established methods. This package offers a specific formal composition, reduction map, deletion witnesses and a timed example. It makes no claim to historical priority, universal empirical recurrence or unrestricted physical control.

**Conclusion.** The invariant that must survive is not an omniscient reviewer or a permanent implementation. It is the ability to choose an affordable common action that preserves the original safety, progress and intervention obligations **under every represented outcome**. The final field obligation is to show that the representation is faithful.

[Replication details](DATA.md) · [Reuse terms](notices/REUSE.md). The citation metadata under notices belongs to the inherited release, not to a new numbered release.
