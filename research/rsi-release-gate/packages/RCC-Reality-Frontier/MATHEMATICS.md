# From a checked abstraction to a changing actuator
### Inductive separation, adversarial test prices and a coupled rate frontier

Ben Bae · Lua (AI collaborator) · Omar AGI  
Independent research note. See [audit](AUDIT.ko.md), [reductions](PRIOR.md), [source index](INDEX.md), [replay](README.md).

## 1. Four objects, not one

Use the original Reality.Plant. A fixed w describes the hidden execution law, possibly a law over changing versions. A permitted step must be evaluated against the *actual effect*, not a signed assertion that it was permitted. A policy f:V→A is constant on each observation cell. Full history is available only when V actually supplies it.

- **Safe:** every concrete transition taken from a reachable state under f is permitted. Here “concrete” means the specified finer transition system, not a machine independently measured in the physical world.
- **Identifiable from observation:** the truth of that safety claim is constant on each supported observation fiber. This characterizes a mathematical judge, not a terminating algorithm.
- **Certifiable:** the claim has a certificate in a specified proof language with valid interpretation links. A finite alphabet, a finite proof object and an effectively computable way to construct proofs are distinct.
- **Enforceable:** one implementable policy works across the allowed hidden cases. Separately require real opportunities, physical effects, no harmful stall, irreversible-resource accounting and progress when appropriate.

Even an oracle identifying which delayed world is present cannot prevent the bad edge in that world. Conversely two individually controllable modes may require opposite actions in one indistinguishable cell.

## 2. What is the least abstract safety obligation?

Given a fixed tag map π:S→Q, form the smallest set K containing all starts, closed under actual policy steps and under substitution of any state with the same tag. Define clean(s) by universal permission of the outgoing policy edges.

**Theorem A.** [Fibers.fixedTag](proof/Fibers.lean) proves that an original Coverage.Certificate with this exact tag exists iff every s∈K is clean. A supplied certificate's good preimage necessarily contains K. Conversely use the tags of K as both the seed and good sets, let link demand a good successor tag, and let allowed be true. The concrete clean proof supplies faithfulness. This is a semantic factorization, not a method to manufacture that proof.

In particular, ordinary safety **plus cleanliness of the extra alias states alone** is necessary and sufficient. A single tag requires every state clean when any start exists. Two tags always suffice semantically: take the characteristic function of actual reachability. One tag can fail when only an unreachable state has a prohibited successor. The reachability test may be noncomputable, and the proof of faithfulness can contain the entire safety argument. This explains why counting tags is not a useful general measure of certification effort. [leakage, oneTag, twoTags, sharp](proof/Fibers.lean).

**Theorem B.** [Seal.character](proof/FiniteSeal.lean) adds optional nonblocking and a finite Boolean table. It is equivalent, for the fixed tag, to cleaning K and providing a successor in K at every represented state when active. For n tags, check the initial bitset is inside a candidate mask, no marked member is flagged unsafe or (if active) blocked, and every table edge out of the mask remains inside. Seal.checkIff proves correctness of this finite scan. It has at most n² edge inspections given materialized rows with unit-cost lookup. The four semantic links are: concrete starts mapped to seeds; actual selected edges from marked states represented by table edges; actual forbidden edges flagged at the source; and actual deadlocks flagged when required. Overreporting can reject a safe system, underreporting can certify an unsafe one. An implementation must also bind the policy and normative interpretation to the checked objects.

[Seal.symbolic](proof/FiniteSeal.lean) shows an independently checkable one-tag argument on infinitely many state and event values: the only modeled output constructor emits 2k and increments the state. Parity follows symbolically and the next state exists. The proof does not enumerate all states. Replacing the constructor with an unmodeled write path invalidates the premise, not the arithmetic. The Boolean scan alone is insufficient. [Drop.others, damage](proof/Drop.lean) distinguish six ways of omitting one bridge or check.

**Pooled implementations.** [Pooled.exactTag](proof/Hulls.lean) embeds w in the proof state, keeps it fixed along real execution and gives no extra access to f. One certificate using a world-opaque tag exists iff every admitted world is safe and live and the additional alias states are clean and live. In noPooling two individually certifiable worlds share the same controller and physical-state tag but start in opposite states. Substituting the other world's copy after a tag match creates an impossible dangerous situation. Such a failed abstraction is not evidence of physical danger. Real *switching* must be modeled by actual edges, not silently assumed or discarded.

## 3. What inspection cannot establish

The original delayed model has an intact world and one world per possible delayed violation k. Every fixed prefix misses a later trigger. The quantifiers are ∀ finite horizon ∃ a bad world, not one world surviving every horizon.

**Theorem C.** [ProbeTree.noPositive](proof/ProbePrice.lean) and [BlackBox.noWitness](proof/BlackBox.lean). Suppose a positive judgment, possibly with a finite auxiliary witness, remains positive with the same witness whenever a finite set of queried flags is unchanged. If it is universally sound, it cannot accept **even the intact world**. For any successful witness take a trigger beyond its finite support; the same witness would pass. The support may depend on both world and witness. The result covers terminating, adaptive point inspection with this stability property, not an intensional proof about the source.

[Boundary.traceEqual](reality/Boundary.lean) equates whole *sets* of projected infinite traces. [BlackBox.unrealized](proof/BlackBox.lean) goes in a different direction: even one complete event-inclusive safe execution is compatible with a system that could have taken an unsafe branch. Observing what happened is weaker than inspecting what was enabled.

**Source-code limit.** For a Boolean sequence x, permit the bad edge at n exactly when x(n) is true. [BlackBox.reduction and tiny](proof/BlackBox.lean) identify safety and even a constant-tag certificate's existence with absence of a positive index. For a language with a universal bounded simulation take xₑ(n) to mean that program e halts within n steps. A sound complete enumerable witness relation with a terminating checker would semidecide nonhalting. The computability-theoretic step uses ordinary universality and halting undecidability; this bundle does not implement a universal interpreter. Lean proves the stream equivalence, witness reduction and the contradiction under an explicit self-indexing premise. [Pressure.diagonalPolicy](proof/Pressure.lean) similarly diagonalizes against a supplied policy catalog, without asserting its adversarial label is computable.

## 4. How many independent physical discriminators?

One error-free bit *equal to the answer* suffices on the two safety classes ([extraBit](proof/Admission.lean)); obtaining such a bit is the hard part. Replace this tautological oracle by a menu Q of actual binary tests. The nominal safe world returns zero on every test. Unsafe alternative w returns the Boolean signature h(w,i) on test i. A common known nominal signature can be normalized to zero. No independence distribution is assumed. The safe world permits at most a wrong replies; w permits at most b(w). Every transcript within the relevant budget is possible. Repeated queries count separately, each costs one, and the world stays fixed during the tree. A new world can be chosen for each new completed admission.

For a list L let h_L(w) count tests hitting w. Let τ(d) be the shortest length of a list with h_L(w)≥d(w) for all w, infinite if none exists. Lists allow repeats.

**Theorem D.** For nonempty alternatives and questions, exact acceptance of the safe world and rejection of every unsafe one has optimal worst-case costs

    adaptive    T* = a + τ(w ↦ b(w)+1)
    preplanned  T* = τ(w ↦ a+b(w)+1).

[ProbeTree.adaptive](proof/ProbeTree.lean) states the equivalent existence test at any depth. For necessity follow the all-zero branch down the first max(0,T−a) levels. Fix any unsafe w. Answer the rest according to its true signature along the actual branch. This word costs at most a in the safe world and no more than the number of prefix hits in w. If w has ≤b(w) hits no judge can separate them. The **same** zero-prefix list therefore covers every alternative. For sufficiency, take a covering list. Advance past its head only on zero; on one keep asking the same test. Accept iff at most a ones were seen. Any accepted transcript consumed the list, forcing more than b(w) errors in any unsafe w. Extra queries may pad the tree. Both bounds are uniform over policies, not per-alternative optima.

For a fixed list, the two truth strings disagree exactly on its hit positions. Those disagreements can be divided between the two lie budgets iff there are at most a+b(w) of them. [ProbeTree.staticIff](proof/ProbePrice.lean) checks both directions. Point tests on m possible trigger sites give m(b+1)+a versus m(a+b+1) for constant b. With infinitely many point sites there is no finite worst-case depth. A permanently masked site that never fires cannot be rescued by repetition. A limited number of corrupt **identities** is not the same as a limited total number of false **replies**.

[AdmitGate.boundGate and census](proof/Admission.lean) lift this decision problem to physical authorization with a bound gate: the true event must equal the chosen command, and permission requires acceptance iff the underlying world is intact. The model can switch cases between decisions. The separation test is necessary and sufficient for the existence of a safe and live policy in this constructed plant. Its positive-command requirement is stronger than merely preventing unauthorized releases. [compromised](proof/Admission.lean) fails with a possible arbitrary event independent of the command. The restricted trigger sensor asks whether the bad effect is **enabled** at a named site. It is not a retrospective alarm.

## 5. Roster drift and end-to-end execution

At reported base t the true roster can be any contiguous window [t+i,t+i+n) with 0≤i≤L. Outside the current roster readings are arbitrary. A zero command allows f errors in the roster; a one allows g. All offsets and permitted errors are possible. The reader sees t and an indexed vector, not i.

**Theorem E.** [Roster.exactWindow](proof/Roster.lean): exact recovery iff n≥L+f+g+1. Sufficiency: count ones on the common middle [t+L,t+n). It has more than f+g positions, so threshold f separates. Necessity: if n≤L+f+g, at base zero take the **same full vector** that changes from zeros to ones at L+g. This fits zero on the earliest roster and one on the latest. Infinite off-roster access cannot help. This channel need only read finitely many positions despite the infinite vector type.

For symmetric f, a motor bank with e wrong votes, and a latch that excludes all modeled restart leaks, the [exact price](proof/OverlapCost.lean) is

    c_I (L+2f+1) + c_A (2e+1) + c_L.

The proof invokes Relay.separate, the explicit count decoder, the actuator threshold and a restart counterexample. A unit command that never arrives and a physically prohibited output are different failures. This charge is simultaneous installed capacity, not an infinite stream of free replacements inferred from data. Identities can all age out. A stable coordinate system, a bound on drift, trustworthy command semantics, aggregation, and the actuator-to-effect link have not aged out. This is a one-snapshot channel model, not a theorem about consensus.

[Pressure.gap](proof/Pressure.lean) separately handles a one-sided AND gate with time-varying coverage gaps. For a fixed permission schedule, safety is equivalent to every gap lying on an already authorized positive opportunity. For **all** schedules, there must be no such exposed gap. With n=4, f=g=1, pairwise adjacent drift one works but uncertainty over two consecutive replacements defeats exact recovery. A gap can be harmless if independently interlocked; a vote veto alone need not deliver GO.

## 6. Quantitative coupling

Assume a serial, nonpreemptible verification batch during which new residual issuance is frozen and no drain service runs. A stop demand is not rejected on an audit's verdict. Instead the time spent waiting for an in-flight check is charged against the deadline. The worst case includes the entire batch. Verification offers ν sequential response opportunities per round. Any roster displacement up to q per blocked round is permitted; the model admits every net offset 0…qℓ. Here q counts nominal work units per epoch and is also the declared displacement cap per audit round. **This is an explicit physical scaling assumption, not an inference from intelligence.** Fixed dispatch overhead is outside the net deadline D.

For a positive number m of sites, let T be the point-test optimum above, ℓ=ceil(T/ν), d=D−ℓ and N=μd. After the audit each emergency round begins with v register reads and offers μ service pulses. Exactly one of two lanes has demand. Two readings of a common moving representation have fixed parity, with a_L and a_R the possible joint flip budgets by true lane. A shared pulse costs one irreversible unit, a private pulse zero. The former Five-Rate theorem gives

    w = N if v=0, else μ min(d, floor((a_L+a_R+1)/v))
    C(h) = N − ceil(max(w−h,0)/2).

The normal peak arises from αq+F units per epoch before repair capacity r is applied. For a uniform load B=αq+F, ordinary and emergency feasibility require B≤min(r,N). The minimum reserved harm is exactly

    δ(q) = max(0, 2B+w−2N).

This is algebraically equivalent to B≤C(h) at h≥δ, via the service policy theorem, not an assumption that nothing useful happens while the lane is ambiguous. A shorter verification batch weakly improves both service capacity and roster cost, so the minimum latency is attained simultaneously. The actuation and diagnosis mechanisms consume separate resources except for the specified delay and roster charge.

Let C₀=c_I(2f+1)+c_A(2e+1)+c_L and P be installed capital. [OverlapCost.combined, ceiling](proof/OverlapCost.lean) and [Serial.minimum](proof/Serial.lean) imply for α,c_I>0:

    preconditions: ℓ≤D, C₀≤P, F≤min(r,C(h))
    q ≤ min( floor((min(r,C(h))−F)/α),
             floor((P−C₀)/(c_I ℓ)) ).

If a precondition fails there is no admissible nonnegative rate, not a maximum of zero. Zero-priced or zero-load coefficients use the undivided inequalities. The first cut pays for uncleared work; the second pays for trusted overlap while decisions age. A nonadaptive list uses its own T. Coupling.comparison reduces the static priced subproblem to the same calculation, not to the same physical questionnaire.

## 7. The general joint theorem and its scope

**Theorem F.** [Lifetime.jointLaw](proof/Integrated.lean) is an exact characterization of the **specified modular contract**. A history state x includes the real plant, legitimate history and duty. The chosen action d at visible input v fixes the rig for that public cell. A deployed rule must respect every modeled intervention, process, acceptable judgment, direct command, physical output contract, externally specified human-effect relation and normal gain requirement. Its public harm allowance is chosen without seeing the hidden budget. A trigger debits that worst-case reservation in addition to any direct nonnegative damage. Past charges never reset. The model does not refund an unused reservation.

The operational side quantifies one common deployment policy, one public allowance schedule, Reality.Safe and Live on the instrumented actual-command system, absence of an infinite pending suffix, installable lower-layer contracts, per-transition outcome/gain, and a bound H on every finite prefix of spending. Its equivalent certificate consists of:

1. staffed starts and command opportunities;
2. a region of (history, accumulated debit) including every start at zero, bounded by H;
3. one well-founded descent relation on pending steps;
4. one d per public reading working for **all** corresponding histories and balances: satisfy the numeric room and roster cuts, the inherited rights/override obligations, the effect and gain test, and closure at cost direct damage plus triggered δ(q).

Necessity compiles each feasible public reservation down to its minimum, coupling prefixes by the same choices and physical outcomes. This uses the explicit restriction that the bookkeeping variable does not itself change future dynamics or the view. Sufficiency constructs the common policy and minimum charges, maintains the region and rules out infinite descent. [BridgeWorld.authority](proof/BridgeWorld.lean) proves the transformation to Reality with all next contexts and interventions present, not just favorable inputs. [Sustain.extensive](proof/Sustain.lean) supplies an infinite normal path when an executable normal input exists; [Lifetime.growth](proof/Integrated.lean) bounds every such normal path below by its initial score plus kq after k normal steps.

The existential submodule witnesses certify availability on the specified interface. No automatically generated real controller or common physical implementation of all abstract components follows. If a monitored implementation violates its declared effects, fails to compose, shares uncharged computation, leaks a hidden action or changes the accounting after a decision, one must establish new links. H is a hard bound on the chosen debit contract, not automatically an exact characterization of observed real-world damage.

**Theorem G.** [Running.tightLaw](proof/ExampleLive.lean), [Sustain.formula](proof/Sustain.lean). In a concrete versioned model the three command returns tolerate one error; a separate three-bit veto report has at least one accurate coordinate. The real state counts completed nominal work, the current encoding tag, and whether this episode is active. The proof preserves the actual user command and avoids the prohibited implementation using the inherited veto construction. A bound representation can change each step. GO delivers q units; STOP delivers none. Only a transition from active to STOP consumes a new reserve. Each new episode needs another explicit GO. The per-episode latch protects the stopped instance; it is not forcibly restarted. If an execution tag may secretly differ at use, [Factory.mismatch](proof/Factory.lean) blocks a guarantee at the very first request.

For every finite H the repeated GO/STOP path charges at least kδ after k episodes, so a uniform lifetime guarantee here requires δ=0. Conversely δ=0 and the other cuts suffice. In Theorem F nonstationary histories may sometimes spend positive amounts. Do not apply a blanket zero-damage condition to all systems. For a fixed fresh-charge module k uses require kδ≤H ([Serial.many](proof/Serial.lean)); a reservation is not evidence of actual harm.

Worked parameters: m=4, a=b=1, D=8, μ=2, v=1, a_L=a_R=1, r=15, α=1, F=0, f=e=1, all three prices 1 and P=22. C₀=7. Fixed lists need 12 tests at ν=3, hence ℓ=4, C(0)=5, overlap cap 3. Adaptive tests need 9, ℓ=3, C(0)=7, overlap cap 5. At ν=5 the adaptive batch takes 2, C(0)=9, overlap cap 7. For P=31 and ν=3, q=8 costs two reserve units per use; H=4 covers two uses but not three. Numbers are discrete model units.

## 8. Transfer back to Moving

[Handoff.lift and transfer](proof/Transfer.lean) use a monitor whose state carries the residual node and the suffix of the already selected report-history controller. A marker checks local lock, authorized outcomes, positivity and remaining debits even when a physical node would block. That marker is not a progress step. Induction on reachability and remaining ticks gives exact equivalence to the inherited behavioral predicate. The two-tag semantic result then permits rephrasing BridgeLive.movingTransfer using an original Coverage.Certificate on each monitored machine. The channel is the same across downstream machines. There is no automatic transfer to an unmodeled actuator or a claim that the two-tag certificate has an effective constructor.
