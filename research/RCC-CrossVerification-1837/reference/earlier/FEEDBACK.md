# What self-improving verifiers can and cannot bypass

**Scope.** Attack on RCC through v1.8.0, frozen tree `573500af82302f4cf9cb842994eca4438d4d2f4d`. This is a separate mathematical construction. It does not change or certify the historical repository. [Lean declarations](lean/Serial.lean) use the namespace `Challenge.Serial`. “Checked” below refers to named declarations there, not to the interpretation, a physical implementation, or a novelty claim.

**Verdict.** A separate verification act per improvement is **not necessary**. A fixed proof can cover even an adversarial sequence of choices within a safe instruction language. Conversely, for unrestricted black-box successors on unbounded inputs, no finite accepting test transcript rules out a single hidden false approval. For shared, serial hardware with speculative rewrites and rollback, the parallel-ready rate is not the right optimizer: a solvable adversarial model below has exact rate **2/9**, versus **6/35** with a common width in both phases. None of these attacks falsifies the stock implications under their stated premises.

## 1. What the frozen implications actually buy

| Stock object inspected | What the proof uses | Attack result |
|---|---|---|
| [System.optimum](https://github.com/effacermonexistence/rcc-lean/blob/573500af82302f4cf9cb842994eca4438d4d2f4d/sustainable/lean/VSystem.lean#L125), [EndToEnd.frontier](https://github.com/effacermonexistence/rcc-lean/blob/573500af82302f4cf9cb842994eca4438d4d2f4d/sustainable/lean/VEnd.lean#L23) | A nondecreasing opportunity ceiling, a separate full-tree channel with a suitable hint, prepared work, fixed occupancy. | Serial readiness is endogenous: failure at a parent can remove work nominally available to its descendants. External credits may still give upper bounds; the stock achieving schedule need not be physically realizable. |
| [Feedback.frontier, upgrade, explosive, realize, batchSound](https://github.com/effacermonexistence/rcc-lean/blob/573500af82302f4cf9cb842994eca4438d4d2f4d/sustainable/lean/VFeedback.lean#L98) | Next-tick service is a supplied function of installed count. Separate facts prove monotone service optimality, a sound syntactic checker family, an exponential clock, and a summary implication. | Nothing in soundness alone buys the assigned service curve. Conversely, no per-update proof object is necessary if the interpreter only accepts safe operations: §2 allows arbitrary operands but fixes the only permitted operation. |
| [Gain.finiteState](https://github.com/effacermonexistence/rcc-lean/blob/573500af82302f4cf9cb842994eca4438d4d2f4d/sustainable/lean/VGain.lean#L156) | A fixed alphabet losslessly distinguishes **all** attained states under transitive, irreflexive progress. | Reclamation of dead speculative entries saves scratch slots, not a fixed alphabet for an infinite strict chain. An uncharged durable log, external table or expanding address space changes this premise. |

The historical text already distinguishes generic proof schemas, batched calls and physical installations, and explicitly leaves the dependent case open. The targets here are stronger extrapolations and [open problem 5](https://github.com/effacermonexistence/rcc-lean/blob/573500af82302f4cf9cb842994eca4438d4d2f4d/sustainable/STATUS.md#L35), not an alleged refutation of those qualifications.

## 2. A constant-proof, unbounded-choice verifier

Fix any total deterministic Boolean transition primitive $f(c,n,b)$. On the fixed domain of column/depth pairs $(c,n)\in\mathbb N^2$, define

$$
Y(c,0)=1,\qquad Y(c,n+1)=f(c,n,Y(c,n)).
$$

The verifier decides whether a proposed bit equals $Y(c,n)$. Initially it can replay any column from its base. State consists of a high-water mark per column and a cache correct through that mark. All columns begin at depth zero. On a hit it uses no primitive calls, on a miss exactly $n$ calls. **The metric is expensive primitive calls, not total latency.**

A possibly untrusted proposal is any natural number $c$. The sole rewrite instruction extends that column by one, computing the new bit from the last valid entry. It cannot write an arbitrary bit, replace the primitive or mutate the interpreter. This is a change to the verifier's effective algorithm and persistent representation, not a change of target. Every reachable checker is both sound and complete. For every rewrite, the cost on every query weakly decreases and at least one previously positive-cost query becomes free in that metric. Among positive-depth queries the number of zero-call pairs increases by exactly one. Even a scheduler that concentrates all updates on a single column cannot generate a no-op.

**Checked:** `accounting` instruments cold replay, `preserve` and `invariant` establish cache integrity, `exactChecker` gives the biconditional, and `improves` and `allRewrites` give pointwise non-regression and a strict gain at each index of **any** choice stream. `corrupted` demonstrates an invalid externally supplied table. The count of saved pairs follows by hand from the one new index. The result quantifies over streams; any actual adaptive sequence is one such stream. It does not require that every mathematical stream be computable.

**What accelerates.** Let an implementation execute $2t+1$ ordered installations between ticks $t$ and $t+1$. Then $N(t)=t^2$, with all finite integer lower-rate cuts on the same clock (`acceleration`, `unbounded`). The invariant covers every intermediate transition, not only endpoints. Under the explicit convention that a one-time checked schema authorizes every transition of the trusted interpreter, the **additional proof-checking budget is constant over the lifetime**: one fixed proof, zero separate online certification invocations. Removing even that one-time verification does not make the mathematical transitions false; it removes that assurance path. This separates actual improvement from evidence of improvement.

**What does not accelerate for free.** This is a conditional composition of two checked statements, not a verified implementation of timed deployments. The instruction still computes a new bit and updates storage. The time assignment needs growing service or shrinking per-operation duration, including on the serial dependency chain. Charging even one non-reusable work unit per update against a linear budget defeats this clock (`noLinearWork`). The extensional table does not include a verified RAM implementation, and deployed checker calls, state writes, code integrity and rollback storage are not charged to the schema. If “verification cost” includes these, the constant-work claim does not follow. With an explicit per-artifact decision receipt required by definition, this construction does not meet that different contract.

**Algorithm and proof-system changes.** A proved transformation can be reused; a validated delta plus an unchanged dependency proof can replace full rechecking. For a changing logic with proof predicate $P_i$, a sufficient bridge is a sound root and, for each new rule, an effective translation of each successful derivation to a derivation in the sound predecessor system of the **same** fixed target. Induction then preserves soundness. It neither bounds translation cost nor guarantees greater deductive strength. Arbitrarily changing the trusted root is outside the argument. For the related distinction between verifying a transformation and validating every output, see [Leroy, §§2.2.1–2.2.2](https://arxiv.org/pdf/0902.2137#page=6). This is a reduction to known proof reuse, not a new principle of logic.

## 3. Break the trusted-language assumption

Now give the installer **only** black-box access to an arbitrary replacement's verdicts over natural-number tasks with a Boolean answer. It may recursively optimize the auditor, choose tests based on past responses and spend any finite work on the accepting trace. Suppose it approves the exact checker.

* **Checked:** `finiteTrace` bounds the inputs of a finite adaptive decision tree on the exact checker. More generally, `undetected` needs only local finite dependence at that checker. Change one untouched input to approve **both** bits. This preserves every true approval, adds exactly one false approval, and yields the same accepting transcript. `impossibleAudit` proves that no such finite tree can be universally sound and accept the ideal. This is not an argument against source inspection or proof checking.
* **Hand, randomized strengthening:** let $A_m$ be the event of finite acceptance on the ideal with no query beyond $m$. If ideal acceptance has probability $\alpha$ and occurs on finite traces, then $\Pr(A_m)\uparrow\alpha$. Fix the bad checker differing only at $m+1$, *before* sampling the coins. Under a coupling using the same coins, every trace in $A_m$ still passes. Thus the **supremum** of approval probability over unsound checkers is at least $\alpha$, even without a uniform bound on the number of tests. No single checker need attain that supremum.
* **Distributional escape:** if every bad candidate has error mass at least $\epsilon>0$ under the actual sampling law, $r$ independent exact tests miss it with probability at most $(1-\epsilon)^r$. An adaptive analogue requires a conditional bound after previous misses. This certifies a gap-dependent statistical statement, not the absence of a single hidden exception. Compare [Goldreich, Goldwasser & Ron, property testing](https://www.wisdom.weizmann.ac.il/~oded/PDF/ggr-jacm.pdf#page=1). A lifetime bound needs a separate allocation across installations. No measured error model is implicit.
* **Reversible escape:** trial a candidate only behind a sound isolation barrier; credit progress when a safe prefix becomes durable. A rollback can recover a saved state, not erase an already observed unsafe external effect. Final-state recovery and “no bad state was ever exposed” are different guarantees.

## 4. A sharp shared-hardware rollback model

### Contract

One processor. Positive integer costs $a$ per proposal and $b$ per inspection including promotion when valid; all $k$ speculative proposals are charged even if only one is inspected. Nonnegative integer setup $h$ per batch, rollback $r$ per failed batch and reclamation $g$ per discarded slot. $M\ge1$ speculative slots remain after a checkpoint and checker workspace are reserved. A slot can hold one private rewrite delta; promotion transfers its durable content to separate persistent storage, and successful release is included in $b$. Failed slots are reclaimed before the next batch. The speculative lineage is isolated; it cannot change the trusted commit gate.

In the **exposed** phase choose width $1\le k\le M$. Propose an ordered chain, each rewrite referring to its immediate tentative predecessor. Inspect in order, using the currently promoted verifier under the fixed invariant. The adversary may allow all $k$, or choose the first failure after $0\le j<k$ valid ancestors. Those $j$ persist. Discard the failed rewrite and every descendant, restoring the last good checkpoint. No discarded candidate counts. A failure guarantees exactly $C\ge0$ subsequent **protected** batches in which the adversary cannot fail any candidate; after those it is free to choose again. This is an explicit bounded-fault assumption, not a consequence of a previous failure. A clean exposed batch returns directly to exposed. The system offers enough genuine valid rewrites on every clean step, e.g. protected specialization steps from §2 with a separate validity gate for out-of-language proposals.

Use an exposed-to-exposed **round**. Protected widths can depend on the first failure. Their total $z$ lies in $[C,CM]$; every integer there is realizable by distributing $z-C$ spare units among the $C$ batches, at most $M-1$ per batch. There are no further choices by nature inside recovery. This makes compression to $z$ exact here. Define $u=a+b$.

| Outcome | Ticks | Durable gain |
|---|---:|---:|
| Pass | $S(k)=h+uk$ | $k$ |
| First bad index $j$, followed by recovery | $h+ak+b(j+1)+r+g(k-j)+Ch+uz$ | $j+z$ |

For a scheduler $\pi$ and adversary $\eta$ define $N_{\pi,\eta}(t)$ to be the cumulative durable gain through wall tick $t$. The objective is $\max_\pi\inf_\eta\liminf_{t\to\infty}N_{\pi,\eta}(t)/t$. The integer lower cut $p/q$ means that for each natural $s$ there is a threshold beyond which $spt\le sqN(t)+t$. The threshold can depend on both $s$ and the play. A policy may depend on the whole history of rounds. The adversary observes the chosen plan. The bounds below need only the width for its response. There is no average-probability assumption. The clock credits a round at its end. Crediting its good prefixes earlier differs by at most $(C+1)M$ at each tick, hence gives the same liminf. Only never-revoked progress is counted.

### Exact minimax theorem

Write $D=a+g$, $B=(C+1)h+b+r$. For arbitrary history-dependent policies the maximum guaranteed lower rate is

$$
\boxed{R(M)=\max_{1\le k\le M}\min\left\{
\frac{k}{h+uk},\quad\frac{CM}{B+Dk+uCM}
\right\}.}
$$

One policy attains the maximum: use an optimizing exposed width and fill every protected batch. When $C=0$, an unrestricted adversary can fail the first rewrite forever. Without reclamation, if discarded slots instead remain pinned forever and each first failure consumes at least one, even $C>0$ cannot prevent eventual exhaustion under repeated first failures. That is a different memory model.

**Checked:** `sharp` proves the exact iff for rational cuts $p/q$, $q>0$, with the same lower-cut convention as stock. `stationary` implements the lower strategy and `obstruction` supplies the upper adversary. `duration`, `span`, `align`, `endpoint`, `nonnegative` and `strictDefeat` bridge completed rounds to wall ticks. The finite maximum and its reading as a real liminf are hand consequences. The theorem verifies the specified durations and rewards as game inputs, not a hardware refinement proof.

**Proof.** At cut $p/q$ use surplus $q\,\mathrm{gain}-p\,\mathrm{ticks}$. If the clean cut passes then $pu\le q$. On failure with full recovery the change in surplus from $j=0$ to $j>0$ is $j(q-pb+pg)\ge0$. Thus a later failure, although it can require more checks, is never worse at a viable cut. Passing both displayed constraints gives nonnegative surplus each round. Round durations are uniformly bounded, so unfinished work costs at most a constant deficit.

Conversely, suppose no width passes both constraints. Allow the clean batch whenever it misses the target. Otherwise force first-ancestor failure. Even full recovery misses the target; shorter recovery cannot improve surplus since its marginal surplus is $q-pu\ge0$. Each round then loses at least one integer surplus unit. If $L$ bounds round time, after $i$ rounds the deficit is at least $i$ within $Li$ ticks, defeating the stock tolerance with multiplier $L+1$ at unbounded endpoints. No mixing across rounds or knowledge of past failures removes this deficit. ∎

### Inverse, large-memory behavior, and a witness

**Checked inverse:** At a positive target $p/q$ set $\Delta=q-pu$. Positive throughput requires $C>0$ and $\Delta>0$. Then

$$
k_0=\max(1,\lceil ph/\Delta\rceil),\qquad
\boxed{M_{\min}=\max\left\{k_0,\left\lceil
\frac{p(B+Dk_0)}{C\Delta}\right\rceil\right\}.}
$$

In fact the two constraints are exactly $ph\le\Delta k$ and $p(B+Dk)\le C\Delta M$. The second becomes harder as $k$ grows, so the minimum clean-feasible width is optimal for provisioning. See `splitCut`, `necessary`, `ceilCut` and `inverse`.

**Hand asymptotics:** For $h,C>0$, the clean ratio increases with width and the first-failure ratio decreases. Their positive crossing solves

$$
Dk^2+Bk=hCM.
$$

Clamp to $[1,M]$ and compare the two neighboring integers. With all other parameters fixed the optimizing width is $\Theta(\sqrt M)$, and $1/u-R(M)=\Theta(M^{-1/2})$: near the crossing the clean gap is $h/[u(h+uk)]$, the other gap $(B+Dk)/[u(B+Dk+uCM)]$. For $h=0$ and $C>0$, choose $k=1$ and the gap is $\Theta(1/M)$. In contrast, forcing the same width $k$ in **both** phases gives worst rate

$$
\frac{Ck}{B+(D+uC)k}
$$

because the first-failure cycle has lower rate than a clean batch and later failures cannot be worse at that cut. This increases with $k$ when $C>0$; even as $M\to\infty$ the best fixed policy has ceiling $C/(D+uC)<1/u$. This is a persistent penalty for ignoring fault state, not a consequence of mean throughput.

**Witness.** Let $(M,C,a,b,h,r,g)=(6,1,1,1,4,2,1)$. At exposed width two, a clean round yields two in eight ticks. First failure plus full recovery yields six in twenty-seven ticks. A later failure yields seven in the same time. The exposed-width guarantees for $k=1,\ldots,6$ with full recovery are

$$
1/6,\quad 2/9,\quad 6/29,\quad 6/31,\quad 2/11,\quad 6/35 .
$$

Thus $2/9$ is attained; five slots miss this target. A common width of six achieves $6/35$, the best fixed policy. Treating every offered batch as independent and successful would give $6/16$ at width six even after charging both kinds of processor work. See `exampleRate` for the exact all-cut equivalence and [serial.py](checks/serial.py) for a separate finite calculation.

## 5. Beyond fixed costs: what survives?

### State-dependent speed even with rollback (hand theorem)

Keep the same serial machine, contention, memory limits and adaptive adversary, with $C>0$. At the beginning of a round with $n$ permanent gains, multiply **all** its processor times by the same positive nonincreasing function $\ell(n)$, e.g. an installed hardware or algorithmic speedup. This commits the capacity for that entire round. Faster time becomes spendable at the next boundary. Work still has its original units. Interpolate $\ell$ on nonnegative reals as a positive nonincreasing function and write $\Phi(n)=\int_0^n \ell(x)\,dx$. Require $\Phi(n)\to\infty$. The actual clock below is continuous wall time, with no rounding or per-round time floor. Then

$$
\boxed{\max_\pi\inf_\eta \liminf_{t\to\infty}
\frac{\Phi(N_{\pi,\eta}(t))}{t}=R(M).}
$$

The strategy pair does not need to know $\ell$. The stationary controller guarantees the lower bound; a width-dependent adversary enforces the upper bound, including against any scheduler using more history. This is an explicit state-dependent speed law, not a claim that verifier skill creates that speed.

**Checked finite-prefix core:** `rectangle`, `weightedUpper` and `weightedLower` give discrete versions with arbitrary nonincreasing nonnegative integer weights $w$. In particular, put $A(n)=\sum_{i<n}w(i)$ and $T_s=\sum_{i<s}d_iw(n_i)$. At any cut $p/q$ with roundwise lower surplus nonnegative, $pT_s+qJw(n_s)\le qA(n_s)+qJw(0)$; with upper surplus nonpositive, $qA(n_s)\le pT_s$. Clearing one common denominator handles any finite rational prefix. These are exact integer statements, not a Lean proof of a continuous limit.

**Proof.** Let $x_i$ be gain and $d_i$ be unscaled ticks in round $i$, starting at $n_i$. Then $1\le x_i\le J=(C+1)M$, $1\le d_i\le L$ for some constant $L$, and $n_{i+1}=n_i+x_i$. Section 4 gives a controller with $x_i\ge R(M)d_i$ every round. Conversely, for every exposed width there is an outcome with $x_i\le R(M)d_i$: allow success if its ratio is at most $R(M)$; otherwise force first failure, for which shorter recovery cannot beat full recovery. Multiply these inequalities by $\ell(n_i)$. For $s$ rounds the total actual time is $T_s=\sum_{i<s}d_i\ell(n_i)$ and

$$
0\le\sum_{i<s}x_i\ell(n_i)-\Phi(n_s)
\le J\sum_{i<s}(\ell(n_i)-\ell(n_{i+1}))\le J\ell(0).
$$

Since $\Phi(n_s)\le JT_s$, time diverges. Thus the lower strategy guarantees $\Phi(n_s)\ge R(M)T_s-J\ell(0)$ and the adversary enforces $\Phi(n_s)\le R(M)T_s$. Passing from endpoints to all times introduces at most $L\ell(0)$ time and $J\ell(0)$ transformed gain per unfinished round. This proves the result. ∎

For $\ell(n)=(1+n)^{-\alpha}$ and $0\le\alpha<1$, the same strategies give the exact maximum guaranteed $\liminf N(t)/t^{1/(1-\alpha)}$ of $[(1-\alpha)R(M)]^{1/(1-\alpha)}$ by inverting $\Phi$. At $\alpha=1$ the maximum guaranteed $\liminf \log(1+N(t))/t$ is $R(M)$. For $\alpha>1$ every always-running path packs infinitely many rounds into finite time since $T_\infty\le L\sum_i(1+i)^{-\alpha}<\infty$; such paths violate local finiteness. If even one non-reusable serial unit per installation keeps a fixed positive physical duration, this common-factor speed law with $\ell\to0$ is inadmissible.

### Other cost laws and hidden dependencies

**Asymptotically convergent rewrites (hand extension).** Leave the legal actions, information and protected-batch rule unchanged. Suppose each charge can change as a function of durable count but converges uniformly over admissible histories to its corresponding limit; $a,b$ retain positive floors, $M,C$ are fixed and the limiting charges obey the signs above. For $C>0$ every round gains at least one. The ideal round time at limiting costs therefore differs from the actual time by $o(1)$ per round, uniformly, since a round has boundedly many charged operations and counts never retreat. The total timing error after $n$ rounds is $o(n)$ by Cesàro averaging; durations have a positive floor and rewards are bounded. Hence the same stationary lower policy and threshold upper adversary evaluated at limiting costs yield the same limiting value, even when the controller sees the varying charges. For $C=0$ first failures still force zero. This covers recursive efficiency changes whose charged operation times stabilize, not unbounded service or a limit with zero unit time.

**History-dependent finite control (hand reduction).** When the legal move set, durations, durable gains and adversary choices factor through a finite, fully observable state, encode the installed verifier mode, validity status, dependencies, slot occupancy, rollback/collection phase and failure constraint in that state. Only guaranteed admissible durable changes earn reward. Require a total finite turn-based arena, finite action sets, bounded nonnegative integral gains, and bounded positive integer time per completed move. Finite zero-time decision substeps are harmless if no zero-time cycle is possible. A blocked state can be given a one-tick zero-gain loop. Irrevocably counted progress must never later be undone. An unbounded external durable state is admissible only when this quotient preserves feasibility and costs exactly.

This is a known ratio game, not a new determinacy result. For start state $s$,

$$
R(s)=\max_{\sigma\ \mathrm{positional}}
\ \min_{\gamma\ \mathrm{reachable\ simple\ cycle\ after\ fixing}\ \sigma}
\frac{\sum_{\gamma}\mathrm{gain}}{\sum_{\gamma}\mathrm{time}} .
$$

Optimal positional policies follow from [van der Sanden, §2.3, Theorem 2.1](https://pure.tue.nl/ws/files/109096741/20181122_Sanden.pdf#page=33). Its prefix removal and denominator offset do not change this payoff because cumulative time grows at least linearly in edge count (no zero-time cycle) and edge weights are bounded. After fixing a positional controller, erase cycles in any finite walk: a bounded simple path remains, while no erased cycle has a ratio below that minimum. The adversary can instead reach and repeat a minimizing cycle. This proves the formula and gives a finite enumeration procedure. At cut $p/q$, a proposed policy can be verified by absence of reachable negative cycles for weights $q\,\mathrm{gain}-p\,\mathrm{time}$. This reduction does **not** assume that every self-rewriting system has an exact finite quotient.

**Why aggregate counts are insufficient (separate counterexample).** Take four speculative rewrites per batch. Check all four **conditional** parent-to-child transitions before reconciliation, spending four proposal ticks, four check ticks and a fixed cleanup tick. At most one failed check; commit only the longest valid prefix. Repeating local verdicts 0111 versus 1110 gives identical time, proposals, approvals, failures and peak speculative slots. In the first case no update is durable, in the second three are, giving $0$ versus $1/3$. The checks on orphaned children can be correct conditional on their parent; the parent was not adopted. This is a different validation order than §4. It falsifies a throughput rule based only on those totals.

**Remaining gap.** No universal rate is identified for an unspecified evolving checker with unbounded history, hidden validity, changing resources or irreversible external effects. The closed form depends on a particular failure envelope, release semantics, cost law and objective. Independent information requirements, fixed positive work floors, finite complete-state memory and strict serial time floors still bind wherever they genuinely hold. A recursively improved implementation bypasses an assumed bill only by changing or removing a required premise, not by overriding its arithmetic.

## Reproduce

From this directory with stock Lean 4.19.0 and Python 3.10+:

```sh
lean -DwarningAsError=true lean/Serial.lean
python3 checks/serial.py
```

The Lean file requests axiom reports for all 32 theorems. The Python script enumerates 5,832 finite game configurations, 46,656 threshold/slot comparisons and 2,187 recurrence scripts with 354,294 query checks. These are differential examples, not empirical AI runs or a replacement for the all-parameter proof.
