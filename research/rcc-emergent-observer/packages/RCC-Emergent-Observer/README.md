# A direction that emerges between observers

**Unbounded fixed observation cost, exactly two adaptive reads, and a noise-driven change in optimal geometry**

Ben Bae · Lua (AI collaborator) · Omar AGI  
[한국어](REPORT.ko.md) · [Interactive lab](Lab.html) · [Prior art & limits](SCOPE.md) · [Lean index](INDEX.md) · [Reproduction](VERIFY.md)

## Abstract

On an undriven excitable ring, two short-lived initial conditions together support a permanent circulating pulse. The direction of travel is not recoverable at any single fixed site if the clock phase is unknown. We ask how many sites must be read. For every $k\ge2$ there is an installed panel of $k$ sites on which no proper fixed subset can guarantee the answer, even with infinite observation. Yet two sequential site records suffice, starting at **any** installed site. We give an exact arithmetic criterion for arbitrary panels, with a separate extension for unreliable sensors. For a single pulse we solve a different design problem: minimize worst-case observation time under bit errors and marked erasures. On rings of size $12m$ the optimal spacing changes from one third of the circumference to one quarter as soon as one bit can be wrong. Both choices fail completely when the number of pulses is unknown. These are theorems for explicitly defined worlds and interfaces. No distribution on worlds is assumed.

## 1. What emerges?

Use sites $0,\dots,N-1$ modulo $N\ge3$, a shared clock and a known orientation. Each site sees itself and its two neighbors. At each synchronous update a resting site becomes active if at least one neighbor is active; an active site becomes refractory; a refractory site rests. Otherwise it stays at rest. No control signal, direction register or time input enters this update. This is the three-state Greenberg–Hastings rule. See [prior work](SCOPE.md).

Compare four initializations on identical rings. There may be an active site at zero and a refractory site at $N-1$ (or at 1 in the reflected experiment). All other sites rest. Outcome: every site fires arbitrarily late.

| Active seed | Refractory seed | Outcome |
|---|---|---|
| No | No | Rest |
| No | Yes | Rest after one update |
| Yes | No | Each site fires once, at its distance from zero. Rest by $\lfloor N/2\rfloor+2$. |
| Yes | Yes | One wave returns every $N$ ticks. Reflect the pair to reverse direction. |

[Interaction equivalence](proof/Birth.lean#L114). In this two-factor experiment the Boolean persistence response is AND. Comparing persistence with either seed alone gives a unit difference; the mixed finite difference is also one. The asymmetry is in **relative placement**, not spontaneous symmetry breaking from a symmetric state. Updating extinguishes the initial active cell, but the traveling pattern preserves a directional bit. This is memory in dynamics, not a claim about experience.

For inference, the observer joins an ongoing orbit with unknown phase; it does not get a record of seed placement. Even the entire infinite **ternary** trace at site $i$ can occur in both directions: choose offsets $0$ and $2i\bmod N$ respectively. [Single-site impossibility](proof/Sight.lean#L59). This quantifies over a different opponent pair for each fixed site.

## 2. Unknown wave trains: the exact fixed-panel law

A legal train is a nonempty $N$-periodic binary signal $x$ (not necessarily of least period $N$), with at least two nonfiring ticks after every firing. The visible bit at site $i$ at tick $t$ is

$$b_i(t)=x(t-di),\qquad d\in\{+1,-1\}.$$

Read indices modulo $N$. An active site fired now, a refractory site fired one tick ago, otherwise the site rests. This formula describes an **orbit**, not a script fed to the observer. [Trains.lean](proof/Trains.lean) proves the formula under the local update. We restrict to co-propagating trains, not generic collisions of waves or arbitrary transients.

Let $S$ be a nonempty fixed subset of available labeled sites. One record is the $N$ aligned bits at one site. A panel *solves* if one function of its records correctly outputs $d$ for all legal $x$ and both directions.

**Theorem 1 — exact panel criterion** ([Lean](proof/Coalition.lean#L128)). A panel solves iff **no** divisor $p\ge3$ of $N$ divides every doubled site difference. Equivalently, for any $r\in S$,

$$\gcd\big(N,\{2(i-r):i\in S\}\big)\le 2.$$

If the panel fails, opposite orbits agree on its records forever.

*Proof.* Identical records at site $i$ force $x(t)=y(t+2i)$ for all $t$, by periodicity. Hence every doubled difference is a period of $y$. Its least positive period divides all periods, divides $N$, and is at least three by nonemptiness and spacing. Conversely any such divisor admits a pulse at multiples of $p$ and its appropriate phase shift in the opposite direction. They agree at every installed site for all time. In Lean, differences use truncated natural subtraction over both ordered pairs. The decoder needs only to test compatibility with one sign. ∎

**Example.** On $N=60$, install $S=\{6,10,15\}$. Each of the following regular trains, with equal phase at site zero in the two worlds, defeats two sensors:

| Unread | Remaining | Pulse spacing | Pulses | Why the pair is blind |
|---|---|---:|---:|---|
| 6 | 10, 15 | 5 | 12 | 5 divides 20 and 30 |
| 10 | 6, 15 | 3 | 20 | 3 divides 12 and 30 |
| 15 | 6, 10 | 4 | 15 | 4 divides 12 and 20 |

All three together solve: $\gcd(60,8,10,18)=2$. The hidden train is allowed to depend on which sensor we drop. [Formal triple](proof/Higher.lean#L143). The difference between “no fixed pair works on every train” and “no pair works on this train” drives the main result.

## 3. Adaptive observation changes the order of the effect

**Theorem 2 — two-read equivalence.** Fix **any** first site $r\in S$. A full-panel decoder exists iff there is a rule reading $r$ for one circuit, choosing $j\in S$ from that record alone, then reading only $j$ in the next circuit to decide direction. [Online theorem](proof/Adaptive.lean#L102) · [same-clock version](proof/Adaptive.lean#L55) · [one is insufficient](proof/Adaptive.lean#L73).

*Proof and constructive algorithm.* Let $z$ be the first record. Conditional on a direction, it fixes the entire orbit in this model. Two predicted records for each candidate site $j$ are

$$z(t-(j-r)),\qquad z(t+(j-r)).$$

Scan installed sites in label order and choose the first for which these words differ. If no such site exists on a legal input, opposite signed translations of $z$ defeat the entire panel. The next circuit repeats the first. Thus comparison with the two predictions suffices. The converse follows by simulating the two reads on the full panel. An arbitrary output is allowed on impossible inputs. The Lean existence proof uses classical selection; [the finite algorithm](check.py) uses no hidden sign, period or train in the choice function. ∎

**Theorem 3 — unbounded separation.** For each $k\ge2$, there is an installed panel of $k$ distinct sites with fixed cost exactly $k$ and adaptive cost exactly two. [Construction](proof/Orders.lean#L88) · [separation](proof/Adaptive.lean#L89). Each fixed proper subset is blind on at least one pair of opposite infinite histories.

*Proof.* Start with sites 2,3 on 12. Keep two certificates: any divisor of $cN$ and all $c$-scaled differences divides $c$; deleting any sensor leaves some divisor $p\mid N$, $p\ge3$, dividing all remaining doubled positions. Grow the ring to $N(N+1)$, multiply old positions by $N+1$, and add site $N$. The first certificate on old differences forces divisibility of $c(N+1)$, then the new differences give divisibility of $cN$, hence of $c$. Old deletion witnesses persist; deleting the newcomer uses $p=N+1$. Apply Theorems 1 and 2. ∎

| Resource | Fixed | Adaptive |
|---|---:|---:|
| Sites available on the hard panel | $k$ | $k$ |
| Distinct sites whose records must be read, worst case | $k$ | 2 |
| Time sufficient without stored histories | $N$ ticks | $2N$ ticks |
| Bits read by those schedules | $kN$ | $2N$ |

The time entries are upper bounds for the given schedules, not optimal serial latencies. The second read presumes switchable observation without disturbing the orbit. This is not a reduction to two permanently installed sensors, nor a constant-bit protocol. If placement is free, **two adjacent sites always work** ([Lean](proof/Distrust.lean#L80)). If the whole panel is blind, switching within it cannot help.

**Why the word emergence needs a qualifier.** A fixed panel can have arbitrarily high irreducible order as a *uniform guarantee*. Yet for every realized train there exists a pair that rules out every opposite explanation. In particular this construction cannot serve as a perfect $k$-out-of-$k$ secret with $k>2$ and both signs having positive probability: a realized positive-mass record at an anchor selects a particular partner, and that pair's joint outcome cannot have positive mass under the opposite sign. We measured neither mutual information nor consciousness.

### Theorem 3b — intervention destroys the adaptive advantage

Change just one rule: at circuit boundaries allow an arbitrary global phase reset of a *single* pulse. Keep one direction for the entire run. Within each circuit the original undriven local rule still applies. A deterministic serial observer chooses one site for the next whole circuit as a function of all preceding records. **No such observer can guarantee the sign, even with its entire infinite transcript** ([noSerial](proof/Reset.lean#L48)). Two adjacent simultaneous records still suffice in any circuit ([concurrent](proof/Reset.lean#L57)).

*Proof.* Fix a policy. Prescribe the same record at every step: one pulse at relative time zero. This prescription determines the successive chosen sites. For each sign in turn, form a phase schedule, in advance, putting the pulse at each selected site at the start of that circuit. The schedule makes the prescribed transcript real. The signs differ but the histories do not. For the concurrent reader, a reset does not change the lag between the two observations taken in the same circuit. ∎

The law is worst-case, not random phase noise. “Reset” means a permitted phase jump, **not** that a jump must occur at each boundary. Even a reader with perfect recall cannot replace co-observation with serial observation under those quantifiers. This countermodel is not an orbit of the globally uninterrupted process.

### Theorem 3c — bounded displacement: two, three, or no guarantee

**Lean model.** Consider a normalized observation channel (not an identification of the physical ring). The reader chooses an initial site *before* learning a fixed regime $p$. Its first record reveals $p$ but no sign. On each move from $i$ to $j$ the reported displacement may be any $y\in R(p,d,i,j)$, where $d$ is the same hidden sign throughout. Sites may be revisited, no switching cost or graph restricts choice, and all successive permitted replies are allowed, with **no cumulative drift constraint**. Assume nonempty site and regime sets, and for the operational reading nonempty reply sets. The Lean implications even allow empty reply sets; the example has none.

Call an ordered move an edge in regime $p$ if the two reply sets are disjoint. Define

$H:\ \exists i\ \forall p\ \exists j:\ (i,j)\text{ is an edge in }p,$
$C:\ \forall p\ \exists i,j:\ (i,j)\text{ is an edge in }p.$

The minimum guaranteed number of **record reads**, including the initial one, is

| Condition | Cost | Reason |
|---|---:|---|
| $H$ | 2 | Start at the common first site, then choose the separating destination. |
| $C$ and not $H$ | 3 | Learn the regime, move to a suitable source, then traverse its separating edge. |
| Not $C$ | No guarantee | There is a regime where every move admits a common reply, indefinitely. |

[Trichotomy](proof/Drift.lean#L105). The formal quantity `solvesIn R m` counts **moves after the first read**, so $m=2$ means three records. For the lower bounds, any fixed first site without the hub property encounters a regime where no second site works. If coverage fails, choose common replies on the actual path of the policy by recursion. The resulting indefinitely extendible common transcript is proved by [badRegime](proof/Drift.lean#L65); in this model it also defines a single infinite transcript. Decision rules and site selection are deterministic. No gain from unbounded computation can separate an identical observation.

**Exact small-drift witness.** Take sites $0,505,636$ on a ring of size $1001$, with unknown regular pulse spacing $p\in\{7,11,13\}$. Set

$ R(p,d,i,j)=\{(d(j-i)+a)\bmod p:\ a\in\{-u,\dots,u\}\}.$

Lean uses a harmless common shift of one in the alphabet. The case $u=0$ requires two records. For $u=1$ the only separating unordered pairs are:

| Spacing | Pair | Site from which no second read suffices |
|---:|---|---:|
| 7 | 505, 636 | 0 |
| 11 | 0, 636 | 505 |
| 13 | 0, 505 | 636 |

Thus $C$ but not $H$. [Full edge table](proof/Thousand.lean#L29) · [three are necessary and sufficient](proof/Thousand.lean#L31) · [clean case](proof/Thousand.lean#L43). With unrestricted phase jumps the two reply sets coincide on every move, so coverage fails. This gives **2 → 3 → impossible** on the same installed panel. Three reads need not use three distinct sites.

**Hand bridge to a regular train.** A circuit record of a regular train on this ring reveals its spacing and one arrival residue $z=(x+di)\bmod p$. Let $x$ change by $a$ between observation circuits. Subtracting consecutive arrival residues gives exactly the displacement above. Conversely any permitted increments can be realized recursively by choosing those shifts. The first absolute arrival is arbitrary on both signs and subsequently each residue is the preceding one plus the increment. A decoder working for all initial arrivals must in particular work at arrival zero. Conversely a displacement decoder ignores the initial arrival. Thus normalized and absolute versions have the same worst-case read count. At the arithmetic level a pair separates exactly when the circular distance of $2(j-i)$ from zero modulo $p$ exceeds $2u$. The normalization argument and arbitrary-$u$ formula are analytic, not extra Lean declarations. The finite [cross-check](check.py) uses absolute arrival pairs for both $u=0,1$ and tests that a collision is possible at **every** first arrival whenever an edge is absent.

## 4. How small can the ring be? (Hand proof)

Put $M=N/\gcd(N,2)$. Theorem 1 is equivalent to the site differences generating the cyclic group of order $M$. Indeed the gcd with doubled differences is $\gcd(N,2)$ times the corresponding gcd with $M$; for odd $N$ a gcd at most two must be one. Failure is equivalent to all sites having one residue modulo some prime dividing $M$.

**Corollary.** For $k\ge3$ an inclusion-minimal solving panel of size $k$ exists on $N$ iff $M$ has at least $k$ distinct prime divisors.

*Necessity.* For each deleted site choose a prime witnessing failure on the remainder. No two can use the same prime: their remainders intersect for $k\ge3$, so a shared residue would contain the entire panel. *Sufficiency.* Partition the full prime-power factors of $M$ into $k$ nonempty groups with products $B_i$. Place site $i$ at $M/B_i$. For a prime in group $i$, exactly that site is not a multiple of the prime. So no prime covers the whole panel in one residue, while deleting any one site permits such a cover. ∎

If $P_k$ denotes the product of the first $k$ primes, the least even $N$ is $2P_k$ and the least odd $N$ is $P_{k+1}/2>2P_k$. Thus the first three minima are 60, 420 and 4620 for orders 3, 4 and 5. The anchor construction and the 60-site example are kernel checked. The general optimal-size corollary is **not** a Lean theorem in this package. A [separate enumeration](evidence/checks.json) checks all 34,220 triples containing zero up to 60 by rotation. At the first size there are 96 that contain zero, not 96 inequivalent geometries.

## 5. Whole records that cannot be trusted

Let $\mathcal F$ be a nonempty family of possible reliable masks, fixed for the observation. Honest sites in the actual mask supply their true $N$ bits; every other record can be arbitrary. No mask label is given.

**Theorem 4 — overlap law** ([Lean](proof/Distrust.lean#L27)). A single decoder exists iff for every $U,V\in\mathcal F$, $S\cap U\cap V$ satisfies Theorem 1 (the empty set fails). A common corrupted observation must agree with both true records on this overlap. Conversely, if opposite orbits agree on it, splice their records to give one admissible report under both masks. ∎

**Hand consequence.** For $b$ arbitrary faulty sites and $h$ marked whole-site erasures, let
$$D(S)=|S|-\max_{q\ {\rm prime},\,q\mid M}\max_a|\{i\in S:i\equiv a\pmod q\}|.$$
This is the minimum number of differing site records for opposite signs: by §4 the largest possible agreement fits a single residue, and by Theorem 1 every such residue can actually be fooled. The necessary and sufficient condition is $D(S)>2b+h$ by deleting up to $h$ differing records and splitting the rest between two corruption sets. With $q_0$ the smallest prime factor of $M$, the best $D$ over panels of size $s$ is $s-\lceil s/q_0\rceil$. Pigeonhole gives the upper bound and consecutive sites attain it for all primes simultaneously. In particular, the irreducible panels have $D=1$: losing any one record destroys the guarantee. The block formula is checked numerically at small sizes; the adaptive theorem does not assume adversarial records.

## 6. Fastest two-site readout when there is just one pulse

Here errors concern individual **bits**, not entire records. The observed order is two labeled bits at each tick. Candidate positive phases at the two sites are $(x,x+a)$ modulo $N$; candidate negative phases are $(y+b,y)$. Each channel has one pulse per circuit. We allow hidden choices $a\in A,b\in B$, fixed in each run, with $0<a,b\le N/2$ and $a+b<N$. Allow at most $e$ bit flips and $h$ marked erasures across the combined prefix of $L$ ticks. Label swapping, insertion, deletion and clock drift are excluded.

Write $L=kN+t$, $0\le t<N$, and

$$D=\min(a+b,N-a-b),\qquad c_0=\min(\max(a,b),D),\quad c_k=D\ (k>0).$$

**Theorem 5 — exact cross-sign distance and deadline.** The minimum binary Hamming distance across $x,y$ for fixed $a,b$ is

$$2k+\mathbf 1[t+c_k\ge N].$$

A common sign decoder works exactly when for **every** allowed pair $a,b$, writing $2e+h=2j+r$ with $r=0,1$,

$$L\ \ge\ (j+1)N-\begin{cases}c_j&r=0,\\0&r=1.\end{cases}$$

*Proof sketch.* One matching channel leaves two mismatched pulses separated by circular distance $D$ on the other. They can both be hidden in the unobserved tail iff it has at least $D+1$ positions; otherwise at least one must show and one can still be hidden. Without a matching channel, each full circuit contributes four mismatches. In the initial incomplete circuit, a zero-distance record without a matching channel requires all four pulse positions in the unseen tail. Fitting each pair separately takes $\max(a,b)+1$ positions. Together with the matched case this yields the first-circuit cut. Distinct-channel tapes with distance at most $2e+h$ admit a common received record, by erasing then splitting disagreements, and only those do. Invert the resulting strict inequality. [Lower bound](proof/Spacing.lean#L75) · [attainment](proof/Spacing.lean#L141) · [deadline](proof/Deadline.lean#L52) · [transfer to actual waves](proof/Deadline.lean#L110). ∎

**Theorem 6 — geometry.** At nominal separation $0\le s\le N/2$ let each sign's possible lags be the integers from $\max(0,s-u)$ to $s+u$. With $h=0$, finite guaranteed time exists iff $u<s$ and $2(s+u)<N$. Otherwise there is a zero lag or two lags summing to $N$. In the feasible case the minimum equals

$$ (e+1)N-\min\{(1+\mathbf 1[e>0])(s-u),\ N-2(s+u)\}.$$

Some feasible spacing exists iff $N\ge4u+3$. One optimizer is $u+\lfloor(N-4u)/3\rfloor$ if $e=0$, and $u+\lfloor(N-4u+1)/4\rfloor$ otherwise. These follow by minimizing the cut over the two endpoint lags and maximizing the smaller of two affine terms over integer placements. [Lag interval](proof/Calibration.lean#L83) · [optimal design](proof/Design.lean#L26). At $u=0$ the wave dynamics give exactly the observed pair. Nonzero $u$ is a lag-menu model, not a derivation for moving hardware.

For $N=12m$, $u=0$, $m>0$, shortest-arc spacing is uniquely $4m$ when clean, and $3m$ when $e\ge1$. Times are $8m$ and $eN+6m$. [Third](proof/Design.lean#L37) · [quarter](proof/Design.lean#L52). An odd number of marked erasures instead makes all feasible synchronized spacings tie by Theorem 5.

**A design reversal.** Both optimal pairs have separations dividing $N$ and at least three. Use a regular train of precisely that spacing. Even an infinite error-free observation on that pair then cannot guarantee direction. [Price of speed](proof/Distrust.lean#L73). On 12 sites, spacing 4 and spacing 3 need 8 versus 9 clean ticks, 20 versus 18 ticks with a single possible substitution, and both fail on the richer class. Optimizing within one world family need not buy identifiability on the next.

## Research status

Theorems 1–6 (including 3b and the normalized 3c) and the seed treatments refer to the listed Lean statements and their immediate combinations. The extremal number theory, counting interpretation, finite implementation, probabilistic observation in §3 and numerical block-distance consequences are separately labeled reasoning or tests. See [scope](SCOPE.md) for reductions and open questions, [verification](VERIFY.md) for the precise audit boundary. No empirical or priority claim follows from successful compilation.
