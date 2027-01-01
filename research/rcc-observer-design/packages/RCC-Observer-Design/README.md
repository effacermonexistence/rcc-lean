# How many observers must be there, and how many must be read?

**Exact budgets for reliable collective decisions with faulty and missing records**  
Ben Bae · Lua (AI collaborator) · Omar AGI · RCC research note

[한국어](REPORT.ko.md) · [Prior-art reductions](REDUCTIONS.md) · [Interactive lab](Lab.html) · [Lean index](INDEX.md) · [Reproduction](VERIFY.md)

## Abstract

Take a binary decision, a fixed unknown world, distinct available tests, and an adversary allowed to replace up to $b$ entire replies and visibly erase up to $h$ others. In a class of tests where each clean reply identifies the world **conditional on its binary label**, we prove a worst-case adaptive upper bound of $3b+h+2$ reads whenever the full panel is sufficient. A three-world obstruction makes this exact. We realize both assumptions on excitable rings of length divisible by four, with no assumption of a fixed number of pulses. For every $k\ge2$ we construct panels of $k(2b+h+1)$ distinct sites: all are required if chosen in advance, yet the worst-case number of reads stays exactly $3b+h+2$. When placement is free, the minimum hardware is $2(2b+h+1)$, achievable at the same read budget when the ring has room. The adaptive bound concerns site records, not bits, processor work or time.

The basic observation problem is [equivalence-class determination](https://las.inf.ethz.ch/files/golovin10dtree.pdf#page=4). The static criterion is a distance test, not a new principle. Our principal research candidate is the exact adaptive bound under the specified response structure, and its joint realization with irreducible static panels. The [reduction audit](REDUCTIONS.md) distinguishes mathematical derivation from priority.

## 1. A test system with no privileged input

World $x\in W$ has answer $v(x)\in\{0,1\}$. Test $i$ returns $c_i(x)$ in an arbitrary alphabet. A finite inventory $S$ contains available tests. The reader chooses an unused test from the transcript; it receives one arbitrary symbol or a distinct erasure marker. The adversary has a total budget of $b$ substitutions and $h$ marked erasures across the execution. The reader never learns which ordinary symbols are false. We require deterministic correctness for every world and allowed transcript. A record does not change between reads. In the abstract list model each entry is consumable once; duplicate labels denote separately budgeted copies. Constructed installations have no duplicates.

Write $D_S(x,y)$ for the number of coordinates disagreeing, and $d=2b+h+1$. Let $Q$ be the least worst-case adaptive read budget, infinite if impossible. Static selection fixes the subset before seeing replies. An inclusion-minimal sufficient panel is called **critical**: deleting any one coordinate defeats that guarantee. This is not minimum cardinality over all placements.

The formal [game](proof/ReadGame.lean) uses only the unread list, accumulated mismatch counts $\ell_x$, remaining erasures $H$ and remaining depth. A world is live if $\ell_x\le b$. A leaf is legal iff all live worlds have the same label; unreachable transcripts with no live world are harmless. A nonterminal node chooses a test before the universal quantifier over replies. Counts for *all hypothetical worlds* are derived from replies, not access to the true world. This extensional tree characterization does not bound the expense of finding that tree.

**Theorem A · feasibility.** The following are equivalent:

1. Some adaptive budget suffices.
2. Reading the full panel in its given order suffices.
3. $D_S(x,y)\ge d$ for every opposite pair.

Indeed, a disputed pair differing on at most $2b+h$ entries admits common replies by erasing and splitting disagreements; a fixed complete reply word also fools any adaptive reader. Conversely a common observation implies that every difference was erased or charged to at least one world. [Fixed decision equivalence](proof/Static.lean#L51) · [availability](proof/Static.lean#L54). Adaptivity changes cost, not existence.

## 2. The adaptive bound

Assume two distinct worlds of the **same** label agree at no more than $a$ entries of $S$. For $a=0$ each test is injective within each label. This is a structural restriction on truth tables, not a presumption that the reader can detect corruption.

**Theorem B · bounded agreement.** If the static criterion holds, then

$$Q\le\min\{|S|,\;a+3b+h+2\}.$$

[Machine statement](proof/Policy.lean#L126) together with Theorem A. The argument below describes a policy, not just a cardinality inequality.

After $t$ unmarked replies maintain for every live pair of opposite labels

$$ t\le a+b+1+\ell_x+\ell_y. \tag{1} $$

If equality holds, call the pair tight. Read an unused site where this pair differs. With no tight pair any unused site works. Stop if all live answers agree.

*Why can a single choice satisfy every tight pair?* For distinct worlds with the same label, at most $a$ of the $t$ entries could have agreed, so $t\le a+\ell_x+\ell_z$. If $(x,y)$ is tight and a third live $z$ shares $x$'s label, substitution gives $\ell_z\ge b+1+\ell_y$, impossible. The other label is symmetric. Thus at tightness only the two competing worlds remain. [Uniqueness](proof/Policy.lean#L22)

*Why is a separating test still available?* For unread inventory $U$, every opposite pair satisfies

$$D_U(x,y)+\ell_x+\ell_y>2b+H.$$

Initially this is Theorem A. A differing position consumes at least one unit of mismatch or one erasure. Identical positions cannot weaken the inequality. Hence live opposite worlds still differ somewhere. [Choice](proof/Policy.lean#L40)

*Why does it terminate?* An unmarked reply increases $t$ by one. A tight pair incurs at least one additional mismatch; other pairs already had integer slack. An erasure leaves (1) unchanged. No discarded world becomes live again. By $a+3b+h+2$ reads there are at least $a+3b+2$ unmarked replies, too many for any live opposite pair. [Transition](proof/Policy.lean#L71) · [erasure](proof/Policy.lean#L94) · [termination](proof/Policy.lean#L109). The earlier full-panel stopping bound is available independently.

## 3. A lower bound that defeats adaptive ordering

Say the system has a **fork** if there are worlds $x,y,z$ with $v(x)\ne v(y)=v(z)$ such that at every available site $x$ agrees with $y$ or $z$. The formal predicate quantifies over the test type; one can restrict the type to available tests. The two opponents need not differ from each other by definition; feasibility forces the nondegenerate case.

**Theorem C · sharpness.** A fork forces $Q\ge3b+h+2$. Together with $a=0$ it gives

$$Q=\begin{cases}3b+h+2&\text{if }D_S(x,y)\ge d \text{ for all opposite pairs},\\
\infty&\text{otherwise}.\end{cases}$$

*Proof.* Give the truthful answer of $x$ for the first $2b+1$ tests. The sum of mismatches of $y,z$ is at most $2b+1$, so at least one is live. The argument also forbids stopping earlier. Against that opponent, $x$ still has all $b$ substitutions and the full erasure budget. At least $b+h+1$ further reads are necessary even if every one separates them: for any live opposite pair with $m$ remaining, winning requires $m+\ell_x+\ell_y>2b+H$. Add the two costs. [Residual lower bound](proof/ReadGame.lean#L71) · [fork adversary](proof/Fork.lean#L12) · [sharp law](proof/Fork.lean#L43).

When $a=0$, each query partitions worlds into singletons and opposite-label pairs, i.e. a partial matching. In the three-world restriction a fork permits only the two tests that distinguish one of the two opponents from the center. The lower bound reduces to this little game. The upper bound has to work for **all** other worlds, not just this restriction. Neither a fork nor the condition $a=0$ is asserted necessary for a particular individual system to have that numerical optimum.

## 4. From observations to installed geometry

Use the [preceding excitable ring](https://github.com/effacermonexistence/rcc-lean/tree/232081ab11481fa6695c3285eda2a2e259b9a7ed/research/rcc-emergent-observer). A resting cell fires next if a neighbor is active. An active cell becomes refractory and then rests. The update is synchronous and undriven. We consider the already established co-propagating orbits on $N\ge3$ cells. Their binary reference train $x$ is nonempty, $N$-periodic and has at least two nonfiring ticks after each firing. Its least period need not equal $N$. An honest record at site $i$ is $x(t-\sigma i)$ over one aligned circuit, with sign $\sigma=\pm1$. Time and orientation labels are shared. The [local rule and propagation](proof/Trains.lean) are inherited. Readouts may be stored or taken in successive full circuits with preserved phase. An erased reply costs one read. A wrong reply may be a full, even perfectly plausible, alternative tape.

For a known sign a record fixes the entire train by rotation. Thus $a=0$. If $4\mid N$, use a positive train of spacing four and opposite trains of the same spacing with phase zero and two. At even sites the first opponent matches; at odd sites the second does. This is the fork. [Conditional reconstruction](proof/RingRead.lean#L11) · [fork](proof/RingRead.lean#L29) · [exact reads](proof/RingRead.lean#L53).

Let $B$ be any list of divisors of $N$, each at least three, such that every divisor of $N$ at least three is divisible by some $q\in B$. Define

$$w_{q,r}(S)=|\{i\in S:2i\not\equiv r\pmod q\}|.$$

**Theorem D · geometry and policy.** For $4\mid N$, $N\ge4$, the following is necessary and sufficient for $m$ reads:

$$m\ge3b+h+2\quad\text{and}\quad \forall q\in B,\ \forall r,\quad w_{q,r}(S)\ge d.$$

[Formal equivalence](proof/DesignLaw.lean#L7). The residue criterion for static sufficiency also holds on other rings. For any opposite pair, the sites of agreement all have one doubled residue modulo the other train's least period, hence modulo a basis divisor. Conversely every such residue admits an opposite pair agreeing on that class, using shifted regular pulses. Thus the minimum cross-sign distance equals the minimum outside count. The Lean proof uses both inequalities ([witness](proof/Residue.lean#L40) and [cover](proof/Residue.lean#L62)), rather than assuming all relevant words are regular.

**Theorem E · minimum installed hardware.** For freely chosen distinct sites under the same hypotheses, installation budget $s$ and read budget $m$ are feasible iff

$$\min(s,N)\ge 2d,\qquad m\ge3b+h+2.$$

For a fork, summing the distances from the center to the two opponents gives at most the panel size, hence at least $2d$ sites are needed. Take $2d$ consecutive sites. Each of the $d$ disjoint adjacent pairs distinguishes every pair of opposite trains, attaining the bound. [Joint design theorem](proof/Economy.lean#L113). This is a minimum for the interface, not a claim that reading two records replaces installing two fault-tolerant banks.

## 5. How large can a minimal coalition be?

**Theorem F · robust separation.** For every $b,h\ge0$ and $k\ge2$ there is a ring divisible by four with $kd$ **distinct** installed sites. The full list is sufficient. Removing any one site destroys static sufficiency, so every proper fixed subset fails. Yet the exact adaptive cost is $3b+h+2$. [Fixed versus adaptive](proof/DesignLaw.lean#L14). The formal parameter is $k-2$.

*Construction.* Start from the parent layout of order $k$ and size $n$, divisible by four. It has (i) an arithmetic span certificate and (ii) a period witnessing each omitted position. Enlarge to a multiple $N$ of $n$ by repeated doubling until $N\ge dn$. Every divisor of $N$ at least three still has a divisor at least three in $n$: the only small-factor problem in a doubling is four, already present. Put copies of the original panel in blocks translated by $rn$ for $0\le r<d$. Each block separates every opposite pair even on the larger ring. Thus distances are at least $d$. For each column the old regular witness is blind outside that column and differs exactly once per block. Deleting a single site reduces that witness distance to $d-1$. These are different cells, not duplicated addresses. [Arithmetic lift](proof/Lift.lean) · [blocks](proof/Array.lean) · [witnesses](proof/Critical.lean).

**Theorem G · upper ceiling.** On any ring with basis $B$, a sufficient critical panel has size at most

$$\max(2,|B|)\,d.$$

[Lean](proof/Ceiling.lean#L64). When the size exceeds $2d$, each modulus has at most one residue with outside count exactly $d$: two distinct such classes would both contain strict majorities. Each indispensable site must lie outside a tight class or its loss would preserve all constraints. Count that union. In ordinary number theory a minimal basis takes every odd prime divisor of $N$ and includes 4 iff $4\mid N$. The latter identification uses elementary prime factorization, not an additional Lean assertion.

**Hand extension · equality at fixed circumference.** Let $M=N/\gcd(N,2)$ have $r\ge3$ distinct prime factors, $R$ their product, and $p_0$ their minimum. The ceiling $rd$ is attained iff

$$d\le (N/R)(p_0-1).$$

Indeed the doubled-residue classes above are exactly ordinary residue classes at primes dividing $M$ (4 corresponds to parity). Equality forces all $r$ outside sets of size $d$ to be disjoint and cover the panel. Translate the heavy residues to zero simultaneously by the Chinese remainder theorem. Every site is nonzero modulo exactly one prime. There are $(N/R)(p-1)$ position choices in the group exceptional at $p$. Conversely choose $d$ distinct positions from each such group. Each zero class has exactly $d$ outsiders, any nonzero class has at most $d$ members, and deleting any member makes a tight constraint fail. This proves the stated iff. **Only the upper ceiling and the concrete example below are formalized here, not this general equality characterization.**

## 6. One exact instance

Take $N=240$, $b=h=1$, $B=(3,4,5)$, $d=4$. Install $6,10,15$ translated by $0,60,120,180$. Here $N/R=8$ and $r=3$.

| Decision | Exact result |
|---|---:|
| Preselect from this menu | All 12 |
| Maximum size of a critical panel on this ring | 12 |
| Minimum installed positions with free placement | 8 |
| Adaptive reads on the original panel or an optimal installation | 6 |

[Single Lean statement](proof/DesignLaw.lean#L55) with [Theorems A and D](proof/DesignLaw.lean#L7). Exhaustion of all 4,096 subsets of this installed menu found exactly one sufficient subset. This enumeration itself does not establish the maximum over all placements; Theorem G does. In the [offline lab](Lab.html), the default reads 6, 10, 15, 66, 75, 135. One answer is wrong and one is erased. The last query resolves the sign. A different transcript can need a different final site.

## 7. What is and is not established

The result separates installation size, number of records read per run, and cost of the ordering policy. Adaptivity is not additional true information: it avoids reading every possible discriminator on every run. For $k$ large the read advantage is unbounded in **records**. Meanwhile $N$ can grow considerably, and a record contains $N$ bits. The policy's combinatorial computation and worst-case wall-clock latency are unpriced. This is neither statistical synergy nor an empirical result about agents.

[Countermodels](proof/Limits.lean) show that eliminating the agreement restriction permits unbounded query cost even with no corruption, and eliminating the fork permits the smaller repetition threshold. Unknown between-circuit phase resets violate the fixed-record assumption ([serial impossibility](proof/Reset.lean#L48)). No adversarial clock drift theorem follows from the damage budgets. See [reductions](REDUCTIONS.md) for the exact model comparisons and [reproduction](VERIFY.md) for evidence scope.
