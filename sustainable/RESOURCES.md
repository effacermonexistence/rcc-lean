# Sharp resource laws, changing utility and verifier feedback

**RCC v1.8.0 · Ben Bae · Lua (AI collaborator) · Omar AGI**

These are the proof details for the resource models. The clock counts *distinct, genuine, safe, verified transitions admitted as improvements*. A failed evaluation, rejection, duplicate or idle interval has zero yield. The numerical laws are conditional on the supply of eligible transitions and the stated resource accounting. They neither certify arbitrary candidates nor infer the number of trustworthy bits from the number of bits transmitted.

**Reading the proof status.** Linked Lean names refer to integer statements under `RCC18`. The transfer to real limits, variable-cost slope formula, finite LP certificate existence, growth tables and optimization over designs are hand proofs here. No classification below assumes a deployed model has the inputs of a theorem.

## 1. What a rate certificate means

Let $N(0)=0$, with $N(t)$ finite, nondecreasing and integer-valued in physical ticks. Ties count multiple, serially ordered completions, not an infinite chain at one time. Put $N(T)=N(\lfloor T\rfloor)$ between ticks. For $p\ge0,q\ge1$, [`Resource.Sustains`](lean/VResource.lean) says

$$
 \forall k\in\mathbb N\ \exists T_0\ \forall t\ge T_0:
 \quad kpt\le kqN(t)+t .
$$

For $k,t>0$ this is the eventual cut $N(t)/t\ge p/q-1/(kq)$. As $k\to\infty$ the tolerances shrink to zero, so the predicate is equivalent to $\liminf N(t)/t\ge p/q$, including equality and infinite liminf. The $k=0$ clause is vacuous. The step interpolation has the same liminf by bounding the ratio between $N(t)/(t+1)$ and $N(t)/t$. Rational cuts determine the extended real rate by density. A proof for *one* clock at all rational cuts yields attainment, whereas different clocks for all strict cuts only give a supremum. Random processes require specifying whether the cut is pathwise, almost sure or applied to a mean.

## 2. Independent bankable rows and renewable slots

Take a finite family of nonnegative, integer-scaled per-update demands $c_j$, supplies $b_j$ per tick, finite opening reserves $a_j$ and common startup delay $d$. Examples are acquisition of independent facts, bits on a specified link, processor work, generated eligible units and quota for checking. Units on different rows need not coincide. For the *exact* model, tokens can be saved, the chain may be prepared ahead, all necessary tokens suffice, the only renewable constraints are those below, and every eligible transition is available when paid for. A row such as $c_j=1,b_j=V$ represents a bankable quota, not non-storable server time. For a mere lower bound on the actual cost, use only the converse.

With all charges due at completion, the budget is
$c_jN(t)\le b_j(t-d)_{+}+a_j$. Additionally each job occupies one fixed lane for $L$ consecutive slots ending at completion. At most $H$ lanes can be installed; each reserves $m$ working-memory units from a budget $M$. Thus $P_\star=H$ for $m=0$, otherwise $P_\star=\min(H,\lfloor M/m\rfloor)$. **The maximum is attained** and equals

$$
 R_\star=\min\left(\{b_j/c_j:c_j>0\}\ \cup
 \{P_\star/L:L>0\}\right),\qquad \min\varnothing=+\infty.
$$

The lane term is omitted for $L=0$; zero duration does not imply a free compute or information row. A positive charge with zero supply gives zero rate even with a finite opening reserve. A permanently unbounded *bank* removes that row rather than contributing a finite constant. An independent bottleneck still applies.

**Converse.** Divide each positive row by time, or use [`Resource.cut`](lean/VResource.lean): if $cp>qb$, then $cp\ge qb+1$. The cut at $k=c+1$, multiplied by $c$, and the budget $cN(t)\le bt+a$ give $kt\le qak+ct$ eventually, impossible. This handles additive reserves without interchanging a supremum and a limit. For lanes, in slot $[s,s+1)$ the active job indices are exactly $[N(s),N(s+L))$. Hence

$$
 N(t)=0\quad(t<L),\qquad N(s+L)-N(s)\le P\quad(s\ge0).
$$

Conversely, these conditions suffice: assign index $i$ to $i\bmod P$. The active indices are consecutive, so none collide. For $P=0$ all active sets must be empty. Iteration yields $N(t)\le P\lfloor t/L\rfloor$ for $L>0$. This is the stationary slot bound. A weaker cumulative test $LN(t)\le Pt$ alone fails: two completions at tick four and none elsewhere pass it with one lane of length two, but overlap. See [`Latency.occupancy`, `prefixBound`, `areaInsufficient`](lean/VLatency.lean).

**Construction.** For every target $r=p/q$ satisfying $c_jp\le qb_j$ and $Lp\le qP$, use

$$
 N(t)=\left\lfloor p(t-D)_+/q\right\rfloor .
$$

At $D=\max(d,L)$ all rows fit and no completion comes too early. Any $L$-tick window gains at most $\lceil Lp/q\rceil$ jobs, so cyclic coloring works. This same construction at $D=d+L$ even permits *prepayment at start*, $c_jN(t+L)\le b_j(t-d)_{+}+a_j$. This stronger convention implies the original constraints by monotonicity. In either case $pt-qN(t)\le pD+q$, sufficient for the cut. A finite nonempty set of positive denominators supplies a rational minimizing row. If there is no bound, $N(t)=t^2$ realizes infinite liminf with finitely many jobs at each finite time. See [`Resource.beatRate`, `target`, `maximum`, `noCharge`](lean/VResource.lean) and [`Latency.joint`, `startJoint`, `instant`](lean/VLatency.lean). For nonnegative real rates with the same linear budget interpretation the floor construction works directly with $r$ in place of $p/q$ (hand extension).

**Inverse.** At fixed design and target $r$, the integer supply minima are $\lceil c_j r\rceil$ and the least lane count $k=\lceil Lr\rceil$; require $H\ge k$ and $M\ge mk$. These are simultaneously sufficient, not separate best cases. With fixed $P$ and $r>0$, the greatest allowed integer duration is $\lfloor P/r\rfloor$. See [`Resource.minimum`, `inverse`](lean/VResource.lean) and [`Latency.provision`](lean/VLatency.lean). For example, at $r=3/2$, charges $(1,2,5)$, $L=3,m=4$, the least supplies are $(2,3,8)$, five lanes and twenty workspace units; four lanes fail even with surplus compute. The model does not count persistent state in workspace.

**Prior reduction.** The independent row law is scalar accounting plus rounding. Lane feasibility is interval coloring: jobs are vertices, overlapping intervals are adjacent and maximum simultaneous occupancy is clique size. This is a special case of established finite interval coloring; the explicit modulo witness here is uniform on the whole schedule. See [Carlisle & Lloyd, *On the k-coloring of intervals*, §1 and Theorem 1](https://graal.ens-lyon.fr/~abenoit/algo09/k-coloring.pdf). No optimality claim is made for heterogeneous durations, adversarial presentation out of temporal order, or serial dependencies. The [v1.7 FIFO tandem](../endogenous/lean/ETiming.lean) already proves period $\max(p,x,y)$ for arrivals of period $p$ and pipelined stages of durations $x,y$. By contrast, if the next job cannot start until both stages finish, the service cycle is $x+y$: their intervals are disjoint and contiguous execution attains the sum. Processor-work credits alone ignore this distinction.

## 3. Irregular production, reuse and a sharp asymptotic inverse

Let $H(t)$ now denote a nondecreasing, finite ceiling on the number of available opportunities, $H(0)=0$. Consider a fixed prefix chain with arbitrary nondecreasing cumulative demands $W_j(n)$, $W_j(0)=0$, and nondecreasing credits $B_j(t)$. No change of mix, spoilage, separate release times for *spending* credits, or branch-specific downstream state is permitted. Define

$$
 X(t)=\max\{0\le n\le H(t):\forall j,\ W_j(n)\le B_j(t)\}.
$$

All earlier affordable prefixes remain affordable. Thus $X$ is a clock, meets every budget and dominates every eligible clock at every horizon. This is an exact finite-horizon optimum *and* a single liminf optimizer. A finite search over $0,\ldots,H(t)$ suffices given decidable row tests. [`Resource.allHorizons`, `profile`](lean/VResource.lean) prove this for any Boolean test persistent in time; the physical interpretation of a skipped prefix additionally requires that intermediate work can be performed within that budget. No test of future feasibility is required. For a prescribed $N$ without lanes the least cumulative credits are exactly $W_j(N(t))$, provided $N\le H$. With inputs due at start, use $W_j(N(t+L))$ and impose the lane test above.

For completion ceilings, [`System.fillRate` and `optimum`](lean/VSystem.lean) explain the composition with lanes and the separate full-tree channel. For a ready-at-start ceiling $X$, replace it by $X((t-L)_+)$; the finite shift preserves liminf. At positive $L$ the pointwise fastest completion schedule under this shifted ceiling obeys

$$
 Y(t)=0\ (t<L),\qquad Y(t)=\min(X(t-L),Y(t-L)+P)\ (t\ge L).
$$

It is nondecreasing by induction, fits occupancy, and dominates every competing clock by the same recursion. The rate is exactly $\min(\liminf X(t)/t,P/L)$. Indeed for any nonnegative strict lower rate $r$ there is a finite $A$ with $X((t-L)_+)\ge rt-A$ for all $t$; enlarge $A$ for the initial $L$ slots. Induct using $P\ge rL$. If the upper rate is zero the idle clock suffices. Distinguish these statements about rate from exact deadlines. In the full-tree case the sender and source assumptions of the transport theorem are additional, not consequences of row feasibility.

### Average costs can oscillate

**Hand corollary.** For finitely many such rows with credits $a_j+b_j t$, remove each $b_j=0$ row if $W_j(n)\le a_j$ for every $n$; otherwise it blocks all sufficiently long prefixes, giving zero rate. Write $\bar c_j=\limsup_n W_j(n)/n$ for the remaining rows. Then

$$
 R_\star=\min\left\{\liminf H(t)/t,\ \min_j b_j/\bar c_j,\ P/L\right\},
$$
with absent constraints omitted and $b/0=\infty,\ b/\infty=0$ for $b>0$.

**Proof.** An unbounded clock has first hitting times $T_n=\min\{t:N(t)\ge n\}$. Then $\liminf_t N(t)/t=1/\limsup_n T_n/n$. For the upper bound on the liminf, evaluate just before $T_n$, where $N(T_n-1)\le n-1$; for the lower bound use $t<T_{N(t)+1}$. Both indices diverge by local finiteness and unboundedness; reciprocal conventions include zero and infinity. Each $T_n$ is at least $(W_j(n)-a_j)/b_j$, which proves the converse even when completions jump. For any finite $r>0$ strictly below all cuts, eventually $\lfloor rt\rfloor\le H(t)$ and $W_j(\lfloor rt\rfloor)\le b_j t$ on every remaining row by the limsup inequalities. Thus the *same* maximal $X$ supports all strict lower rates. Apply the lane result. Bounded $H$ or a finite blocked prefix yields zero directly. ∎

For a stream charging one token only at perfect-square indices, $W(n)=\lfloor\sqrt n\rfloor$, a constant input rate of one permits $N(t)=t^2$ if other constraints allow. For one reusable fact, $W(n)=1$ for $n>0$: zero continuing input suffices after a one-token seed. Without that seed and without a permitted observation, zero supply fails even though $\bar c=0$. Consequently the infimum supply over continuously variable $b>0$ can be zero without being a minimum. For $W(n)=n^2$, linear supply $b t$ permits at most $\lfloor\sqrt{bt}\rfloor$ updates with zero reserve. Inserting a free job between each pair of charged jobs changes the bill to $\lfloor n/2\rfloor^2$ (charged jobs at even indices); throughput still vanishes despite infinitely many zero marginal charges.

These elementary inverse-count arguments do not identify an empirical cost function. Delayed source facts must be reflected in availability; unused physical bandwidth is not a stock of future channel uses. See the [v1.7 list bound](../endogenous/lean/EFrontier.lean) for one source of genuine bit charges: a full set of $2^{hn}$ possible answers on one view at horizon $n$, one final batch report, and no residual ambiguity require $hn$ truthful report bits. This does not supply an online encoder.

## 4. Coupled modes, batching and open boundaries

Let a finite menu have nonnegative rational supplies and costs, columns $A_{\cdot i}$ of consumptive costs, nonnegative integer yields $u_i$ and per-tick supplies $b$. One execution of mode $i$ yields $u_i$ distinct verified improvements, not $u_i$ copies of a single state. **Assume** arbitrary feasible mixtures can be executed at block boundaries, with no switch costs, incompatibilities, hidden order restrictions or renewable bottlenecks outside the rows. The cumulative mode count $x(t)$ is coordinatewise nondecreasing, starts at zero, and satisfies $Ax(t)\le bt$. The output count is $u^\top x(t)$.

For this model the exact optimum is the packing value

$$
 \max_{z\ge0,Az\le b}u^\top z
      =\min_{y\ge0,A^\top y\ge u} b^\top y
$$
when finite. If a positive-yield column is zero, its cumulative count can be $t^2$, giving infinite rate. Otherwise the optimum is finite because every positive-yield variable has a bound from some row. Delete zero-yield variables or set them to zero. For any feasible mixture $z$, the nondecreasing path $x_i(t)=\lfloor tz_i\rfloor$ meets the budget by nonnegativity and achieves the objective asymptotically. Conversely $x(t)/t$ is feasible at each $t>0$. Thus the reduction also works for nonnegative real data, where the bounded positive-yield box is compact and the objective is continuous. The inverse at target $r$ is the upward closed region $\{b:\exists z\ge0,\ Az\le b,\ u^\top z\ge r\}$, not the coordinate-wise minima of different recipes.

**Checked certificate argument.** Given integer $x,w\ge0$, $q>0$ with $Ax\le qb,\ A^\top w\ge qu,\ u^\top x=b^\top w$, run $x\lfloor t/q\rfloor$ by time $t$. This fits every row and gives rate $u^\top x/q$. For any competitor, even one with no limiting mixture,
$qu^\top x(t)\le w^\top Ax(t)\le t w^\top b$.
This is the matching upper bound. [`Portfolio.primal`, `price`, `dual` and `sharp`](lean/VPortfolio.lean) prove these steps by finite summation, clearing denominators. Use one entry per mode and per row; `price` also accepts certificates supported on a subset of rows. The hypotheses are arithmetic certificates, **not** assumed optimality.

**Why certificates exist (hand proof).** Assume rational costs and supplies, scaled per row to integers. Introduce a scalar $s$ with $s-u^\top z\le0$, alongside $Az\le b,-z\le0$. Eliminate the $z_i$ one at a time by pairing every lower bound with every upper bound, keeping inequalities not involving the eliminated variable. This is exact: choose any point between the greatest lower and least upper bound, allowing a missing side; if both sides are absent take zero. Rational input leaves rational inequalities by nonnegative weighting and addition. The resulting finite one-dimensional system is nonempty (zero works) and bounded above in the finite case. Its least upper constraint yields a rational optimum $s_\star$, attained by rational back substitution. That constraint is a nonnegative rational combination of the original rows. Normalize its coefficient on $s$ to one. The multiplier of $s-u^\top z\le0$ must be one, so the other multipliers $y,\lambda\ge0$ satisfy $A^\top y-\lambda=u,\ b^\top y=s_\star$. Clearing a common denominator gives exactly the certificates above. The same projection with target fixed computes the feasible budget inequalities. Continuous Pareto points are the nondominated boundary; for finite menus of hard design choices take the **union** of their feasible sets and discard dominated points. Convexifying across incompatible designs would be an extra assumption.

This is linear programming, not a stronger duality theorem. For a formal prior compare [Thiemann, *Duality of Linear Programming*, §3](https://isa-afp.org/browser_info/current/AFP/LP_Duality/document.pdf): include $-z\le0$ as extra rows to translate the equality-form dual into the covering inequalities here. The finite-block implementation uses bankability and arbitrary ordering, not LP duality alone. The imported Lean environment does not depend on the Isabelle development.

**Counterexample to independent minima.** Methods $(1,3),(3,1)$ have unit yield and unit supplies. Pricing both resources equally gives $4N(t)\le2t$; one of each method every four ticks attains $1/2$. Taking each coordinate's cheapest method separately would incorrectly give one. The inverse frontier at rate $r>0$ is the line segment between $(r,3r)$ and $(3r,r)$: scale any surplus yield down to $r$, then vary the fraction using the first method. Equivalently require $b_1,b_2\ge r,\ b_1+b_2\ge4r$. See [`Resource.coupled`](lean/VResource.lean) for the exact rational cuts with both supplies equal to one. At fixed reliability, only modes passing its *joint* risk specification are allowed; mixing two individually acceptable policies need not preserve a lifetime risk bound. A bound on a per-step hazard is not a perpetual additive resource allowance.

**Unattained supremum.** Require a one-time, irrevocable choice $k\in\mathbb N$ with $(k+1)N(t)\le kt$. This is an amortized contract, not a requirement to emit complete batches. Then $r$ is feasible as a lower cut iff $0\le r<1$: each fixed $k$ gives at most $k/(k+1)$, attained by the floor clock, and the ratios tend to one. For $p/q<1$ take $k=p$. This is [`Portfolio.openBoundary`](lean/VPortfolio.lean). If only complete batches are allowed, $N(t)=k\lfloor t/(k+1)\rfloor$ gives the same limits. If switching is allowed, use consecutive batches of sizes $1,2,\ldots$, each costing one tick more than its size: after $k$ batches $k(k+1)/2$ jobs have cost $k(k+1)/2+k$ ticks, and the next unfinished block has length only $k+2$. The entire ratio tends to one. The quantifier on $k$ matters.

The sets of **guaranteed lower cuts** are downward closed by definition. For the independent row model every exact intermediate rate is also achievable by thinning to a floor clock. Exact rates need not be downward closed for arbitrary policies: if the only allowed clocks are idling forever or mandatory one-per-tick operation forever, the set is $\{0,1\}$.

## 5. Utility, progress and memory

Use $S_i$ for the chain of admitted states, with a fixed invariant $J$ and an improvement relation evaluated before adoption. Proposed transitions can be checked without becoming part of the chain. An application counting deployment must also require installation and observable preservation of $J$; the resource models identify adoption and completion only where stated. A checker can accept a broader task set without raising a distinct task utility; safety can improve by reducing risk while capability stays fixed.

**Thresholds.** For $U_{i+1}\ge U_i+\varepsilon_i$, summing to $n=N(t)$ gives
$\sum_{i<n}\varepsilon_i\le U_n-U_0$. If $U\le K$ and $\varepsilon_i\ge d>0$, at most $\lfloor(K-U_0)/d\rfloor$ improvements can be counted. A divergent minimum-gain sum similarly bounds the number on a capped chain. If increments can be freely selected at their positive minima and their series fits below the available utility headroom, the scalar chain $U_n=U_0+\sum_{i<n}\varepsilon_i$ shows the cap alone is no obstruction. Convergence of minima does not guarantee that such physical states exist. For a fixed relative factor $a/b>1$ and positive starting utility, $b^nU_n\ge a^nU_0$; a cap gives $n\le\log(K/U_0)/\log(a/b)$. A zero initial value alone supplies no positive relative step.

For unbounded utility, suppose the actual gain charged to a budget is $U_n-U_0\le bt$, not merely $n\le bt$. Then the sharp count rate at positive threshold $d$ is $b/d$; choose $U_n=dn$ and $N(t)=\lfloor bt/d\rfloor$. If all rates are measured per tick, a budget of six permits six steps of size one or two of size three; both have gain rate six. See [`Gain.account`, `fixed`, `bounded`, `compound`, `costOfThreshold`](lean/VGain.lean) for the integer/cross-multiplied forms.

**Arbitrarily small improvements.** Take $U_n=n/(n+1)$. Its positive increments are $1/((n+1)(n+2))$. Even at $N(t)=t^2$ the total gain per unit time tends to zero because $0\le U_{N(t)}/t<1/t$. This contrasts infinite count throughput without a per-update resource floor with zero count throughput under a fixed positive improvement threshold and bounded utility. [`Gain.shrinking`, `tinyStep` and `flatGain`](lean/VGain.lean) prove the integer identities and eventual inequalities.

**Partial orders.** If both integer coordinates are nondecreasing and at least one increases strictly at each step, their sum increases by at least one. Caps $B,C$ give at most $B+C-X_0-Y_0$ updates. The initial-to-final segment may trade along a different frontier if one allows deterioration in one coordinate; a cycle then need not be genuine progress. See [`Gain.pareto`](lean/VGain.lean). For an arbitrary strict partial order, transitivity and irreflexivity prevent repeats. If all complete states of the realized chain must be distinguishable by one fixed $M$-bit alphabet, then **exactly**

$$
 n+1\le 2^M
$$

is necessary and sufficient for such a representation through $n$ steps. Necessity is injection; sufficiency assigns indices $0,\ldots,n$. Thus constant *complete-state* memory forces zero sustained strict progress. This is storage for a lossless label on the realized chain, not storage for a decoder, all possible worlds, a history log or a computable transition function. [`Gain.distinct`, `bitFloor`, `finiteState`](lean/VGain.lean) use [v1.7 finite packing](../endogenous/lean/EClasses.lean). A fixed verifier workspace plus growing external state does not satisfy the fixed complete-state premise.

## 6. Improving a verifier without assuming its conclusion

In [`Feedback.Run`](lean/VFeedback.lean), $n=N(t)$ determines next-tick service $v(n)\in\mathbb N$. Jobs are prefix compatible, can be prepared as a batch, and each admitted job delivers exactly one unit of progress. Let $0\le N(t+1)-N(t)\le v(N(t))$. Gains cannot be spent again within the tick that produced them. The work-conserving path is $F(0)=0,\ F(t+1)=F(t)+v(F(t))$.

**Exact feedback frontier.** If $n\mapsto n+v(n)$ is nondecreasing, induction gives $N(t)\le F(t)$ at every horizon. If $v$ itself is nondecreasing,

$$
 R_\star=
 \begin{cases}
 0,&v(0)=0,\\
 \sup_{n\ge0} v(n),&v(0)>0 .
 \end{cases}
$$

A zero initial service traps every path at zero. Otherwise $F(t)\ge t$ by induction, so after tick $n$ the service per tick is at least $v(n)$. Hence $F(t)\ge v(n)(t-n)_+$, giving *all* the lower cuts on this one path. No path exceeds the supremum. For integer service, a finite supremum occurs at a finite level. Equivalently $p/q$ is feasible iff $p=0$ or $v(0)>0$ and some $qv(n)\ge p$. See [`Feedback.horizon`, `deadSeed`, `lastLower`, `frontier` and `unlimited`](lean/VFeedback.lean). No effective decision procedure for testing unboundedness of arbitrary programs is asserted.

Without monotonicity, greedy can fail: let $v(0)=v(1)=2,\ v(2)=0,\ v(n)=1$ thereafter. The greedy path stalls at two. Choosing $0,1,3,4,5,\ldots$ sustains one. Conversely $v(n)=n+1$ gives $F(t)=2^t-1$. Every update is served, but service accelerates too. An unrelated fixed positive charge against linear supply still blocks unbounded rate. See [`Feedback.greedyFails`, `exponential`, `explosive`, `obstruction`](lean/VFeedback.lean).

**Trust boundary.** Level $n$ accepts $(x,y)$ iff $x\le n$ and $y=x+1$. Its upgrade gate checks $0<k\le n+1$ for the syntactically specified transition to level $n+k$. The successor preserves all previous acceptances, covers a new task and still accepts only true answers. A separate batch predicate checks $k>0,\ m=n+k$; it does **not** check the service constraint $k\le v(n)$, which the schedule must satisfy separately. For an accepted batch, every intermediate one-step upgrade is legal and every intermediate checker sound. Under **one call per summary**, $t$ calls may certify $2^t-1$ individually indexed transitions of this deterministic chain. The summary is not permission for a different program or evidence of independent work on each step. See [`Feedback.sound`, `upgrade`, `batchSound` and `onePerTick`](lean/VFeedback.lean). In bit accounting, the exponentially growing indices have order $t$ bits at tick $t$; elementary binary addition/comparison on each summary costs $O(t)$ bit operations and thus $O(t^2)$ cumulatively. This upper bound is a hand algorithm, not a fixed physical clock guarantee. Explicitly emitting every step would cost at least one output unit per step. Soundness here is relative to a fixed external specification and proof of a schema. It does not derive global consistency of an arbitrary stronger logic.

**What dynamics alone can fit.** For every strictly increasing integer clock $F$ starting at zero, set $j(n)=\max\{i\le n:F(i)\le n\}$ and $v(n)=F(j(n)+1)-F(j(n))$. Then $j(F(t))=t$, and induction recovers that clock exactly as the greedy path. This is [`Feedback.stageRecovers` and `realize`](lean/VFeedback.lean). It is a capacity design, not a prediction or an explanation of where computation comes from. A finite search is executable for computable $F$; its implementation cost need not fit one tick. A computable clock with repeated values can instead be served by the time-indexed offers $F(t+1)-F(t)$. An entirely free function for future capacity makes observed acceleration non-identifying.

## 7. Acceleration: distinguish cumulative quantities from peak supply

The table is a hand consequence for **particular regular representatives**, not derivative estimates from a $\Theta$ class. Round $f(t)$ down to obtain an integer completion clock, suppress early jobs through a fixed startup if needed, and take the horizon $T\to\infty$ through integers. Scale by fixed positive constants. For the exponential functions one may subtract $f(0)$ and suppress completions before tick $L$, retaining the tail. The columns are:

* **Bill**: least cumulative supply by $T$, separately for any one of trustworthy information, transmitted bits, compute or verification work, *if* its demand per job is fixed and positive, bankable and due at completion. It also gives the number of completed service units when service is measured in jobs.
* **Peak**: order of the greatest increase in a single tick through $T$, hence the peak of non-bankable just-in-time service. It also gives the least installed lanes for jobs through $T$ with fixed positive integer duration $L$, and the order of workspace for fixed positive memory per lane.
* **Label bits**: minimum fixed, injective representation on that realized strict-progress prefix. Do not add or substitute this for unrelated verifier storage requirements.

| Representative $f(t)$ | Bill | Peak | Label bits |
|---|---:|---:|---:|
| $t$ | $\Theta(T)$ | $\Theta(1)$ | $\Theta(\log T)$ |
| $t\log(t+1)$ | $\Theta(T\log T)$ | $\Theta(\log T)$ | $\Theta(\log T)$ |
| $t^\alpha,\ \alpha>0$ | $\Theta(T^\alpha)$ | $\Theta(1+T^{\alpha-1})$ | $\Theta(\log T)$ |
| $\exp(\alpha t),\ \alpha>0$ | $\Theta(e^{\alpha T})$ | $\Theta(e^{\alpha T})$ | $\Theta(T)$ |
| $\exp(\exp(\alpha t)),\ \alpha>0$ | $\Theta(e^{e^{\alpha T}})$ | $\Theta(e^{e^{\alpha T}})$ | $\Theta(e^{\alpha T})$ |

**Derivation.** The bill is $cN(T)$; for nonconstant cost replace it by $W(N(T))$ exactly. A fixed positive start lead instead requires $W(N(T+L))$ by $T$ for the infinite schedule. This shift need not preserve the order of a double exponential. Single-tick differences of the first three profiles are bounded by the corresponding derivative supremum plus one from rounding, with the first tick handled separately. For increasing derivatives, a lower bound follows from cumulative growth divided by $T$; when the derivative decays, one nonempty tick suffices for the peak. The exponential last-step ratio is a constant less than one when read backwards; the double exponential ratio tends to zero. Thus their last differences have the displayed orders. For a schedule truncated after $T$, the maximum width-$L$ count is between the largest one-tick count and $L$ times that count. This proves the peak assertion by interval coloring. The final column is $\lceil\log_2(N(T)+1)\rceil$. A different clock in the same growth class can have larger peaks: e.g. hold $2^{\lfloor\log_2 t\rfloor}$ between powers of two. Its growth is linear but its peak is of order $T$.

For the original full-tree deadline channel, finite preamble and anticipatory access to a sufficiently informed source give a necessary $n-O(1)$ bit count by stage $n$ and a sufficient specific schedule $n+O(\log(n+1))$ by [`Time.ceiling`](lean/VClock.lean) and [`Boundary.witness`](lean/VBoundary.lean). These explain the leading order of a corresponding cumulative **wire** column, not the admissibility of every bit calendar of the same order. An external observation rate of zero is compatible with a sufficient internal source; it is not compatible with fresh independent ambiguities that only outside measurements resolve.

A finite-time singularity would require infinitely many distinct completions on a bounded interval; these clocks exclude it. If that condition is intentionally removed, times $1-2^{-n}$ for $n\ge1$ accumulate at one. The example cannot fit a finite cumulative budget with a strictly positive per-job floor, a finite lane pool with positive minimum duration, or a finite complete-state alphabet with strict progress. Vanishing costs alone do not remove the other two obstructions.

### Interpretation and reduction check

The mathematical reductions have high confidence *within their stated models*: prefix inversion, telescoping, counting, ordered recurrences, finite packing and interval coloring suffice. The contribution of this part is a set of matched, auditable constructions and explicit distinctions between models, not a claim of priority for their underlying mathematics. The assumptions most likely to reverse a conclusion are lost credits, unavailable source truth, nonconstant proof work, hidden serial dependencies, mutable objectives, unsound upgrades and omitted storage or output costs. Application to a real system requires their measurement and a validated link from each eligible transition to actual improvement.
