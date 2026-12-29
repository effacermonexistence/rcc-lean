# What remains after reduction? · RCC v1.8.0

**Verdict.** The throughput formula is not a new channel-capacity theorem. Once the
pipeline, costs and clock are specified, much of it reduces to counting, linear
programming or queueing. The strongest questions for a priority challenge are
narrower: an **effective choice of a transmitting stream** at prescribed
deadlines, and the exact **uniform-window** characterization for the particular
unequal-radix tree. Even the latter has a short reduction to earlier RCC
mathematics. Neither is a claim of first discovery.

This is a literature and mathematical comparison, not a machine check of the
literature, human refereeing, or a claim about deployed systems. The reductions
below are by hand. For each family the statement includes its hypotheses; the
comparison specifies the attempted map, what follows, what additional work is
needed, and a test that breaks an overstrong inference. Confidence concerns
the stated reduction, **not** the probability of historical priority.
On the [repository scale](../prior-art/ORIGINALITY.md), N1–2 means known
mathematics or direct consequence, N3 a model-specific synthesis, N4 a
provisional candidate for independent scrutiny. No N5 assignment.

## 1. Which transport theorem is being compared?

Write $P_n=3^{\lfloor n\log_3 2\rfloor}$, $b_i=P_{i+1}/P_i$, $d_0=0$,
$c_i=d_{i+1}-d_i\ge0$, $r_i=2^{c_i}$. Here $d$ counts cumulative **received**
whole bits by the prescribed deadlines, excluding the initial message of
cardinality $K$. Decisions are irrevocable, all paths of this product tree
must be served, and the channel is noiseless. Unless specifically restricted,
the sender may see the full required path in advance. No charge for
time-indexed codebooks is implicit in these mathematical comparisons.

### A. The packet recursion, source cut and irregular clocks

**Statement.** For the full tree and the v1.7 fixed sender observation, one
truthful full-world helper label from an alphabet of size $m$, and a fixed
$K\ge1$, indefinite exact decoding is equivalent to both (i) at most $m$ target
paths per observation cell, and (ii) $u_0=K$,
$u_{i+1}=\lfloor r_i u_i/b_i\rfloor\ge1$ at every step. For a finite
horizon apply the cell bound to prefixes and stop the recursion there.
See [packets](lean/VPulse.lean) and [clock comparison](lean/VClock.lean).

**Reduction succeeds.** At the sender, join worlds with the same observation
and different required answers. Each cell is complete multipartite, so the
largest number of parts is the chromatic number: take one vertex per part
for a clique, and reuse colors across cells. This is the elementary special
case of [Witsenhausen's zero-error side-information problem](https://doi.org/10.1109/TIT.1976.1055607)
already used in [v1.7](../endogenous/PRIOR.md). After that choice the sender
knows the path. A terminal slot demand of one pulls back through step $i$
as $x\mapsto\lceil b_i x/r_i\rceil$; its comparison with $u_i$ is exactly
the forward floor test. This is the homogeneous specialization of
[Tree.exactCost](../stream/lean/TreeSlots.lean), with the coherent infinite
passage of [ECoherent](../endogenous/lean/ECoherent.lean). Allowing radix one
makes zero-delivery intervals legitimate, not negative numbers of bits.

[Nairne, §3](https://arxiv.org/pdf/2204.03983#page=8) uses the same ceiling
operation at ordered branching events. Reverse a **finite list of pairs** to
compute our initial cost from that iteration. Do not reverse one infinite
list: for pairs $(1,2),(3,2)$ starting at one, forward gives two, backward
one. The embedding obstruction in Theorem 5 has additional geometric and
target-branching hypotheses. It is not required here.

**Limit.** One-shot [Shannon zero-error coding](https://homepages.cwi.nl/~schaffne/courses/infcom/2014/Shannon_zeroerror.pdf)
gives exactly the disjoint-support test for conflicting messages; a noiseless
terminal block gives $P_n\le K2^{d_n}$. It misses nesting: $d_n=n$, $K=1$
passes this count everywhere and fails as a stream. [Ahlswede et al.,
Theorem 1](https://pdos.csail.mit.edu/archive/decouto/papers/ahlswede00.pdf)
identifies the multicast rate region by flows for a common source.
Independent noiseless links to the same receiver multiply the number of
letters, but multicast block cuts do not impose all intermediate decoding
partitions. Two copies of the same bit are not two free letters.
**High confidence, N2–3:** arbitrary-packet implementation of earlier machinery,
not a new flow or compactness theorem.

### B. Series criterion: where it transfers and where it fails

**Statement.** If every increment is at least one bit then $d_n=n+g(n)$
with $g$ nonnegative nondecreasing, $g(0)=0$, and conversely. The
[v1.6 uniform estimate](../rate/math/VerifiedRate.lean) gives
$K_h\asymp 1+\sum_{n=1}^h2^{-g(n)}$ for the transport cost. With the
source cut passed, some finite $K$ works forever iff the series converges.
This substitution has **no separate originality**. Ceilings alter a positive
term by at most a factor two. Thus $\lceil a\log_2 n\rceil$ has the
threshold $a>1$, and adding $\alpha\log_2\log_2 n$ to $\log_2 n$
has threshold $\alpha>1$, by the integral test; use an eventually monotone
admissible extension at small indices. These are not new convergence tests.

* **Sufficiency extends.** With $p_n=P_n2^{-d_n}$ the weight is comparable
  to $2^{n-d_n}$. Collapse every run of equal bit lengths to its last demand
  and decode the earlier prefixes from that. Under summability the runs are
  finite. Use the remaining levels as hierarchical requests with lengths
  $d_n+B$ after a sufficiently large $B$-bit preamble. Total nonroot weight
  is at most $2^{-B}\sum p_n\le1$; siblings have disjoint code sets.
  [Barmpalias–Lewis-Pye, Definitions 2.4–2.8 and Theorem 2.9](https://arxiv.org/pdf/1710.02092#page=12)
  and [Shen's allocation algorithm](https://arxiv.org/pdf/2304.04852#page=3)
  dispose of this direction. Finitely many nested demands are met by
  following ancestors; use finite branching for an infinite path.
* **Necessity does not extend unchanged.** Write $a=\log_3 2$. Choose
  $0=t_0<t_1<\cdots$ with strictly increasing fractional parts of $at_j$
  (irrational rotation). Deliver $t_j-t_{j-1}$ bits at the first stage
  after $t_{j-1}$ and none for the rest of that block. Its entire suffix
  alphabet has size
  $3^{\lfloor at_j\rfloor-\lfloor at_{j-1}\rfloor}\le2^{t_j-t_{j-1}}$.
  Rank it in the burst, using $K=1$. Yet $d_{t_j}=t_j$ infinitely often.
  Even the nondecreasing lower envelope of the surplus is zero. This is
  elementary block coding and a counterexample, not a general converse.
* **A useful sufficient regularity for the converse.** If the signed
  surplus $s_n=d_n-n$ has bounded drawdown, $s_i-s_n\le H$ for $i\le n$,
  use $g_n=\max_{i\le n}s_i$. Then $g_0=0$ and $s_n\le g_n\le s_n+H$.
  The earlier-delivery comparison sends any working code to this regular
  majorant. Its convergent series forces convergence for $s$ by the factor
  $2^H$. This argument needs anticipation. It is a corollary, not a claim
  that bounded drawdown is necessary.

**Stronger test of the irregular case.** The [calendar constructions](ADVERSARY.md)
give a working $n\le d_n\le n+g(n)$ with $d_n=n$ infinitely often
exactly for the summable regular ceilings. Necessity is prefix dominance.
For sufficiency, take successive decreasing phases $\theta_i=P_i/2^i$
with drops larger than the remaining summable tail at the preceding cut,
prepaying an initial finite block. Follow the ceiling up to the next cut's
bit count, then hold it fixed. The normalized forward rounding losses
before saturation fit in the phase drop; all residual divisions after
saturation coalesce into one floor. This extra step is not just the
one-burst example, which need not obey any specified small overrun.

The contrasting obstruction at **every** sufficiently late dyadic cut
reduces in part to [Dubickas, original abstract](https://arxiv.org/abs/math/0512314).
If the signed surplus is bounded above on those cuts, surviving integer
capacities there are bounded and the normalized capacity decreases to a
positive limit. The surplus is bounded below by A's counting bound.
Consequently $\theta_{2^j}$ has finitely many limit points, forcing the same
for the fractional parts of $2^j\log_3 2$ (including possible split endpoints).
Dubickas's exception requires the multiplier to belong to $\mathbb Q(2)$,
but $\log_3 2$ is irrational. The same reduction works for **each fixed
integer base** $q\ge2$ in place of two in the cut sequence $q^j$.
It does not work for arbitrary subsequences of those powers. No
equidistribution hypothesis is needed. **High confidence, N3:** the
integer-slot to phase reduction and the calendar pair are the specific
content, not a new density or limit-point theorem.

**Adversarial checks.** [Balka–Keleti, Theorem 7.7](https://arxiv.org/pdf/2308.02639#page=16)
rules out the constant-overhead critical code: use separated binary and
ternary Cantor sets of ratios $1/4$ and $1/9$, dimension $1/2$ each.
A fixed preamble costs only a constant in a Lipschitz bound on decoding;
extend over unused cylinders by a prefix-tree retraction onto the closed
used-code set (take its closure first). The required power relation fails.
This is qualitative; [Gáspár](https://arxiv.org/abs/2608.16471) treats
commensurable similarity ratios, not an arbitrary packet clock.
[Matveev's logarithm estimate](https://doi.org/10.1070/IM2000v064n06ABEH000314)
in the [positive-real form, Theorem 2](https://arxiv.org/pdf/1707.07519#page=4)
bounds a nonzero $3^j2^{-n}-1$ away from zero in terms of the exponents.
It does not count the many rounding losses. That step belongs to the
[earlier weighted proof](../rate/PRIOR.md), not this version. Nor does
[the lower bound for computation from random oracles](https://arxiv.org/abs/1602.07113)
give a converse for an unrestricted transmitter: its oracle and effective
reduction restrictions are substantive. **High confidence** in the reductions;
the earlier fixed-tree weighted lower bound retains its earlier review status.

### C. Optimizing over schedules is a different problem

**Statement.** With only a nondecreasing whole-bit supply $B(t)$, starting at
zero, and a free choice of nondecreasing locally finite completion counts,
the anticipatory full-path transport optimum is $\liminf B(t)/t$ in
extended units. Simultaneous completions are permitted. A single witness
meets all its finite rational lower cuts, even when the value is infinite.
This is [Boundary.exact](lean/VBoundary.lean) in rate-cut form **after**
the independent source requirement is met.

**Reduction succeeds.** Every successful depth $n$ needs
$n\le B(t)+O(\log K+1)$. Conversely invert the feasible wire profile
$n+2(1+\lfloor\log_2 n\rfloor)$ for $n>0$, zero at zero. The extra-bit
weights sum to $1/2$ by dyadic grouping, so the integer cost is at most
$1+1/2$ by v1.6 and hence $K=1$ suffices. The logarithmic
deficit has no first-order cost. This is generalized inversion plus B's
sufficiency; it requires no lower-density theorem. [Shannon 1948, Theorem 9](https://people.math.harvard.edu/~ctm/home/text/others/shannon/entropy/entropy.pdf)
suggests the ratio of capacity to information rate, but its average source
rate does not give this simultaneous, all-path witness. In particular
$B(t)=t$ attains rate one, yet $N(t)=t$ at **every** tick is impossible
with fixed finite preamble. An unlimited initial tape carrying the target
would invalidate the counting ceiling. **High confidence, N2–3:** the
clock reduction and explicit finite seed, not a universal throughput law.

### D. Fixed lookahead and bounded receiver state

**Statement under review.** For this tree, fixed known clock, finite
preamble of freely chosen size and exact full-path service, the following
existence tests agree: bounded lookahead in stages; bounded receiver
multiplicity with time-indexed transitions; a bounded positive integer
sequence $f$ satisfying $b_i f_{i+1}\le r_i f_i$; and
$\exists L\ge1\ \forall i,\ d_{i+L}-d_i\ge L+2$.
A clock supplied to a decoder is not a clock computed by a fixed automaton.
This is not the model with *zero* anticipation.
See [states](lean/VInterface.lean), [slot losses](lean/VMargin.lean) and
[the converse for slot profiles](lean/VWindow.lean). The
[finite dictionary construction](EFFECTIVE.md) even removes absolute time
from the dictionary by grouping multiple windows and paying for the
possible starting phases; observable packet boundaries remain part of
the model.

**Strongest reduction to earlier RCC.** For bounded lookahead $h$ each
fixed target prefix has at most $3^h$ possible records. For a bounded-state
decoder count possible states instead. Taking the minimum over prefixes of a
given depth gives $f$: children of the minimizing prefix require disjoint
(state, new letter) pairs. Conversely a good window contains enough bits to
rank the *next* block since $P_{i+L}/P_i<3\cdot2^L$; preload block one,
then alternate fixed buffers. To see why some good window is mandatory
without using a new number-theoretic estimate:

1. Suppose $1\le f_i\le M$ and a length-$L$ window has at most $L+1$
   bits. Multiplying the slot inequalities over the suffix after offset $t$
   in this window gives
   $2^{d_{i+L}-d_{i+t}}\ge P_{i+L}/(M P_{i+t})>2^{L-t}/(3M)$.
   Thus its first $t$ stages receive at most $t+\lceil\log_2(6M)\rceil$
   bits, for **every** $t$.
2. The shifted source has at least the original number of ternary letters
   at each offset, since floors are superadditive. Pad any missing terminal
   letters by constants. The shifted code therefore serves the original
   length-$L$ tree. The finite slot inequalities suffice to build that
   code by disjoint allocation; the segment starts with at most $M$ states.
3. Prepay the extra $\lceil\log_2(6M)\rceil$ bits and release one bit per
   stage, simulating the old packets from this stream, ignoring surplus.
   This gives $K_L(0)\le12M^2$. Even the [old qualitative obstruction
   and finite bound](../stream/PRIOR.md) exclude arbitrarily large $L$.
   The stronger v1.6 estimate is unnecessary.

**External comparison.** [Adler–Coppersmith–Hassner](https://www-igm.univ-mlv.fr/~perrin/Recherche/HandbookCodes/Courant/01056597.pdf)
construct sliding-block codes for finite-type constraints. Identifying a state
split with a slot is useful, but an externally specified nonperiodic
sequence of changing alphabets is not a single stationary finite presentation.
[Shayevitz et al.](https://arxiv.org/abs/1012.4225) constrain delay in
sequential lossless coding and optimize redundancy for a memoryless law;
[Asnani–Weissman](https://arxiv.org/abs/1105.5755) optimize distortion
with finite lookahead. Expected length or distortion is not a deterministic
per-prefix bit budget. In the zero-lookahead model where the current
letter first becomes known just before its packet, no two children can
share the packet; $r_i\ge b_i$ is individually necessary and sufficient.
This is the elementary online indistinguishability test, related to
[string guessing with advice](https://arxiv.org/abs/1408.7033), not its
competitive-ratio theorem. A preamble containing future labels changes
that test.

**Additional arithmetic check.** Even the forward ceiling
$x_0=1,\ x_{i+1}=\lceil b_i x_i/r_i\rceil$ is bounded iff the uniform
window condition holds here. A good $L$-block has a linear multiplier
at most $3/4$, with additive loss bounded by $\sum_{j<L}3^j$.
Conversely if $x\le M$, choose $H$ with $2^H>3M$. Equality at every step
of an $H$-block would force its product of odd fanouts, greater than
$2^H/3$, to divide the terminal $x$ by coprimality. Each strict step
contributes a factor at least $1+1/(3M)$ to $r_i x_{i+1}/(b_i x_i)$.
Multiplying over $k$ consecutive $H$-blocks gives a bit-cardinality ratio
to $2^{kH}$ greater than $(1+1/(3M))^k/(3M)$. Choose $k$ making this
at least four. This is a **separate** equivalence of boundedness tests,
not pointwise equality of forward and backward costs.

**Falsifier and assessment.** Binary identity at one bit per step violates
the strict window but needs no anticipation: the coprimality and recurring
growth matter. A full-path packet schedule with unbounded zero-service
windows cannot be certified by an average rate. **High confidence, N3**:
the exact translation is worth checking for precedent, but the above
reduction rules out treating it as a new independent obstruction.

### E. A computable decoder does not give a computable encoder for free

**Statement.** Let $d$ be a computable nondecreasing integer calendar with
$S=\sum_{i\ge1} p_i$ finite. Given a rational $0<\eta\le1$ and integer
$K>S+\eta$, there is an effective full-path code with a computable,
generally growing finite lookahead at
each position. This is a statement about transmitting a given path, not
computing that path from an arbitrary observation. See the
[construction](EFFECTIVE.md) and [finite implementation](effective.py).

**Attempted elimination.** The layered Kraft theorem above makes the growing
finite allocations computable. The inverse-limit argument by itself chooses
compatible ancestors only existentially. Even a computable onto decoder with
a deadline modulus need not have a continuous right inverse. Give the
decoder one initial flag and the bits of $y$. It emits $y$ if the parity of
the first one agrees with the flag, and the all-zero stream otherwise.
This works online: until a one appears both outputs coincide. It is onto,
but targets with their first one at alternating parity converge to zero
while forcing opposite flags. A continuous section is impossible. This
refutes the *automatic selection* step, not the existence of a better code.
[The Kleene-tree obstruction, Theorem 3.5](https://math.andrej.com/wp-content/uploads/2006/05/kleene-tree.pdf#page=7)
is another warning against deriving algorithms from bare compactness.
[Barmpalias–Lewis-Pye's random-oracle use bound](https://arxiv.org/abs/1606.07910)
cannot provide a computable selection of a Martin-Löf random oracle
for every input: a computable input would give a computable random tape.
[Kawamura et al.](https://arxiv.org/pdf/1809.08695#page=6) control moduli via
metric entropy up to rescaling; a constant-factor loss on a linear bit
budget is too large to retain a prescribed sublinear redundancy.

**Residual candidate.** The extra step is to arrange that *all* copies of
a terminal prefix select the same incoming slot at a sparse checkpoint,
paying for boundary crossings as well as deadline alignment. This turns
an infinite choice into a finite block computation without requiring an
effective tail modulus once adequate reserve is supplied. It does not
find the least reserve, prove a fixed latency bound, or make arbitrary
proof search efficient. **Medium confidence, provisional N4 for the
effective construction only.** Demote if an earlier hierarchical allocator
or computable representation theorem gives the same one-sided modulus,
effective section, and reserve assumptions. The comparison with generic
computable surjections alone cannot establish priority.

**Complexity specialization.** If $d_n=n+O(\log(n+2))$ and computing it
costs polynomial time in $n+1$, a checkpoint has only polynomially many
slots. The next cut requires a suffix alphabet polynomial in that slot
bound and in the block number; stopping at the first such cut overshoots
by a factor at most three. Thus its length is logarithmic and the finite
table is polynomial in the **stage number**. This is ordinary enumeration
after the constructive step, not a second priority claim. The conclusion
does not cover an exponentially long packet that must itself be written.

### F. Two quantitative consequences of the reduction

These are hand corollaries, not additional Lean claims. They test whether
the memory cost can be attributed to the particular encoder construction.

**Arbitrary nondecreasing delivered bits.** Suppose $1\le f_i$ through
stage $n$ and the inequalities in D hold, with $f_0\le K$. Put
$M=\max_{0\le i\le n} f_i$ and $z_i=f_i P_i 2^{-d_i}$. Then $z_i$ is
nonincreasing and $z_n>2^{n-d_n}/3$. Partition the indices by the dyadic
bands $(2^{-j-1}K,2^{-j}K]$, $j\ge0$. Inside any occupied band $[a,b]$
of **indices**, for $0\le t\le b-a$,

$$
2^{d_{a+t}-d_a}
= (z_a/z_{a+t})(f_{a+t}/f_a)(P_{a+t}/P_a)
\le (6M/f_a)2^t .
$$

The prepayment and source-padding reduction in D now starts with
$f_a 2^{\lceil\log_2(6M/f_a)\rceil}\le12M$ signals. Hence
$b-a=O(M)$ by the v1.6 **linear** bound. There are at most
$1+\lfloor\log_2(K/z_n)\rfloor$ occupied bands. For fixed $K$ and
$d_n\le n+O(\log(n+2))$ this proves $M=\Omega(n/\log n)$.
At each depth $i$ the number of possible records per fixed prefix under
lookahead $h_i$ is at most $3\cdot 2^{h_i}$. Consequently worst lookahead
through $n$ is at least $\log_2 n-\log_2\log_2 n-O(1)$ stages. This is
not a pointwise estimate for an arbitrary burst calendar.

**Regular schedule, pointwise.** With convergent series and nondecreasing
$g$, let $F_i$ be the minimum initial multiplicity for **all future
suffixes** starting at depth $i$, without a lookahead constraint. Then

$$
F_i\asymp 1+\sum_{t\ge1}2^{g(i)-g(i+t)} .
$$

For the lower bound pad the shifted source as in D and apply the uniform
v1.6 lower bound with schedule $g(i+t)-g(i)$. For the upper bound unfold
the backward recurrence on a suffix of length $h$. Each rounding adds
less than one, with its contribution at offset $t$ weighted by
$(P_{i+t}/P_i)2^{d_i-d_{i+t}}\le3\cdot2^{g(i)-g(i+t)}$; count the final
unit with the same weight. Take the supremum over $h$. The finite integer
suprema themselves obey $b_i F_{i+1}\le r_i F_i$ by monotonicity of the
ceiling and attainment of a bounded integer supremum. Thus the sizes can
be used together as a time-dependent slot profile with unrestricted
anticipation; computing the least such sizes is a different problem.
For $g(i)=\lceil(1+\varepsilon)\log_2 i\rceil$, $\varepsilon>0$,
integral comparison gives $F_i=\Theta(i)$; for the iterated-log schedule
of B with $\alpha>1$ it gives $F_i=\Theta(i\log i)$. A decoder with
bounded memory cannot realize either. These statements concern multiplicity,
not bytes of scratch space.

**Assessment.** Both estimates reduce to [the earlier rate law](../rate/README.md)
plus the indicated segment transformations. **High confidence, N2–3.**
Dropping the all-path hypothesis breaks the lower bounds: one public
deterministic path needs no future-source distinctions. Dropping
monotonicity of the surplus breaks the pointwise series test, as B shows.

## 2. Resources and service: exactness comes from the feasible set

### G. Gain, rate cuts, coupled production and inverse provisioning

**Statements and maps.**

- With additive step floors $e_i$, $U_n-U_0\ge\sum_{i<n}e_i$.
  With positive initial utility and step factor $a/b>1$, multiply the
  inequalities instead. Bounded utility and fixed positive gain cap
  the count. For two integer coordinates, nondecrease of both and a
  strict gain in one imply a unit gain in their sum. These are
  [telescoping and scalarization](lean/VGain.lean), not new utility
  theory. Strict but summable gains, e.g. $U_n=n/(n+1)$, permit
  arbitrarily many updates with vanishing gain per time. Finite capability
  states strictly ordered by a fixed utility cannot sustain a cycle.
- For independently bankable rows
  $c_j N(t)\le a_j+b_j(t-\ell)_+$ with finite nonnegative data per row
  and common lag, the rational cut $p/q$, $q>0$, is feasible iff
  $c_j p\le q b_j$ for every row. Divide by time for necessity; the
  single schedule $\lfloor p(t-\ell)_+/q\rfloor$ proves sufficiency.
  Inverse integer supply is $\lceil c_jp/q\rceil$. More generally, if
  the test for count $n$ stays true at later times and there is a
  nondecreasing finite search ceiling starting at zero, the pointwise
  maximum passing count is itself a clock, provided zero passes and
  there are no other cross-time constraints. [Resource](lean/VResource.lean)
  is an order and rounding argument. With all charges zero, $N(t)=t^2$
  is locally finite with infinite rate in this model. If the policy
  must pick one finite $k$ forever and $(k+1)N(t)\le kt$, the supremum
  one is unattained. Allowing changes of $k$ is not that policy class.
- For finitely many reusable modes with nonnegative rational cost matrix
  $A$, supply $b$, reward $w$, and **only** banked cumulative constraints,
  maximize $w^T x$ over $Ax\le b, x\ge0$. A rational feasible plan
  repeats after its common denominator of ticks. Nonnegative prices $y$
  with $A^Ty\ge w$ give the upper bound $b^Ty$ on every run by multiplying
  the constraints, even without limiting mode frequencies. Equality
  certifies optimality. [Portfolio.sharp](lean/VPortfolio.lean) verifies
  matching integer-scaled certificates, not the general LP duality theorem.
  This is classical [production planning with multipliers](https://resistir.info/livros/kantorovich_mathematical_methods.pdf).
  Compare [Dai–Lin §4](https://www2.isye.gatech.edu/~dai/publications/daiLin05.pdf):
  their static plan also has flow balance and processor constraints.
  Removing the dynamics is material; a necessary stability bound in a
  processing network need not itself schedule jobs. Modes $(1,3),(3,1)$
  at unit supplies have count rate $1/2$, not the componentwise guess
  one: add the rows for the upper bound and repeat one of each per four
  ticks. **High confidence, N1–2** for these families.

### H. Latency, lanes, queues and the joint clock

**Statement.** For fixed positive integral duration $L$, $P$ identical
nonpreemptive lanes, no completion before $L$ and exact finish times, lane
feasibility is $N(s+L)-N(s)\le P$ for every $s$. For an additional
nondecreasing ceiling $X$, $X(0)=0$, the greatest feasible count is zero
before $L$ and then $Y(t)=\min\{X(t),Y(t-L)+P\}$. Under the clock
assumptions in C, with a further cumulative count ceiling $U$ and work
preparable in advance, take $X=\min(B,U)$ and apply C's inverse profile
to $Y$. This achieves
$\min\{\liminf B(t)/t,\liminf U(t)/t,P/L\}$.

**Reduction succeeds with a compatibility check.** Color the occupation
intervals by finish index modulo $P$; in each slot the active indices are
consecutive and number at most $P$. If $P=0$ there are no jobs. This is
interval coloring in sorted order, not adversarial-order
[online unit-interval coloring](https://arxiv.org/abs/2401.05648).
[Latency](lean/VLatency.lean) also gives the integer slot provision
$\lceil Lp/q\rceil$, with memory per reserved lane charged separately.
The recurrence is a deterministic min-plus shaper: unroll it to the
minimum of $X(t-jL)+jP$ over $0\le j<\lfloor t/L\rfloor$ and the
startup term $P\lfloor t/L\rfloor$. A line below both asymptotic slopes,
up to finite deficit, remains below this minimum up to finite deficit.
The inverse profile has increments at most one per input unit, so cannot
break the lane window. This last check and C are the gluing steps in
[System.optimum](lean/VSystem.lean).
An area bound $LN(t)\le Pt$ alone permits two completions at tick four
on one two-tick lane even if neither job may finish earlier. The window
correctly forbids this. A ceiling enforced at **start** rather than finish
requires a different model.

**Queueing comparison.** Empty initial queue, nonnegative work arrivals
$a_i$ and service $s_i$ in arrival-then-service order give
$Q_{i+1}=(Q_i+a_i-s_i)_+$. Induction yields the maximum interval excess
ending there, including the empty interval. Uniform boundedness is exactly
bounded positive excess over **all** intervals. This is [Lindley
reflection](https://doi.org/10.1017/S0305004100027638); compare
[Le Boudec–Thiran §§1.4–1.5](https://leboudec.github.io/netcal/latex/netCalBook.pdf)
on vertical backlog, horizontal delay and shaping, and the
[max-plus network recursions](https://arxiv.org/pdf/1212.0578#page=7)
used in the previous audit. Envelopes bound classes of trajectories;
exact pathwise equality requires the actual service discipline. For FIFO
and a common relative deadline $h$, work arriving through $t$ must be
completed by $t+h$, and conversely; reorder the work and an individual
job can starve despite aggregate progress. Bounded backlog alone need not
bound delay if service can disappear. Alternating increasingly long
overload and drain intervals can have small average demand yet unbounded
peak backlog. [Liu–Layland, Theorem 7](https://www.cs.ru.nl/~hooman/DES/liu-layland.pdf)
gives a utilization test for the paper's independent periodic tasks with
implicit deadlines on a preemptive processor. It cannot replace either
the arbitrary interval test or nonpreemptive lane packing. **High confidence,
N1–2** for components, **N3** for the explicit simultaneous wire/ceiling/lane
optimizer. No general deadline or stochastic stability theorem is inferred.

### I. Capacity feedback and acceleration

**Statement.** In [Feedback](lean/VFeedback.lean), state is the number $n$
already deployed. The next tick can add any integer between zero and $v(n)$.
If $v$ is nondecreasing and no other cut binds, a zero seed traps the run;
otherwise the exact optimum is $\sup_n v(n)$, allowing infinity. Saturate
every step. Order preservation proves finite-horizon dominance and after
reaching level $n$ the rate is at least $v(n)$ up to a finite deficit.
This is induction, not a stability theorem. A dip to zero at a reachable
level can make skipping the level better than greedy saturation.

A cumulative cost $W(n)$ for the first $n$ improvements requires at least
$W(N(t))$ by time $t$ under a nonreusable prefix bill. A positive unit
floor transfers linear, superlinear or faster count growth to the respective
resource. No such transfer survives arbitrary amortization. Tick-by-tick
$v(n)=n+1$ yields $2^t-1$ without a finite-time singularity; finite
service in every finite tick excludes infinitely many completions by a
finite tick. [Cunningham et al.](https://arxiv.org/abs/2609.15802)
model recursive progress via feedback elasticities; [a continuous
comparison approach](https://arxiv.org/pdf/2511.10668#page=13) concerns
superlinear differential growth. Changing state to a scalar capacity
does not make those dynamics an integer verification schedule. Even
a differential inequality imposed only above a threshold requires an
argument that the threshold is reached. **High confidence, N2** for the
discrete law; no empirical identification of a capacity function.

## 3. Where analogous verification claims stop

### J. Trusted evidence, observation and loss of control

**Statement.** If every decision must identify a target exactly, a fixed
view suffices iff the target is constant on each view cell. For a finite
batch of paths, one unrestricted truthful helper needs exactly
$\lceil\log_2 D\rceil$ bits for largest conditional width $D\ge1$.
At $D=2^{hn}$ this costs $hn$ bits; one repeatedly reused bit costs at
most one in total. A persistent unresolved pair obstructs the given
task regardless of the rate of **unrelated** observations.

**Reduction.** Pull back any deterministic postprocessing through the
original view. Retaining it while adding only random postprocessing
independent of the world given that view is a simulation in both directions;
see [Blackwell ordering and garbling](https://arxiv.org/pdf/1701.07602#page=4).
In a distributed system view cells are indistinguishable local histories:
[Moses, Theorem 3.1](https://arxiv.org/pdf/1606.07525#page=8) makes knowledge
of a necessary condition necessary for action under its protocol hypotheses.
This does not actually deliver messages. A deadline at which two executions
still look identical but require different decisions is already impossible;
the more specific asynchronous failure model of
[Fischer–Lynch–Paterson, Theorem 1](https://www.cs.cornell.edu/courses/cs614/2003sp/papers/FLP85.pdf)
is unnecessary and cannot be invoked without a consensus reduction.

**Control comparison.** On sufficient information states, require a safe
certified action whose every successor stays in the viable set. Repeated
selection gives a policy; collecting reachable states of a successful
policy gives the reverse implication. This is the controlled-invariance
argument of [v1.7](../endogenous/lean/EControl.lean). Compare [viability
kernels](https://pure.iiasa.ac.at/id/eprint/3757/7/WP-93-057.pdf) and
[imperfect-information games](https://arxiv.org/abs/0706.2619); a viable
trajectory alone does not quantify over every disturbance. With a safe
stop available, verification backlog need not imply unsafe deployment.
If progress is itself required, a permanent safe stop need not be viable.
In a finite deterministic safe graph with repeatable edges and one tick
per edge, optimal average reward reduces to the largest reachable cycle
mean by removing cycles and bounding the residual simple path.
[Negating weights and applying Karp](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1977/ERL-m-77-47.pdf)
per reachable strongly connected component computes it when a cycle exists.
[Probabilistic synthesis, Theorem 2](https://arxiv.org/pdf/1004.0739#page=15)
uses a specified Markov environment; it is not an all-adversaries guarantee.

[Nair et al., Theorem 1](https://people.eng.unimelb.edu.au/gnair/ecc03.pdf)
require feedback rate strictly above the sum of unstable log expansions for
their uniform exponential stabilization problem. [Sahai–Mitter](https://arxiv.org/abs/cs/0601007)
tie stabilization over noisy links to anytime reliability, controlling
errors as decoding delay grows. Neither proves exact service at a fixed
deadline: nonzero tails are permitted in an error exponent, and the
target here is not a plant trajectory. [Dean et al.](https://arxiv.org/abs/1809.10121)
exhibit adaptive control with safe excitation under feasibility, plant
and disturbance conditions. To use this route, add guaranteed
distinguishing experiments to the action set; computational deduction
alone cannot supply their outputs. **High confidence, N1–3**: these
reductions dispose of a new information or universal control-loss claim.

### K. Upgrading a checker, deciding truth and finding proofs

**Statement.** If each permitted transition preserves the trusted invariant,
including when a checker changes, then every finite accepted chain preserves
it. An example is extending a bounded successor test from $x\le n$ to
$x\le n+k$ for $0<k\le n+1$ while checking the same relation $y=x+1$. This enlarges
coverage, not the underlying truth predicate. The induction is an instance
of [proof-carrying code](https://homes.cs.washington.edu/~mernst/teaching/6.893/readings/necula-popl97.pdf)
when a trusted checker validates safety evidence before executing code.
The induction alone does not construct such a checker. A checker accepting
everything preserves its acceptance language trivially, not a nontrivial
external invariant.

- [Schmidhuber, Gödel machines §4](https://arxiv.org/pdf/cs/0309048#page=11)
  compares provable self-rewrites against continuing the encoded search.
  Its utility, axioms and switch conditions do not provide a guaranteed
  rate of successful rewrites. [Tiling agents §3](https://intelligence.org/files/TilingAgentsDraft.pdf)
  address self-referential successor trust. With the usual provability
  and diagonalization assumptions, [Löb, Proposition 2.9 in this
  formalization](https://arxiv.org/pdf/2609.13780#page=8) turns an internal
  proof of $\mathrm{Prov}_T(\varphi)\to\varphi$ into a proof of $\varphi$.
  Setting $\varphi=\bot$ exposes the consistency obstacle for a consistent
  suitable $T$. Gödel incompleteness rules out covering all arithmetic
  truths with a sound effective sufficiently strong theory, not successive
  checks in a decidable fragment. Relative preservation is not an agent
  proving unrestricted soundness.
- [Cook–Reckhow, Propositions 1.1 and 1.4](https://www.cs.utoronto.ca/~sacook/homepage/cook_reckhow.pdf)
  identify polynomially bounded propositional proof systems for TAUT with
  NP = coNP. A checker polynomial in **proof** size need not have short
  proofs or efficient search. [Blum's speedup theorem](https://doi.org/10.1145/321386.321395)
  produces computational tasks without a fastest algorithm in its
  asymptotic sense. Neither is needed for the simple nonattainment example
  in G. In E's [uniformity test](EFFECTIVE.md), a sufficiently long
  post-halting plateau makes a computable reserve bound decide halting
  via the old uniform lower bound. This is a standard undecidability
  reduction, distinct from existence for each fixed schedule.
- [Garrabrant et al., logical induction Theorem 4.2.1](https://arxiv.org/pdf/1609.03543#page=97)
  give asymptotic belief convergence for efficiently computable sequences
  of theorems. Even convergence to one leaves possible finite errors;
  it is not exact certification by every deadline. [Lu, Theorem 3.3](https://arxiv.org/pdf/2610.10611#page=4)
  gives containment of accepted task languages under authorization and
  exposure restrictions. A faster search can increase throughput with
  unchanged coverage; extending coverage need not speed up a verifier.
  Compare [verified self-play](https://arxiv.org/pdf/2512.18160#page=15),
  [Darwin Gödel Machine](https://arxiv.org/abs/2505.22954),
  [weak judges and scalable oversight](https://arxiv.org/abs/2407.04622),
  and [self-authored tests versus deployment](https://arxiv.org/pdf/2607.24300#page=3).
  An accepted proof relative to a specification, a benchmark gain, a
  judge verdict and a safe deployed improvement are different outcomes.

**High confidence, N1–3** for the preservation and diagonal arguments.
No universal runtime, empirical feedback elasticity or trustworthy judge
distribution follows from them.

### L. Risk as a resource

**Statement.** For unsafe-acceptance events $E_i$, put
$h_i=\Pr(E_i\mid\bigcap_{j<i} E_j^c)$ while survival is positive.
The probability of any unsafe acceptance is exactly
$1-\prod_i(1-h_i)$ by the chain rule and continuity of probability;
a zero survival prefix makes the risk one. With marginal upper bounds
$\delta_i$ alone, the sharp guarantee over all couplings is
$\min(1,\sum_i\delta_i)$: use disjoint intervals until the unit interval
is covered, trimming the last if needed. Summability alone is not a
prescribed risk budget. Identical repeated events have constant nonzero
marginals but only one event's risk.

**Reduction.** This is familywise error control; compare
[Tian–Ramdas, online alpha spending and Šidák](https://arxiv.org/pdf/1910.04900#page=3).
Replacing hazards by marginals in the product requires further assumptions.
For an adaptive adversary, a bound valid conditionally at every surviving
history transfers by averaging; an old validation distribution need not
remain valid after a shift. [Hoeffding, Theorem 1](https://www.cs.rpi.edu/academics/courses/spring06/random/hoefding.pdf#page=3)
gives majority-error bound $e^{-2k\gamma^2}$ for $k$ independent bounded
binary votes whose mean error is at most $1/2-\gamma$.
[Lu, Theorem 5.1](https://arxiv.org/pdf/2610.10611#page=7) specializes this
to the pointwise gap and independent runs on a fixed tuple. Choosing
$k_i=O(\log(i+1)+\log(1/\delta))$ at fixed gap suffices for a summable
budget at most $\delta$. This is not a lower bound: perfectly correlated
votes need not improve at all, and one exact reusable certificate can
avoid repetition. Abstaining always controls false acceptance with zero
verified throughput. An exact rate therefore needs a specified cost,
power and dependence model. **High confidence, N1–2** for the risk
identities; model-specific tradeoffs are not universal laws.

## 4. Coverage and tests for displacement

The bounded searches used web and arXiv full-text indexes, followed by
inspection of the linked statements, abstracts or relevant sections.
Search families included hierarchical Kraft allocation and oracle use,
quantitative admissibility and Cantor coding, homogeneous tree embeddings,
Moran sets and sliding-block state splitting, lossless delay and real-time
lookahead, channel and network cuts, processor demand and static planning,
service curves and queues, data-rate stabilization, adaptive safety and
viability, advice and distributed knowledge, proof systems, self-reference,
recursive growth, scalable oversight and online familywise risk. The earlier
[stream](../stream/PRIOR.md), [rate](../rate/PRIOR.md) and
[endogenous](../endogenous/PRIOR.md) audits are part of the comparison,
not independent priority evidence. This is not an exhaustive citation crawl.
Some publisher full texts were unavailable; the cited preprints, accessible
copies and primary summaries delimit the review.

A stronger prior result should specify **source fanouts, wire timing,
quantifiers over paths, allowed initial reserve, direction of computation,
lookahead, memory accounting and permitted error**. For E in particular,
show how the earlier construction chooses a single consistent sequence of
wire prefixes effectively at the specified lengths. A match there would
remove the remaining constructive candidate even if no prior paper uses
the terminology of self-improvement.
