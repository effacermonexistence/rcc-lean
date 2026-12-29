# A constructive wire code and a uniform-window obstruction

**Status.** Hand proofs and a [finite executable check](effective.py), not Lean
extraction, measured wall-clock performance or a priority claim. The results
concern transport on the full prescribed tree. They do not compute a trusted
source from an arbitrary observation.

## 1. Objects and the effectivity gap

Write $P_n=3^{\lfloor n\log_3 2\rfloor}$, $b_i=P_{i+1}/P_i\in\{1,3\}$.
A source path has a digit in $\{0,\ldots,b_i-1\}$ at stage $i+1$.
All paths are allowed. The wire has $K$ initial messages and $d_n$
cumulative bits by stage $n$, with $d_0=0$ and nondecreasing integer
$d$. Packet boundaries and sizes are fixed independently of the path.
The decoder outputs each digit exactly on time and cannot revise it. The
sender in §2 can query the source ahead of the current stage.

The [v1.7 encoder](../endogenous/lean/ECoherent.lean) chooses compatible states
using a finite inverse limit. Its [source reduction](../endogenous/lean/EOriginCost.lean)
also chooses representatives. The existential theorem gives neither those
algorithms nor resource bounds. The classical layered-request comparator is
[Barmpalias–Lewis-Pye, Theorem 2.9](https://arxiv.org/pdf/1710.02092#page=13).
A computable allocation of **sets** of codewords does not directly specify
a computable compatible path; [Shen, p. 5](https://arxiv.org/pdf/2304.04852#page=5)
explicitly identifies that compactness step. We impose a stronger local
condition: all terminal slots of a source word in a block have the **same**
parent slot at the previous cut. This suffices to select a consistent
transcript from finite source prefixes.

There is a separate source obstruction even at abundant bandwidth. On source
paths take the view to be the path itself, and the required answer to be the
same path with a fixed noncomputable binary sequence added, digit by digit
modulo three, at its ternary positions. There are infinitely many such
positions since $P_n\to\infty$. This is a bijection, hence full, and the
conditional path count is one. With two wire bits per stage, arbitrary
set-theoretic maps suffice. Computable sender and decoder from this view,
without outside help, would compute the noncomputable sequence on the all-zero
path. Thus an effective **transport** theorem needs a supplied path interface
or an effective procedure recovering its digits from the allowed view and
hint, plus an effective hint source if required.

## 2. Finite-query construction with no convergence modulus

**Theorem (sufficient wire budget).** Define
$p_i=P_i/2^{d_i}$, $S=\sum_{i\ge1}p_i$. Suppose the schedule is computable,
$S<\infty$, and an integer $K$ and a rational $0<\eta\le1$ with $K>S+\eta$ are supplied. Then a single computable
encoder from source paths and a computable prefix decoder work for every
horizon. Every output packet needs only finitely many source digits, with a
computable bound independent of the path. No claim that this $K$ is minimal.

For $d_i=i+g(i)$ with the original nondecreasing integral $g$ and
$g(0)=0$, the v1.6 sum and $S$ converge together since
$1/3<P_i/2^i\le1$. Thus, **for computable schedules in that regime**, the
[v1.6 criterion](../rate/math/VerifiedRate.lean) is also necessary and sufficient
for *some finite* initial alphabet and a computable anticipatory wire code.
For unrestricted $d$ the sufficiency here remains valid but the converse
fails; see [the burst test](ADVERSARY.md).

**Proof.** Start at cut $a=0$ with $u_0=K$ slots. At block $j=0,1,\ldots$
put $\varepsilon_j=\eta/((j+1)(j+2))$, so the sum of charges is $\eta$.
Choose the first cut $b>a$ with

$$
 T=P_b/P_a\ \ge u_a K/\varepsilon_j.
$$

Set

$$
 u_b=\left\lfloor
 \frac{u_a p_a-\sum_{a<i<b}p_i-\varepsilon_j}{p_b}
 \right\rfloor .
$$

The current normalized budget $u_b p_b$ is at most $K$ and exceeds
$K-S-\eta>0$: telescope the charges, noting that each floor loses less than
$p_b$, which is excluded from the within-block sum. Thus $u_b$ is a positive integer.
All comparisons are rational; compute $P_i$ by testing
$3P_{i-1}\le2^i$, not by real logarithms.

For each incoming source prefix, available cells at depth $b$ are the
integers in $[0,u_a R_a)$, where $R_i=2^{d_b-d_i}$. Each interval of
$R_a$ cells is one incoming slot, with its local address giving the
$d_b-d_a$ wire bits. Enumerate the $T$ source suffixes in lexicographic
order. Give each suffix a disjoint interval of $u_b$ consecutive cells:

1. Start the cursor at zero. Before a new suffix whose first difference from
   its predecessor is at absolute stage $i$, round the cursor **up** to a
   multiple of $R_i$, leaving a multiple unchanged. The first word starts at zero.
2. If the next $u_b$ cells would straddle an incoming-slot boundary, move
   the cursor up to that boundary. This preserves alignment since $R_i\mid R_a$.
3. Assign the interval and advance the cursor past it.

To check overflow, multiply cell counts by $c=P_a/2^{d_b}=p_b/T$.
Total assigned mass is $c T u_b=p_b u_b$. Rounding at level $i$ occurs
at most $P_i/P_a$ times and costs less than $R_i$ cells each. At the terminal
level the grid is one cell, so no rounding occurs there. Thus total
rounding mass is at most $\sum_{a<i<b}p_i$. Also $u_b\le R_a$ since
$T u_b\le u_a R_a$ by the budget and $T\ge u_a$.
Up to and including the first attempted overflow there can be at most
$u_a$ boundary bumps, each wasting less than $u_b$ cells. Indeed a cursor
not yet overflowing rounds to at most $u_a R_a$, itself aligned on all
grids, and each bump crosses a distinct boundary. Hence bump mass is at most

$$
 c u_a u_b=(u_a/T)p_b u_b\le\varepsilon_j.
$$

Thus even that first attempted overflow would use at most
$u_b p_b+\sum_{a<i<b}p_i+\varepsilon_j\le u_a p_a=c u_a R_a$,
a contradiction.

The incoming slot and bits through any stage $i$ specify an aligned interval
of $R_i$ cells. All occupied cells in it have the same source prefix through
$i$: every boundary between differing prefixes was aligned at its first
difference, hence also at every later grid. At $b$, the address specifies
both the suffix and its terminal slot (offset in its assigned interval).
Unused addresses may be rejected. The same finite table works at every
incoming source prefix because the tree is level homogeneous.

Finally, each suffix determines its incoming slot **without knowing the
terminal slot**. For consecutive cuts $a,b,c'$, read source digits through
$c'$; the suffix in $(b,c']$ fixes the terminal slot at $b$.
Encode the suffix in $(a,b]$ with that slot, sending only the local address
bits on the prescribed schedule. At the first cut send its incoming slot as
the initial message. These local choices agree at every cut by construction.
There is no recursion to an unknown terminal horizon. ∎

**Complexity.** Suppose additionally $d_n=n+O(\log(n+2))$, with $d_n$
computable in time polynomial in $n+1$. Then $u_a\le K/p_a$ is polynomial
in $a+2$, $j\le a$, and the first cut overshoots its target by a factor
at most three. Thus $T$ is polynomial, and $P_b/P_a>2^{b-a}/3$ implies
$b-a=O(\log(a+2))$. The same holds for the next block. Enumerating all
suffixes *within a block*, computing their first differing stages and doing
exact arithmetic take polynomial time and space in the stage index:
widths and dyadic denominators have $O(b+1)$ bits, and the local charge
denominator is polynomial. Recomputing all prior cuts still costs polynomial
time, not necessarily polynomial in $\log n$. The source lookahead is
$O(\log(n+2))$ stages. Path-oracle queries count as unit operations here.
Charge the actual cost of sourcing those digits separately. Neither a
constant per-packet latency nor affordable real-time computation follows.

**Executable check.** Run `python3 -B sustainable/effective.py`. For
$d_n=n+2\lceil\log_2(n+1)\rceil$ and a second calendar advancing the next
even stage's bits to every odd stage, **$K=1$** (no preamble information) is valid.
Indeed $\sum_{n\ge1}2^{-2\lceil\log_2(n+1)\rceil}=1/2$ by dyadic grouping,
but the first term of $S$ is at most $1/8$, not $1/4$. Thus
$S\le3/8$ in both cases and $\eta=1/8$ works.
The program constructs the first two blocks, checks interval disjointness,
all deadline-prefix separations and the no-straddle invariant independently
of the rounding budget, decodes both ends of each occupied interval, and
samples linked encodings across the cut. Counts of cells checked by interval
are not counts of individually enumerated paths or infinite executions.

## 3. A sufficient initial alphabet cannot generally be computed from an index

Even for total computable nondecreasing $g$ promised to have convergent
series, there is no algorithm that takes its program index and always returns
a sufficient finite $K$ for the full tree. Given a machine, use $g(n)=n$
until it halts at step $s\ge1$. If it halts, hold $g=s$ for an additional
$s2^s$ stages and then resume unit slope. This is total uniformly in the
machine (simulate only $n$ steps), and the series always converges. If it
halts, the plateau contributes at least $s$. The uniform v1.6 lower estimate
forces $s\le C K$ for one fixed integer $C$. A proposed algorithm with
this constant hardwired would decide halting by bounded simulation. The
existence of such a fixed integer suffices for the contradiction; a sharp
numerical value is unnecessary.

Likewise the existence of any finite budget is undecidable on general total
computable monotone schedules: take $g=0$ until halting and increase by one
per step thereafter. The series converges exactly when the machine halts.
These reductions do not rule out finite certificates for particular schedules,
nor an algorithm with $K,\eta$ provided as in §2.

## 4. Exact boundary for bounded lookahead and finite-state decoding

**Theorem (uniform service window).** On the same path tree and deterministic
packet calendar, the following are equivalent, allowing some finite $K$
in each clause:

1. An exact code with **uniform** source lookahead $L<\infty$: the entire
   transcript through stage $i$, including the preamble, is determined by
   the first $i+L$ digits.
2. An exact code with at most $M<\infty$ persistent states at a deterministic decoder
   between stages, even allowing a time-dependent transition rule. Past
   transcripts are not freely reread. Past decoded digits, if available,
   are identical within each fixed source prefix.
3. There is an integer $B\ge1$ with
   \[
     d_{i+B}-d_i\ \ge B+2 \qquad\text{for every }i\ge0.
   \]

Clause 3 permits a **single code with both bounds**, even with finite local
tables independent of an absolute stage counter. The wire is slotted:
the device can distinguish stage boundaries and stream arbitrary surplus
padding without storing the whole packet. Such boundaries carry no additional
world information.

**Necessity.** In clause 1, among all paths with a fixed $i$-prefix,
there are at most $P_{i+L}/P_i\le 3\cdot 2^L$ distinct transcripts so far.
Use transcripts as states and take this as $M$. In clause 2 use actual
states. Let $f_i$ be the **minimum**, over $i$-prefixes, of the number
of reachable such states for that prefix; $1\le f_i\le M$. Choose a
minimizing prefix. Each of its $b_i$ continuations needs at least
$f_{i+1}$ distinct next states. A pair of current state and next packet
determines both the output digit and next state on that prefix. Consequently

$$
 r_i f_i\ \ge b_i f_{i+1},\qquad r_i=2^{d_{i+1}-d_i}.
$$

Choose $H$ with $2^H>3M$. Equality throughout any $H$-step interval
would imply $P_{i+H}/P_i\mid f_i$, since that ratio is a power of three
and the wire product is a power of two. But the ratio exceeds $2^H/3>M$.
At a strict step the ratio of the two sides is at least $1+1/(3M)$
by integrality. Multiplying over any $n$-step window yields

$$
 2^{d_{i+n}-d_i}
 \ \ge \frac{2^n}{3M}\left(1+\frac1{3M}\right)^{\lfloor n/H\rfloor}.
$$

A sufficiently large common $n=B$ proves clause 3. In particular,
asymptotic unit bits per stage precludes either uniform bound, independently
of how irregular delivery is.

**Sufficiency.** With a public clock one can preload the first $B$-digit
block and send the next during the current block: there are fewer than
$3\cdot 2^B$ possible words at each fixed starting phase. To avoid even a
time-dependent dictionary, choose $q$ such that $4^q\ge3(qB+1)$ and
group $q$ windows into blocks of length $m=qB$. As the starting phase
$\{i\log_3 2\}$ varies, the integer vector of subsequent ternary exponent
increments is determined by $\lfloor x+h\log_3 2\rfloor$, $1\le h\le m$,
for $0\le x<1$. Its entries jump at at most $m$ thresholds in total.
Thus at most $m+1$ fan patterns occur, each allowing fewer than $3\cdot2^m$
numeric words. Their union fits in a fixed $m+2q$-bit dictionary.
The thresholds can be sorted by exact rational power comparisons; their
endpoints introduce no extra patterns by right continuity.

Use $K=2^{m+2q}$ to send the first word. During each block send the next
word on the first $m+2q$ available bits and pad the rest. The decoder outputs
from the current block while buffering the next, using only finite tables
and bounded counters. The encoder needs at most $2m$ digits of lookahead.
The service inequality guarantees receipt by the cut, including on calendars
with empty packets. This proves both clauses. ∎

**Near-critical consequence.** For $d_n=n+O(\log(n+2))$ the logarithmic
order of lookahead in §2 cannot generally be reduced. Indeed take $M_n$
to be the maximum of the minima $f_i$ up to stage $n$, using transcripts.
The necessity proof on that prefix with
$H=\lceil\log_2(3M_n)\rceil+1$ applies without any infinite-state assumption.
If $M_n<n$, then $H=O(\log n)$; taking logarithms and using
$\log_2(1+1/(3M_n))\ge1/(6M_n)$ gives
$M_n=\Omega(n/(\log n)^2)$. This also holds when $M_n\ge n$.
For worst lookahead $L_n$ through stage $n$, $M_n\le 3\cdot 2^{L_n}$;
hence $L_n\ge\log_2 n-2\log_2\log_2 n-O(1)$. The same argument with
decoder states requires at least that many bits, up to an additive constant,
of worst-case persistent state somewhere through $n$. This is not a lower
bound at every individual stage. For the construction in §2, the live
slot and partial block address between stages take $O(\log n)$ bits if
calendar and code tables are provided separately; the working space to
generate those tables is not included in that last bound.

Using the stronger v1.6 lower estimate instead of elementary divisibility,
[the reduction review, §1F](PRIOR.md#f-two-quantitative-consequences-of-the-reduction)
improves this to $M_n=\Omega(n/\log n)$ and gives a pointwise result for
regular calendars.

**Formal boundary.** [VMargin](lean/VMargin.lean) and
[VWindow](lean/VWindow.lean) treat bounded positive integer slot flows and
the uniform service window; [VInterface](lean/VInterface.lean) reduces a
deterministic state update on a full tree to such a flow, with either
bounded state or state locality. To apply state locality in clause 1, use
the whole received transcript so far as state. The mapping from an
operational encoder to those hypotheses, the fixed dictionary implementation,
and the quantitative lookahead estimates here are hand arguments.

## 5. Causality and latency

With **no** anticipation, the initial message cannot depend on future digits.
Two paths with the same $i$-prefix have identical previous transcripts.
Their next digit can be arbitrary among $b_i$ possibilities. Thus
$r_i\ge b_i$ at each step is necessary and sufficient by direct digit
coding, with no uncharged hint about the future. The minimum cumulative
service if the delivery profile itself is selectable is then
$2\lfloor n\log_3 2\rfloor$ bits through $n$, not $n+o(n)$.
This conclusion uses the ability to schedule two bits at each ternary stage,
not a constant instantaneous bit rate.

If source digit $i$ only arrives at its own slot, §2 does not apply. If it
arrives earlier, the relevant condition is actual availability before packet
generation, with time also reserved for computation and transport. A finite
lookahead measured in **stages** need not correspond to fixed physical lead
time, and finite runtime per prefix need not fit one physical interarrival
interval. Results for partial, delayed or path-dependent observations require
a separate information model.
