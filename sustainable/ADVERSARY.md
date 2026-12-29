# Adversarial review: where the proposed rate laws break

**Scope.** Separate AI-assisted mathematical review, not human peer review.
The arguments here are hand proofs unless a linked declaration is explicitly
identified. They test the quantifiers, calendar and accounting assumptions;
they are not observations of deployed systems.

## 1. The irregular-calendar trap

Number deadlines from one and write $x_i$ for the digit due at $i+1$. Write $P_n=3^{\lfloor n\alpha\rfloor}$,
$\alpha=\log_3 2$, $b_i=P_{i+1}/P_i$ and
$\theta_n=P_n/2^n=3^{-\{n\alpha\}}\in(1/3,1]$.
Use the full product tree, advance knowledge of source digits, deterministic
path-independent packet sizes, arbitrary finite $K$ initial messages,
reliable cumulative delivered bits $d_0=0\le d_1\le\cdots$ integral, and
exact irrevocable decisions. There is no minimum of one bit per step here.
The signed surplus $d_n-n$ is **not** truncated at zero.

The [integer transport test](lean/VPulse.lean) uses

$$
 U_0=K,\qquad U_{i+1}=
 \left\lfloor 2^{d_{i+1}-d_i}U_i/b_i\right\rfloor .
$$

For a sender given the path, feasibility is positivity at every stage.
If using the v1.7 observation/helper model the source condition is separate.
The normalized quantity $F_i=P_i U_i/2^{d_i}$ never increases. These
statements retain the integer floors; replacing them by fractional flow would
miss the original critical obstruction.

**One-sided sum test.** For arbitrary such $d$, convergence of
$\sum_{n\ge1}2^{n-d_n}$ suffices for some finite $K$. Indeed the
normalized loss $F_i-F_{i+1}$ is less than $P_{i+1}/2^{d_{i+1}}$,
so taking $K$ larger than the total of those upper bounds keeps every
$F_i>0$. For computable calendars there is even an explicit encoder with
slack as in [EFFECTIVE §2](EFFECTIVE.md). Necessity holds in the original
regular regime, by [the previous weighted theorem](../rate/math/VerifiedRate.lean)
and [the regular-calendar reduction](lean/VClock.lean). It fails outside it,
even with nonnegative surplus, asymptotic unit rate and logarithmic excursions.

### 1.1 A working calendar with infinitely many exact saturations

The number $\alpha$ is irrational by unique factorization. Its rotation has
a dense orbit from every starting point: pigeonhole among sufficiently many
multiples gives a positive step count whose angular displacement modulo one
has arbitrarily small nonzero absolute value. Repeating that step up to one
full revolution gives a net of that mesh, in either direction. Hence each
open interval is visited arbitrarily late. This applies also to $\theta_n$
on $(1/3,1)$ by the displayed formula.

The simplest obstruction to a converse is to choose cuts
$0=n_0<n_1<\cdots$ with strictly decreasing $\theta_{n_j}$ and put
$d_i=b$ for $a<i\le b$, where $a=n_j,\ b=n_{j+1}$. The whole block
is sent in its first packet, since
$P_b/P_a=2^{b-a}\theta_b/\theta_a<2^{b-a}$. No initial information is
needed. Every endpoint contributes one to the proposed sum. Large isolated
overshoots here could, however, obscure comparison of average rates.

**Stronger construction.** Retain $n_0=0$. For each $j\ge1$, take
$n_j>n_{j-1}$, $n_j\ge2^j$, with

$$
 \tfrac12+2^{-j-2}<\theta_{n_j}<\tfrac12+3\cdot2^{-j-3}.
$$

The first such integer is computable by exact power comparisons. Consecutive
cuts $a=n_j,\ b=n_{j+1}$ satisfy
$\theta_a-\theta_b>2^{-j-4}$, including $j=0$.
On each block use

$$
 g(i)=6+2\lceil\log_2(i+1)\rceil\quad(i\ge1),\qquad
 d_i=\min\{b,i+g(i)\}\quad(a<i\le b).
$$

This calendar is nondecreasing even across cuts, has $d_i\ge i$,
$d_i/i\to1$, and $d_{n_j}=n_j$. It has an exact code with $K=1$.

To see this, start the block with one slot per source prefix and update its
local forward capacity by the same recurrence. The initial normalized mass
is $\theta_a$. Up to the last stage $h$ strictly before full delivery
($d_h<b$, possibly $h=a$), its total loss is less than

$$
 \sum_{i>a} 2^{-g(i)}
 \le \frac{1}{64}\sum_{i>a}(i+1)^{-2}
 \le \frac{1}{64(a+1)}
 <\theta_a-\theta_b.
$$

Consequently $P_h U_h/2^{d_h}>\theta_b$, now with $U_a=1$ local to
the block. The remaining $b-d_h$ bits arrive together at $h+1$, and
all later packets in the block have radix one. Their nested integer
divisions combine exactly:

$$
 U_b=\left\lfloor\frac{2^{b-d_h}U_h}{P_b/P_h}\right\rfloor\ge1.
$$

This last compression is essential: charging a full rounding unit at every
saturated tail stage would not prove the claim. Each block can be computed
independently: set terminal slot zero, then for each digit $x_i$ at stage
$i+1$ divide $x_i U_{i+1}+s_{i+1}$ by $2^{d_{i+1}-d_i}$.
Use the quotient as the preceding slot $s_i$, and transmit the remainder.
The capacity inequality keeps each quotient in range. The receiver inverts
the update by division by $U_{i+1}$. Each initial block slot is zero.
Thus the construction needs finite, possibly very long, advance source
access per block. It is not a bounded-lookahead construction.

**Envelope corollary.** Fix any regular ceiling $n+g(n)$ in the original
regime. There exists a working calendar satisfying
$n\le d_n\le n+g(n)$ with $d_n=n$ infinitely often, for some finite
$K$, **if and only if** $\sum 2^{-g(n)}<\infty$.
Necessity follows by [prefix dominance](lean/VClock.lean) and v1.6. For
sufficiency choose the same windows for $\theta_{n_j}$ but take the
cuts so late that the tail after $n_j$ is below $2^{-j-4}$.
Prepay the first block in $K=P_{n_1}$ messages, using $d_i=i$
there. All later blocks work by the preceding calculation with this
new $g$. The construction of cuts is effective if a computable tail
bound and computable schedule are supplied. Existence does not require one.

### 1.2 A superficially similar calendar that cannot work

For any exact code with finite $K$, the surplus along **all** powers of
two cannot be bounded above eventually. Suppose instead
$d_{2^j}-2^j\le C$ for all sufficiently large $j$, with integer $C\ge0$.
Writing $n=2^j$, the monotone $F_n$ is at most $K$ and at least
$2^{-C}/3$. It converges to a positive limit. The integer $U_n$
is between one and $3K2^C$; also $d_n-n\ge-\log_2(3K)$.
Thus

$$
 \theta_n=F_n\,2^{d_n-n}/U_n
$$

can have only finitely many accumulation values along these indices.

It follows that $x_j=\{2^j\alpha\}$, regarded on the unit circle, has a
finite nonempty limit set: apply the continuous circle-valued map
$-\log_3\theta\bmod1$ to the compact interval $[1/3,1]$.
But $x_{j+1}=2x_j\bmod1$. Its limit set is forward invariant, and the
distance of the orbit to that set tends to zero by compactness. For a finite
set, once the orbit is sufficiently close, doubling sends the nearest limit
point to the next nearest limit point and doubles the distance exactly.
Indeed take distances below both $1/4$ and one fourth of the minimum
separation of distinct limit points, omitting the separation condition for a
singleton. Convergence then forces the distance to be eventually zero.
An eventually finite doubling orbit would make $\alpha$ rational, a
contradiction.

In particular $d_n=\min\{2^{\lceil\log_2 n\rceil},n+g(n)\}$ for $n\ge1$
with the explicit $g$ of §1.1 has the same unit asymptotic rate and a
divergent sum, but **no** finite $K$ works. No assumption about normality
or equidistribution of binary digits of $\log_3 2$ is used. An arbitrary
subsequence of powers is not covered by this argument.

**Finite controls.** The backward recurrence in [effective.py](effective.py)
checks that the nine successive blocks ending at 7, 23, 31, 58, 104, 337,
738, 1139 and 1624 each need exactly one starting slot. With the dyadic cuts,
the minimum initial alphabet sizes at horizons 8, 256 and 1624 are 2, 3 and 3.
These checks test the two calendars but do not prove unboundedness.

### 1.3 What actually survives changes of regime?

- If $d_n$ stays within a fixed additive constant of a regular calendar
  $e_n$, the two are equivalent for existence of *some* finite $K$.
  An additional $c$ bits in the preamble can simulate a wire ahead by
  at most $c$ cumulative bits: concatenate the preamble extension and
  the wire into a fixed stream and replay the required prefixes.
  Anticipation is needed. Bounded jitter does not require actual monotonicity
  of surplus; the two sums also agree on convergence by constant factors.
- A unit average does not certify $d_n=n$. In particular the regular
  profile $n+2\lceil\log_2(n+1)\rceil$ works with $K=1$ since the
  v1.6 integer cost is at most $1+1/2<2$. The unit alphabet is the witness
  in [VBoundary](lean/VBoundary.lean). The [explicit code](EFFECTIVE.md) works with
  $K=1$ too.
- The prefix condition $K2^{d_n}\ge P_n$ alone is not sufficient:
  $K=1,d_n=n$ passes every such comparison and fails the series test.
  Conversely occasional $d_n<n$ need not kill the code: a fixed missing
  prefix of the working stream can be carried in the preamble.
- Prefix dominance is not a zero-lookahead result. Shifting two bits from
  the first ternary step to the preceding unary step gives greater cumulative
  early service but leaves no channel when an unforeseen ternary digit is
  first revealed. A sender with advance knowledge can use the earlier packet;
  a causal one cannot. The [uniform-window test](EFFECTIVE.md) quantifies a
  different restriction from pure prefix counting.

### 1.4 The system witness is rate-optimal, not pointwise maximal

[The system theorem](lean/VSystem.lean) imposes cumulative budget ceilings
at **completion** and lane occupancy over the preceding $L>0$ slots.
Take both cumulative ceilings to equal $t$ and one lane of length one.
The filling recursion gives $t$ itself, but inverting the bonus profile
gives zero completions at tick one because the profile requests three bits.
The first source digit is forced. Move the entire first packet to the second
deadline ($d_1=0$, otherwise keep the profile), output the first digit
without receiving anything, and replay both packets at the second deadline.
At positive ticks take the maximum of one and the old completion count.
This satisfies both ceilings, still increases by at most one per tick, and
has the same asymptotic rate despite improving the tick-one count.

**One permissible tightening.** If both cumulative ceilings must be met at
job start rather than finish, delay the completion witness by $L$ ticks:
$N'(t)=N(\max\{0,t-L\})$. Then $N'(t+L)=N(t)$, so the original completion
bounds become start bounds. Occupancy still holds: for $s\ge L$ translate
the original window by $L$; for $s<L$ its new end count is $N(s)=0$.
A fixed shift preserves the limiting lower rate, including infinity.
Conversely, start constraints imply completion constraints for nondecreasing
supplies. This equivalence does not provide a causal source, known future
service to an online scheduler, or protection against invalidation by a
previous deployment.

## 2. Countermodels to broader readings

Here an improvement chain is strict, acceptance and deployment are distinct,
and every rate specifies the unit counted. The following tests remove one
or more assumptions at a time. A countermodel rejects the stronger reading,
not the narrower statement.

| Stress case | Construction or attempted contradiction | Conclusion and indispensable condition |
|---|---|---|
| Zero marginal resources | Deterministic counter updates $n\mapsto n+1$, all charged rows zero, no lane duration; prescribe $N(t)=t^2$ on integer ticks. | Every finite tick has finite count, yet the limiting rate is infinite. The free rows are a mathematical abstraction, not evidence of free hardware. A positive unavoidable charge or another independent restriction is needed for a finite ceiling. |
| Perfect compression, perfect observation | Supply the entire certified rule and initial state; all future verdicts are computable. Even an all-path problem can have a full sender view. | No *new* external information is forced. A receiver lacking that view can still need wire traffic. Full observability does not imply tractable computation. |
| Correlation and unbounded reuse | Each improvement requires the same fixed hidden bit. Observe it once, then certify the whole sequence. | The minimal new external rate can be zero despite a nonzero initial information requirement. Add independent hidden choices at each stage to restore a linear counting obstruction. |
| Unlimited parallelism | Every check takes a full tick, but tick $t$ permits $t$ disjoint simultaneous checks for batch-compatible steps. | $\sum_{s=1}^t s=t(t+1)/2$ completions are possible absent other limits. A lower latency alone gives no constant ceiling. Require finite lane count or a serial dependency. |
| Strictly sequential dependency | There are $P>1$ lanes, each step takes $L>0$ ticks, and each next proposal needs the preceding deployment before starting. | At most one is in flight. The attainable rate is $1/L$ with immediate starts, not $P/L$. [The lane theorem](lean/VLatency.lean) needs parallel-ready jobs for its construction. |
| Finite-state updater | Require strict progress under a transitive irreflexive relation on a fixed $M$-element state set. | A repeated state would imply a strict self-comparison. At most $M-1$ advances occur. A cycle of locally preferred moves escapes only by abandoning strict transitive progress or counting additional state. |
| Restricted self-verification | Level $n$ certifies the successor task for $x\le n$; a fixed gate permits increasing the level by $1$ to $n+1$. | Coverage grows indefinitely with preserved relative soundness. This does not certify unrestricted programs, remove the trusted invariant or supply the physical cost of the upgrade. See [VFeedback](lean/VFeedback.lean). |
| Noncomputable policy | A unique correct action is selected by a noncomputable bit at each visible integer input. Every information cell is pure. | Set-theoretic feasibility survives, algorithmic feasibility fails. [EFFECTIVE §1](EFFECTIVE.md) gives a full-path version. |
| Degenerate utility | Constant utility permits no strict improvements. Conversely $U_n=1-2^{-n}$ permits infinitely many, with $U_n<1$. | For a strict bounded utility chain, gain per unit time tends to zero even if step throughput diverges. A fixed positive step floor removes this count inflation. A relative floor needs a positive starting utility for geometric growth. |
| No intermediate decisions | At a single terminal horizon $h$, send the rank of the whole path in $h$ bits since $P_h\le2^h$. | One terminal decision is not a coherent code for all deadlines. Removing time restrictions also permits arbitrarily slow progress, e.g. $\tau_n=n^2$ gives rate zero. |
| Adaptive deadlines | If path-dependent finishing times are visible without charge, choose slot $3i+x_i+1$ for digit $x_i\in\{0,1,2\}$, $i=0,1,\ldots$. | A clock alone can convey the source, with no payload bits. Fix the calendar independently of the path or include timing choices in the transcript alphabet. |
| Improving verification efficiency | First $n$ jobs consume work $\sum_{i=1}^n1/i$ on a unit-speed server with no setup cost. | Harmonic divergence prevents finite-time explosion; work is $\Theta(\log n)$, so exponential count is possible. Job complexity must be charged at actual marginal cost. A fixed positive independent cost restores the linear cap. |
| Perfect batching | One valid arithmetic certificate specifies a run of $k$ deterministic increments. | A single certificate can support $k$ logical steps. If only the endpoint is accepted/deployed, this counts **one** batch deployment, not $k$ deployments. Even writing $k$ separate records can reintroduce a linear cost. |
| Reusing the same resource twice | A single unit-rate processor is described as both the proposal and verification service. A job consumes one tick of each. | Separate row minima suggest one job per tick; shared capacity gives at most one per two ticks, attained by alternating. Require nonoverlapping budgets or explicit joint charging. |
| Deadline concentration | Two length-two checks finish at tick four on one lane after none at tick two. | Every cumulative area bound passes; the two checks overlap. [The occupancy condition](lean/VLatency.lean) detects the violation. Averages need not certify a proposed schedule. |
| Verification failure without control loss | Put every undecidable proposal in quarantine and keep deployment locked. Conversely bypass the gate for a single unsafe deployment with an empty queue. | Neither backlog nor a rejected verification proves an unsafe deployment. A definition based on unsafe deployment needs an explicit causal path to the protected event. |
| Correlated risk and rejection | Use a single Bernoulli $Z$ of probability $\delta$ for an unsafe acceptance at all stages, or reject every candidate. | In the first case every marginal is $\delta$ yet lifetime risk is just $\delta$; summability is not necessary. In the second, unsafe-acceptance risk is zero and verified throughput is zero. |
| Increasing raw capacity with missing truth | One observable report is compatible with two different required decisions in the same view, and the adversary can sustain that ambiguity. | Replicating the report at any rate does not separate the pair. To infer verification from a bandwidth guarantee one needs a trusted source, timeliness and enough distinguishable evidence. |

## 3. Review verdict and residual tests

The most damaging generalization was **necessity of the old sum for arbitrary
cumulative delivery**. It is false, not merely unproved. The unrestricted
integer recurrence and the regular-calendar reduction address different
questions. A second boundary is that a capacity-level completion clock can
work with an anticipating encoder but fail with any fixed lookahead or
bounded decoder state. The successful algorithms here assume a prescribed
source and calendar; no black-box feasibility test for arbitrary program
indices, finite per-tick CPU guarantee, or measurement of a live model follows.

The positive and negative burst constructions above test an **individual**
deadline profile. Optimizing freely over completion clocks, restricting
the sender to current observations, allowing unpriced timing signals and
charging the description length of each update are four further changes of
problem. Comparing their answers without preserving those changes would
produce a spurious contradiction.
