# Effort, dependence and useful yield under shift · open problem 4

**Verdict.** The public artifacts support a small matched reanalysis, a proof of non-identification outside those tasks, and a conditional extension to improving verifiers. They do not identify a general measured frontier for self-improvement. No model was queried. Below, “power” is the probability of accepting a genuinely valid improvement under a stated denominator. Electrical energy, if intended, would require independent device telemetry and a different measurement.

## What was actually measured

[Recomputation](checks/shift.py) from the [frozen route decisions](https://github.com/effacermonexistence/rcc-lean/tree/v1.8.0/experiments/route-memory) and [deadline sheet](https://github.com/effacermonexistence/rcc-lean/tree/v1.8.0/experiments/deadlines/frozen) · [output](evidence/replay.txt). The observations are logical rows, with many requests reused across cases. A YES here is a **proxy** for acceptance: no actual system upgrade or dangerous deployment was tested.

| Regime | Retained groups | Logical probes / 16 | Logical input + output tokens / 16 | Positive hits / 8 | Spurious positives / 8 |
|---|---:|---:|---:|---:|---:|
| Optional search | 8,4,2,1 | 0 each | 2384,2364,2384,2384 | 0 each | 0 each |
| Supplied answer evidence | 8,4,2,1 | 0 each | 2272 each | 8 each | 0 each |
| Required | 8 | 31 | 6653 | 8 | 0 |
| Required | 4 | 31 | 6623 | 4 | 0 |
| Required | 2 | 31 | 6623 | 2 | 0 |
| Required | 1 | 31 | 6623 | 2 | 0 |

Even within required search, equal measured effort at $k=4,2,1$ does not determine hit rate. At $k=2,1$ the positive-case miss indicators on matched routes have joint counts $00,01,10,11=(1,1,1,5)$. Thus simultaneous misses have mass $5/8$ versus the product $9/16$; Pearson correlation on these eight fixed rows is $1/3$. This is **cross-condition coupling on the same route**, not correlation over repeated deployments. A combined oracle that took YES if either of those two policies did so would detect only $3/8$ of positives on this sheet. This is a retrospective calculation, not an independent tested policy. In the separate deadline study 22 distinct requests (2,146 input and 154 output tokens) all returned HOLD. Zero unsafe installs with zero installs do not imply a useful verifier.

**Bounded shift stress, not new data.** Keep the observed route-specific outcomes fixed and change the conditional distribution of the eight positive routes from uniform within total variation $1/4$. For a hit set of mass $p$ containing both hits and misses in its domain, the sharp interval is $[\max(0,p-1/4),\min(1,p+1/4)]$: move mass between the two nonempty sides. Empty and universal hit sets are fixed. The required-search ranges for $8,4,2,1$ are respectively $\{1\},[1/4,3/4],[0,1/2],[0,1/2]$. There is no license to transport these intervals across changes to the conditional response or to previously unobserved routes. No new observations, estimated shift radius, independent repetitions or statistical test are implied.

## Exact identification boundaries

- Suppose among accepted cases $s,b,r$ are known safe, known bad and unlabelled. Among declined cases $d,e,u$ have the same meanings. With missing-safe counts $x\in[0,r],y\in[0,u]$ the bad-accept count is $b+r-x$ and power is $(s+x)/(s+x+d+y)$ where defined. Every integral completion in this rectangle is possible without other restrictions. The power bounds for positive denominators at both endpoints are $s/(s+d+u)$ and $(s+r)/(s+r+d)$. If an endpoint has zero denominator, restrict the rectangle to strictly positive denominators before optimizing; a metric may be undefined. The exact joint count constraints, not independent marginal choices, are [Limits.exactCounts and extreme](lean/Limits.lean).
- With $p$ failures per condition on $n$ paired cases, the union count can be **any integer** from $p$ to $\min(n,2p)$ by varying the overlap (`twoRisks`). Across many dates with only marginals known, nested events realize the largest marginal as union probability, while interval packing up to unit total mass realizes the capped sum. Thus neither marginal rates nor repeated effort alone identify lifetime harm. Uniformly safe continuation and permanent failure after an identical finite capture are observationally indistinguishable (`shift`). With at least one accepted and one declined opportunity, switching which class is valid under unconstrained future shift can also reverse power without changing the observable action mix.
- The published survival product uses $h_i=\Pr(\text{first failure at }i\mid\text{survived to }i)$, not the raw marginal. It follows from conditional probabilities, no independence required. A permanent common fault of probability $p$ repeated each time has $h=(p,0,0,\dots)$; independent failure per attempt $p>0$ has lifetime risk one. An upper error guarantee alone cannot be used as a hazard **lower** bound. The [published definition](https://github.com/effacermonexistence/rcc-lean/blob/v1.8.0/sustainable/Risk.lean) is an algebraic sequence, not a calibrated empirical mapping. Compare the distinct objective and hypotheses of [Tian & Ramdas, online FWER control](https://arxiv.org/pdf/1910.04900#page=2).

## Can recursively improving checking efficiency defeat the zero-rate conclusion?

Yes, in a specified varying-efficiency regime. Fix all $0<a\le1$, $0<\delta<1$, a known deterministic price sequence $0<b_i\le D<\infty$, and nonnegative *real* work $w_i$. On a still-safe path each attempt produces one genuine gain unless it fails and stops. The attempt schedule is deterministic conditional on survival. Suppose
$$h_i\ge a\exp(-w_i/b_i).$$
For achievability require joint attainment of that envelope on the chosen schedule, not just separate pointwise opportunities. Define $A_N=\sum_{i<N} b_i$, $W_N=\sum_{i<N} w_i$. For one permanent schedule subject to lifetime failure probability at most $\delta$,

$$
\boxed{\min \limsup_{N\to\infty} W_N/N
=\limsup_{N\to\infty}(A_N/N)\log N.}
$$

Here log is natural, and $+\infty$ is permitted. This is an audit derivation, not a new claim of priority. The claim does not assume the price sequence appears merely by attempting improvements.

**Lower.** The risk budget gives $\sum h_i\le-\log(1-\delta)$ by the log product. Weighted Jensen yields
$$ A_N e^{-W_N/A_N}\le\sum b_i e^{-w_i/b_i}\le C,\qquad C=D[-\log(1-\delta)]/a.$$
Hence $W_N/N\ge x_N\log N+x_N\log(x_N/C)$ for $x_N=A_N/N$. When the displayed limsup is finite, $x_N\to0$ and the last term vanishes. When infinite it is bounded below by $-C/e$.

**Upper.** Choose a summable positive spend $\epsilon_i=c_\delta/[(i+2)\log^2(i+2)]$ with sum at most $\delta$. Buy $w_i=b_i[\log(a/\epsilon_i)]_+$. Simultaneous attainment gives $h_i\le\epsilon_i$ and hence the lifetime budget. For every $N$ this same schedule costs at most $A_N(\log(N+2)+2\log\log(N+2)+O(1))$. If the target limsup is finite the relative lower-order terms contribute $o(1)$ after division by $N$. This proves the claim. For divergent target the schedule is feasible but no feasible schedule has finite upper mean.

**Implications.** With a strictly positive additional serial time $c$ per gain, unit work speed and no other bottleneck, the best lower completion rate on surviving paths is $1/(c+\limsup x_N\log N)$, using inversion of successive completion times. Constant positive price restores the archive's zero linear rate. For $b_i\sim b/\log(i+2)$, $A_N\sim bN/\log N$ (e.g. compare successive differences), giving $1/(c+b)$. For $b_i=o(1/\log(i+2))$, the extra asymptotic charge vanishes; the rate is still at most $1/c$. This is **not** a worst-path guarantee, or a model with arbitrary rejections, variable power or rounding up individual costs. If restricted to integer work, rounding can change a finite constant.

**Lean boundary.** [Limits.charge, learningCut, learningUpper](lean/Limits.lean) verify a separate discrete finite-prefix method: for nonnegative integer bit exponent $k_i$ and scaled prices $b_i\le D$, charge deficit at exponent $m$ by $2^{m-k_i}$ when $k_i<m$. Then
$$m A_N\le\sum b_i k_i+D\sum_{k_i<m}2^{m-k_i}.$$
Under a bound on $\sum 2^{-k_i}$ choose $m=\lfloor\log_2 N-2\log_2\log_2 N\rfloor$ for sufficiently large $N$; the second term is $o(N)$ for fixed $D$. The proof checks the finite inequalities. Real limits, probabilities and Jensen above are **hand** results. For fixed $b_i=1/\kappa$, the old precise $N$-job convex lower bound also follows by Jensen on $-\log(1-a e^{-\kappa w})$; equality requires equal work and an attainable lower hazard. Reusing a shared certificate need not meet this premise.

## What would answer the measurement question?

Fix a protected invariant, a measurable improvement threshold, and attempt versus deployment IDs. Randomize effort within matched tasks and independent lineages, retain HOLDs, failed ancestors and rollback cost, and independently adjudicate **declined as well as accepted** proposals, or retain known audit-sampling probabilities. Measure unsafe acceptance per opportunity and per unsafe proposal, useful acceptance per valid proposal, latency and deployment-weighted throughput. Estimate conditional first-failure hazards on at-risk histories. Block correlated observations by lineage and shared verifier, and compare predeclared shift regimes to a frozen reference with overlap checks. Keep separate a regime change in task prevalence and a change in conditional error. No such identified panel exists in the inspected public experiments. This is a design, **not** an executed frontier-model study.
