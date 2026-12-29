# Maximum sustainable verified self-improvement rate

**Ben Bae · Lua (AI collaborator) · Omar AGI**
RCC (Recursive Collapse Constraint) · v1.8.0

[English paper](../paper/sustainable.pdf) · [한국어](KOREAN.md) · [Definitions and timing](REDUCTIONS.md) · [Formal claims](STATUS.md) · [Prior art](PRIOR.md) · [How to rebuild](BUILD.md)

## Executive summary

A system can propose thousands of changes without verifying any of them. It can also prove a whole family of changes with one argument. A count per second is meaningful only after specifying what counts as an improvement, which facts are necessary to certify it, how they arrive, and what operations the checker must perform.

There is **no single universal speed limit**. For one precisely specified model we obtain an exact maximum, not just a ceiling. Let B be cumulative usable bits, U the feasible cumulative count from the remaining budgets and opportunities, P the number of independent lanes and L their positive occupancy time. For the full v1.6 tree and v1.7 trusted origin, assume that the source can distinguish all required paths with its allowed hint. With anticipation, independent budgets, prepared jobs and adjustable deadlines:

$$
\boxed{R_{\max}=\min\left\{\liminf_{t\to\infty}B(t)/t,
                   \liminf_{t\to\infty}U(t)/t,\ P/L\right\}.}
$$

The wire term is in updates per tick **only because** the specified tree has unit asymptotic information growth. This is not a dimensional conversion for general AI. A single schedule attains the bound with one possible preamble value. [Clock proof](REDUCTIONS.md) · [Formal optimizer](lean/VSystem.lean) · [Full-source theorem](lean/VEnd.lean)

The boundary has three different answers. At one usable bit per tick, demanding precisely one decision per tick forever is impossible. A schedule with logarithmically many extra bits can nevertheless attain one decision per tick **on average in the limit**. With fixed finite receiver memory or fixed stage lookahead per design, one becomes a **supremum only**, even though designs with larger finite buffers get arbitrarily close.

![Finite deadline ratios](figures/critical.svg)

The red and green sequences both approach one. The red calendar fails indefinitely for every finite preamble even though K=1 works through the displayed horizon of 4,096. The green one has a single infinite code. The grey line is a demand, not a successful implementation. [Exact CSV](figures/critical.csv)

## Definitions

A state S contains the operative program, checker, memory, obligations and protected invariants. A generator proposes a successor. Evaluation measures it; verification establishes a claim under a contract. Acceptance authorizes the particular transition. Rejection or HOLD grants no credit. Deployment changes the running state. Link each event by candidate, predecessor, checker version and specification. If deployment is required before recursion, measure progress on that deployed subsequence, or prove a bounded lag and no permanent losses. A check mark alone does not establish utility.

Write S′≻S for genuine admissible progress. Examples: strict coverage expansion with no lost guarantees, a positive utility increment above a fixed floor, an increase of at least a designated relative factor from a positive base, or componentwise preservation and one strict gain in a vector. Specify capability, safety and verifier coverage separately. Two incomparable vectors do not automatically constitute progress in either direction. An upgrade changing the verifier must preserve the trusted transition contract. [Utility and feedback models](RESOURCES.md)

Nᵥ(T) counts distinct **genuine, certified and accepted** transitions by T. When comparing implementations use the same utility, granularity and safety gate. A simultaneous batch may count k only if all k ordered intermediate transitions have this status. Counting k proof implications is not counting k deployments. Every finite T admits finitely many such events. Let Π be the stated admissible policy class, including the chosen action set, information, resource, safety and reliability requirements.

$$
 R_v(\pi)=\liminf_{T\to\infty}N_v^\pi(T)/T,\qquad
 R_{\max}=\sup_{\pi\in\Pi}R_v(\pi),\qquad
 G_v(T)=\frac{U_{\rm util}(S_{N_v(T)})-U_{\rm util}(S_0)}{T}.
$$

The ceiling U(t) is a count, not utility. A flat or bounded utility can give zero long-run gain even when counts are large. A fixed positive increment and bounded utility force zero throughput. If Π is empty report infeasible, not an attained maximum. Add the idle policy explicitly if allowed.

| Quantity | Convention |
|---|---|
| Instantaneous | Per-tick increment; in continuous time use a counting measure or specified window, not the derivative of a staircase. |
| Peak | Supremum over windows of one fixed duration; may be infinite. |
| Average | Count divided by a stated elapsed time. |
| Sustainable | Lower asymptotic average of one policy. |
| Guaranteed | Infimum over admitted worlds, or over all paths of an adaptive adversary, of that policy's lower rate. A uniform finite-time lower envelope is stronger. |
| Expected | State whether taking E[liminf N/t] or liminf E[N]/t. The latter can be larger: independent bursts are not needed. For example take one random tick J with Pr(J=j)=2⁻ʲ for j≥1 and emit 2ʲ events then forever stop. Every path has rate zero, but E[N(t)]=t at integer times. |
| Almost sure | Greatest r with Pr(liminf N/t≥r)=1; distinct from a quantile or a mean. |
| Horizon optimum | sup over policies of N(T)/T. Optimizers may depend on T. With a choice of arbitrary finite fuel made once at startup, the best finite count through every T can be T, yet every fixed policy eventually stops. |

## Research questions A–R

| | Answer under the named assumptions |
|---|---|
| **A** | For the full-tree model use the displayed minimum and the source test. For constant independent production rows use the least supply/positive charge ratio and the lane cut. For incompatible modes optimize over the actual feasible set. No policy-free value follows from the resource names alone. |
| **B** | A closed certifiable family can need zero new facts. For N independent r-bit obligations on a blank view under exact full-product support, rN distinguishing bits are necessary and sufficient in an unrestricted batch; target rate ρ costs rρ bits/time. Fixed hidden facts can be reused. Inaccessible conflicts can make no allowed source adequate. |
| **C** | The fixed tree with flexible anticipation requires lower wire slope at least ρ, and equality suffices in the clock model. Individual deadlines require the prefix test, not that mean. For a fixed b-bit bill on a different job model use bρ. With zero lookahead the source digits here cost two bits on each ternary step. |
| **D** | For c independent compute units per transition, cρ. For arbitrary nondecreasing bills W(n), sustained linear supply must cover ρ times limsup W(n)/n under the bankable model. Distinguish initial credit, strict deadlines, zero supply and the unattained infimum. |
| **E** | No universal finite maximum. Positive unavoidable costs against finite supplies give bounds. Free relevant rows and an unconstrained locally finite clock can realize infinite lower rate. |
| **F** | Yes. Reusable facts, proof schemas, batching and shrinking marginal work can make a resource grow more slowly. This cannot happen for a positive unavoidable independent per-step charge. |
| **G** | Yes under a preserved invariant, a viable progressive policy, adequate observations and timely resources. An unresolved required conflict defeats exact verification. Choosing a safe alternative can change the obligation. |
| **H** | Sometimes. With integer service v(n), positive startup and monotone improvement of v, the unconstrained feedback maximum is sup v(n), attained by the work-conserving recursion. A dead start, other bottlenecks or broken trust can block it. |
| **I** | Superlinear counts are impossible with any required positive charge against O(T) supply, bounded strict-state space, bounded utility with fixed step floor, or a fixed serial time floor. The relevant condition is a bound on the whole prefix bill, not the cheapest step. |
| **J** | Growing capacities, decreasing costs and verified summaries give constructions. [Growth table](RESOURCES.md) covers linear, T log T, polynomial, exponential and double exponential representatives. An infinite count before a finite time is excluded. |
| **K** | With FIFO, delay is unbounded exactly when every proposed uniform lag misses some prefix. Permanent growth of backlog uses the stronger eventual interval-excess condition. A serial generator that waits can slow down instead of building a queue. |
| **L** | No. Loss is defined here as unsafe deployment. Deferral can fully contain overload. A bypass can happen without harm. One bad unverified deployment can violate the invariant with no backlog. |
| **M** | Yes. One fixed finite batch-size design at a time gives an open endpoint. So does optimizing over finite receiver sizes at unit service on this tree. |
| **N** | Yes. The one-preamble-value, twice-log calendar attains unit average even though exact saturation on every prefix fails. |
| **O** | Counting, information ordering, disjoint cells, generalized inversion, finite LP duality, service recurrences, condensation and survival products reduce to established methods. [Reduction matrix](PRIOR.md) |
| **P** | The strongest new candidate for scrutiny is the computable compatible-stream selector with slack and no supplied tail modulus. Its proof is by hand, with finite checks. No priority established. The inherited fixed-tree lower bound is not counted again. |
| **Q** | Measure reachable targets per real observation, trust and timing of external feedback, lookahead, valid checker updates, task utility, deployment lineage, parallel contention, memory scope, marginal and amortized bills, failures conditional on survival and distribution shift. No rate for a named lab is inferred. |
| **R** | The [status ledger](STATUS.md) and [stock](INDEX.md) and [analytic](evidence/analytic.json) inventories separate checked results from assumptions and hand deductions. The full timing criterion and both real critical exponents use the proved Matveev dependency, not a free mathematical conjecture. |

![Service and backlog](figures/backlog.svg)

[Risk frontier](RISK.md) · [Inverse resource table](figures/frontier.csv) · [Irregular calendars and falsifiers](ADVERSARY.md) · [Computable code](EFFECTIVE.md) · [Reproduction](BUILD.md)
