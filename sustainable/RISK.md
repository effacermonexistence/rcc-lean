# Verification debt, control and lifetime risk

[Discrete queue proofs](lean/VQueue.lean) · [Real hazard proofs](Risk.lean) · [Adversarial cases](ADVERSARY.md) · [Verification scope](STATUS.md)

## 1. Do not equate applicants, work and improvements

At physical boundary t use G(t) proposals, A(t) admissions, V(t) completed checks, H(t) accepted patches and D(t) deployments. In the simple one-to-one in-order gated system D≤H≤V≤A≤G. Those counts are necessary checks, not proof of inclusion of the **same jobs**. Count only genuinely improved and certified transitions in Nᵥ. Do not count a failed check, a HOLD or repeated verification of one update as new progress. An unsafe acceptance and an unsafe deployment are different events. A false rejection loses progress. Abstention can preserve safety but destroy throughput.

The exact decomposition of outstanding candidates G−D in that pipeline is
(G−A)+(A−V)+(V−H)+(H−D). The terms can include permanently discarded jobs. They are not all a backlog. A fan-out of one certificate into several installations or a later rollback changes the accounting. Use a stable identifier and predecessor for each counted event.

For work, slot i adds aᵢ units **before** serving up to cᵢ units, initially empty. Costs include rework and prerequisite checking; service is work conserving with no reuse of idle service. Let X and Y be prefix sums of a and c on slots [0,t). With Q₀=0 and Qᵢ₊₁=[Qᵢ+aᵢ−cᵢ]₊,

$$
 Q(t)=\max_{0\le i\le t}\{X(t)-X(i)-Y(t)+Y(i)\}.
$$

The choice i=t supplies zero. Split it off and the previous maximum gives the recurrence. Thus bounded backlog iff these interval excesses have a uniform upper bound. This is [v1.4 Service.window and stable](../independent-proofs/Service.lean), not a new theorem. Divergent backlog Q(t)→∞ iff for every b, eventually every t has **some** such interval with excess greater than b. Unbounded peaks alone do not imply divergence: admit j jobs then drain j jobs in successive cycles of increasing j. Constant average balance also does not imply bounded peaks.

For FIFO make the server process earlier work first, with locally finite arrivals. The unfinished portion of the prefix already admitted at s after d further slots is

$$R(s,d)=[Q(s)+Y(s)-Y(s+d)]_+.$$

The following are exact, not mean rate heuristics:

* All work in that prefix meets a common additional deadline d iff for every i≤s, X(s)−X(i)≤Y(s+d)−Y(i). For prescribed deadlines replace d by the allowed delay for that prefix. If jobs have different deadlines out of admission order, this is a prefix obligation, not a general scheduling theorem.
* Uniform finite delay iff one d works for all s. No uniform bound iff every d is defeated by some s,i. Unbounded waits need not include an infinite wait.
* A finite prefix is never completely served iff some s satisfies Y(s+d)<Y(s)+Q(s) for all d. With finite jobs and positive integer sizes this leaves at least one job starved. With infinite total service, FIFO excludes this starvation. Unfair scheduling does not.
* Constant a=2,c=1 diverges but every prefix eventually clears. A single initial job and c=0 has bounded queue and permanent starvation. If cᵢ≥1, a uniform bound b on Q gives delay ≤b. If service is uniformly bounded above as well, bounded delay implies bounded work. Without an upper bound, a growing batch cleared on the next tick can have bounded delay and unbounded peaks.

See `Queue.delayed`, `arbitraryDelay`, `starvation`, `persistent`, `growing` and `finiteStarvation`. One stage per job with a separate constant information server and checker has the [v1.7 tandem formula](../endogenous/lean/ETiming.lean) instead; summing independent stage capacities double-counts neither overlap nor contention only if the hardware is actually separate.

## 2. What control loss means here

Fix a protected invariant J on the actual post-deployment state. **Loss** means at least one deployed transition violates J. **Bypass** means at least one deployed transition lacks its required valid certificate. With a sound check on the actual deployed artifact, Loss implies Bypass by contraposition. Bypass can occur without harm; overload can persist under a fail-closed policy without either event. Conversely one unsafe unverified deployment suffices even with Q=0. An invalid checker or a different installed artifact removes the soundness premise.

If D(t)≤V(t)≤bt+a and every deployed transition needs its own check, sustainable deployment rate is at most b. If generation grows faster and every proposal is admitted and must be served, the count deficit diverges when its lower rate exceeds that upper bound. This does not force loss: throttle, reject, defer, or increase the service envelope. If every proposal must be deployed by a bounded delay, then G(t)≤D(t+d) is necessary; the strictly faster input makes the **conjunction** of these obligations infeasible. It does not select which obligation an actual operator will violate. Batched proofs alter the unit in this comparison.

## 3. Exact chance constraint

Let Eᵢ be an unsafe acceptance at opportunity i. Include random inputs, adaptive choices and termination in one probability space; set Eᵢ empty after stopping. With S₀=1, define hᵢ=Pr(Eᵢ | no earlier unsafe acceptance) when Sᵢ>0, otherwise set hᵢ=0. Then Sₙ₊₁=Sₙ(1−hₙ) follows by conditional probability. Continuity of probability for decreasing events gives:

$$
 \Pr(\text{any unsafe acceptance})\le\delta
 \quad\Longleftrightarrow\quad
 \forall n,\ \prod_{i<n}(1-h_i)\ge1-\delta .
$$

No independence is required. A per-history upper bound conditional on every still-safe history implies the corresponding bound on the averaged hazard. If the adversary can move outside those histories or change the measurement distribution the guarantee needs re-establishment. A previous empirical error rate is not a uniform hazard bound.

[Risk.lean](Risk.lean) proves the finite-product equivalence for all n, and for 0≤δ<1 proves

$$
 \sum_{i<n}h_i\le\delta\ \text{ for all }n\ \Longrightarrow\
 \text{Budget}\ \Longrightarrow\
 (1-\delta)\sum_{i<n}h_i\le\delta\ \text{ for all }n.
$$

Indeed the loss Sᵢ−Sᵢ₊₁ is Sᵢhᵢ and 1−δ≤Sᵢ≤1 under the budget. The event-to-hazard reduction and the following probability statements are by hand. For δ<1 the exact equivalent log budget is Σ−log(1−hᵢ)≤−log(1−δ), with a unit hazard fatal. Summability alone does not set a tolerance. Repeating the **same** event of probability p gives marginal p every time but hazards p,0,0,…, so the lifetime probability is p. For marginal upper bounds δᵢ alone the largest possible union is min(1,Σδᵢ), realized by disjoint intervals up to the available unit mass. See [prior-art audit §L](PRIOR.md).

## 4. Sharp price of indefinitely shrinking hazards

This is a specified cost model, not a universal statistical law. Require a deterministic schedule of attempts on the surviving path. One genuine verified completion is delivered per successful attempt up to the first unsafe acceptance. Failure stops the path. In particular the rate below is conditional on no failure, not a worst-path guarantee. Suppose a check of effort wᵢ≥0 has conditional hazard at least $a e^{-\kappa w_i}$ with $0<a\le1,\ \kappa>0$. This lower envelope must actually be supported; pure upper bounds such as amplification guarantees do not imply it.

For N≥1, Wₙ total effort, N the prefix length, the tangent inequality $e^x\ge1+x$ at the mean effort and the preceding budget imply

$$
 (1-\delta)Na\exp(-\kappa W_N/N)\le\delta .
$$

Thus any nontrivial lifetime budget forces mean effort to infinity (`Risk.lowerWork`, `meanEscapes`). With δ=0 no finite first effort can pass. For fixed 0<δ<1 the sharper log-budget bound and Jensen applied to $-\log(1-a e^{-\kappa w})$ give the offline finite-horizon optimum **if that lower envelope is attainable**:

$$
 W_N^{\min}=\frac N\kappa
 \left[\log\frac{a}{1-(1-\delta)^{1/N}}\right]_+ .
$$

Reason: the function has derivative $-\kappa x/(1-x)$ and second derivative $\kappa^2x/(1-x)^2$ for $x=a e^{-\kappa w}<1$. Jensen forces the average effort at least the displayed value per check; equal efforts attain it. The singular endpoint x=1 is excluded by δ<1. Equivalently the best lifetime risk for N attempts at total W is $1-(1-a e^{-\kappa W/N})^N$. This is the finite rate–risk frontier when N is charged against a deadline budget W=CT. Only the tangent bound, not the convex optimization, is a Lean claim.

The leading asymptotic cost $N\log N/\kappa$ is attainable by **one permanent policy**, not by silently changing every past allocation with the horizon. For i≥0 put

$$
 \epsilon_i=\delta\log 2
 \left(\frac1{\log(i+2)}-\frac1{\log(i+3)}\right),
 \qquad
 w_i=\kappa^{-1}[\log(a/\epsilon_i)]_+ .
$$

The sum telescopes to δ. When the hazard equals the exponential law, hᵢ≤εᵢ. The mean-value theorem gives εᵢ of order $1/(i\log^2 i)$; summing the resulting efforts gives $(N\log N+O(N\log\log N))/\kappa$ by comparison with the integral of log. Round efforts up for integer work; the difference is O(N). With no other costs and constant C>0 work per unit time, invert this increasing bill to obtain optimal leading count $\kappa CT/\log T$ and sustainable linear rate **zero**. A higher fixed δ<1 changes finite throughput but not this asymptotic rate. Rejection, retries and abstention cannot be counted as purchases in this formula unless they satisfy its same yield and hazard model.

**A contrasting exact step in the frontier.** Fix a lifetime mode before the run. A strict mode guarantees a genuine verified deployment every two ticks. A fast mode uses a single reusable check of a shared latent condition: on a bad draw of probability p the first patch is unsafe and the process stops without credit; otherwise it certifies one genuine step per tick forever. With no mixing of modes, rate guaranteed with probability at least 1−δ subject to the same lifetime risk is 1/2 for δ<p and 1 for p≤δ<1. The fast mode has expected limiting rate 1−p, worst-case rate 0 for p>0, and does not have a constant almost-sure rate for 0<p<1. Thus tolerance **can**, but need not, buy a strict sustained gain. This is not an inference that a real deployment permits a shared latent check.
