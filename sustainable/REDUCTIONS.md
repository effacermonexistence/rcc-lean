# Physical clocks, opportunities and the transport reduction

[Time](lean/VClock.lean) · [Raw packet model](lean/VPulse.lean) · [System optimizer](lean/VSystem.lean) · [End-to-end theorem](lean/VEnd.lean) · [Real series tests](Phase.lean)

## 1. Version and units

The baseline is the published [v1.7.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.7.0), commit 8f1277ab9e31f8fe88973d52c888f1feba6adfc6. Its tagged ZIP was downloaded again and its full SHA-256 6490b2073600a86d8066515b1fa5b0c3f023218fe92e0f6ff79a111d2d79154a and 354 internal digests were checked before this release. This page uses the following exact conclusions, not an inference from the names.

| Existing declaration | Actual conclusion and boundary |
|---|---|
| [verifiedRate](../rate/math/VerifiedRate.lean) | There exists one positive natural c for every nondecreasing natural g with g(0)=0 and all H, comparing 2^g(H) times messages to the denominator-cleared bill in both directions. The quantified constant is not an experimentally fitted or sharp constant. |
| [realRate](../rate/math/VerifiedRate.lean) | Same uniform comparison for actual real finite sums, indexed by i=0,…,H−1 but exponent g(i+1). K counts labels, not bits. |
| [infiniteBudget](../rate/math/VerifiedRate.lean) | A common finite initial upper bound for all finite recurrences iff the real series converges. This alone is not a coherent, effective infinite encoder. |
| [jointLaw](../endogenous/Joint.lean) | For the surjective path target, one code indefinitely with some finite initial alphabet iff there is no pack of m+1 distinct target paths in a single view and the series converges. A trusted helper sees w, chooses one of m labels for the sender, not the receiver. The sender may anticipate all of the answer. |
| [autonomousIff](../endogenous/Joint.lean) | For m=1 replace the packing condition by constancy of the whole target path on each view. The view itself can contain an unbounded archive. |
| [insufficientTotal](../endogenous/Joint.lean) | No fixed K and fixed total extra bits b suffice at every horizon, even if g may be reselected at each horizon, under the regular clock. |
| [physicalRate](../endogenous/Joint.lean) | A restatement of realRate, not a second rate theorem. It contains no physical arrival or completion process. |

All seven are checked in the linked analytic build. The first two concern a combinatorial communication cost, the third a uniform bound, the fourth and fifth an existential source-and-transport criterion, the sixth an impossibility and the last a restatement. Finite backward cost, forward slots and decoding from a finite transcript table are integer algorithms. The representative and infinite-path selections are not resource bounds. None establishes hardware implementability. The [supplement](EFFECTIVE.md) supplies effective replacements only under the stated extra hypotheses.

## 2. Fixed physical calendar

Specify one tick, path-independent ordered deadlines τₙ, and dₙ the number of complete **usable binary positions at the receiver** by that deadline. Let τ₀=0, d₀=0, excluding the finite preamble K. Deadlines can coincide when the packet order within a tick is specified. Universally available channel positions may be padded with deterministic bits. Positions that passed before evidence could be encoded are not transferable time credits. A bit in flight is not yet available.

For a continuous, lossless, perfectly packable bit service b(t), dₙ=⌊∫₀^{τₙ} b(s) ds⌋ is appropriate if fractional service carries, the stream may be sent early, and all those positions can be used by that deadline. For a fixed propagation latency λ with no reordering, substitute (τₙ−λ)₊. If fragmentation discards fractional capacity use the actual packet counts. Parallel channels contribute summed counts only for independently usable coordinates with an agreed order; correlated reports do not multiply factual information.

Write cᵢ=dᵢ₊₁−dᵢ and rᵢ=2^cᵢ. The full fixed tree has P₀=1, Pₙ the greatest power of 3 at most 2ⁿ, and branching bᵢ=Pᵢ₊₁/Pᵢ. In particular 1/3<Pₙ/2ⁿ≤1. One deadline is one decision, not a physical second. Define g(n)=dₙ−n as a **signed** number. It starts at zero and is nonnegative and nondecreasing precisely when cᵢ≥1 for every i. [regularIff](lean/VClock.lean) proves the representation dₙ=n+g(n). Only then is Lean natural subtraction used to recover g. Packets of size zero are allowed in the general model; their radix is one.

**All schedules.** Let U₀=K, Uᵢ₊₁=⌊rᵢUᵢ/bᵢ⌋. Through depth H use the distinct prefixes in a view up to H in place of whole paths. At every horizon use the full-path condition D≤m. The exact wire test is U_H≥1 at finite H and Uₙ≥1 at every n indefinitely. Proof: at a depth-i node with w slots, each has rᵢ extensions. If every child needs v distinct extensions, children need disjoint bundles and bᵢv≤rᵢw. Reversing this implication realizes a partition by labelling the child slots. Thus the least backward count is obtained by ceilings from one at a leaf. Maximizing v forward gives the floors above. For an infinite horizon, take the finite conflict and inverse-limit arguments of [v1.7](../endogenous/README.md). [VPulse](lean/VPulse.lean) re-elaborates the same proof for whole packet exponents, including unary packets. This is a parametric extension, not an independent rediscovery of the 1.7 lemmas.

A larger cumulative schedule at every prefix is sufficient. In the forward calculation its capacity is at least the old capacity times 2 to the difference in delivered counts at that depth: induct using integer multiplication before division. See `prefixDominance`. This concerns a fixed source with anticipation. It is not an argument that an early unused channel can send a future unknown observation.

**Regular schedules.** Substituting rᵢ=2·2^(g(i+1)−g(i)) gives equality of every suffix recurrence (Time.compare), hence of actual feasibility by the two packet theorems (Time.transfer). Thus

$$
 K_H(g)\le 1+\sum_{n=1}^H 2^{-g(n)}\le C K_H(g).
$$

[Physical.deadline](Physical.lean) obtains the exact H-independent condition after sampling B at τ, for arbitrary B and τ whose composition has the stated regularity. It does not infer a sensor is accurate or that a physical process realizes B. For nonregular schedules the series Σ2^(n−dₙ) is sufficient, **not necessary**. [Two explicit calendars and their proofs](ADVERSARY.md) settle this by counterexample. Even dₙ/n→1, dₙ≥n and dₙ=n infinitely often do not settle feasibility.

**Increasing, decreasing and adversarial service.** Use actual cumulative bits, not the derivative. A per-tick service increasing like t yields Θ(t²) cumulative capacity; a declining rate proportional to 1/(1+t) has only logarithmic cumulative service; an integrable tail leaves only finitely many bits. If adversarial delivery admits a pointwise guaranteed schedule d⁻, the same prefix code works by consuming those positions only, given reliable ordered identification and anticipation. This is also necessary when one admissible trace actually attains that worst schedule. Taking the pointwise minimum over incompatible traces is not in general a necessity proof. If reports become unreliable, model their possible transcripts; disjointness on conflicting worlds must hold at each deadline. If the event of finishing itself communicates a choice, add timing to the output alphabet. See the [timing countermodel](ADVERSARY.md).

## 3. The critical point

For c≥0, g(n)=⌈c log₂ n⌉ for n≥1 gives summands between half and all of n^(−c). Convergence is exactly c>1. For g(n)=⌈log₂ n + α log₂ log₂ n⌉ use zero at n=0,1. For α≥0 the terms are nonincreasing from n=1. After condensation the k-th term, k≥1, lies between half and all of k^(−α). The threshold is **α>1**, with equality divergent. [Phase.lean](Phase.lean) proves both comparisons and [Physical.lean](Physical.lean) transports them to actual codes. For α<0 the eventual series dominates the harmonic series up to a constant. Clip or monotonically regularize only the finite initial portion if needed; the real expression is eventually increasing. The negative case is a hand extension. Positive power bonus n^γ, γ>0, dominates twice log eventually. A sublinear bonus can either converge or diverge. Replacing a finite preamble by arbitrary but fixed K changes no convergence threshold. An unrestricted infinite advice tape at the receiver can encode the answer and destroys the converse.

## 4. Exact optimizer with irregular supplies

Let B(t) be a nondecreasing integer cumulative wire service and U(t) the **jointly achievable** cumulative completion ceiling from all other bankable constraints, both zero initially. For example U may be the minimum of opportunity count and the individual row inverses from [RESOURCES](RESOURCES.md). There are P parallel-ready lanes of duration L≥1. The count N has N(0)=0, is nondecreasing, finite at every finite t and zero for t<L. Require N(t)≤U(t), N(t+L)≤N(t)+P, and d(N(t))≤B(t) for a full-path feasible calendar d. Prepared evidence can arrive before a completion. Admission in this model does not require an unpredictable future release. Lanes meter a separate resource. Infinite-code feasibility is required even if the chosen clock stops.

For full source support and D≤m the exact **attained** rate is

$$
 R_*=\min\left\{\liminf_{t\to\infty}\frac{B(t)}t,
                 \liminf_{t\to\infty}\frac{U(t)}t,\ \frac{P}{L}\right\}.
$$

If D>m the full-code class is empty even for the zero clock. Under the different convention allowing an idle policy with no code or only a finite correct prefix, the sustainable rate is then zero: a finite conflicting prefix already exists. A forced infinite service contract must instead report infeasibility.

**Converse.** Counting received prefixes at depth n gives Pₙ≤2^dₙ K, hence n≤dₙ+⌊log₂(3K)⌋. The extra finite constant vanishes in rate. The U cut is direct. Summing the occupancy bound over L-step windows gives N(t)≤P⌊t/L⌋. These statements are independent of the architecture used by the code.

**One optimizer, not a sequence of increasingly favorable experiments.** Put X(t)=min(B(t),U(t)) and fill the following cumulative count:

$$
 F(t)=0\ (t<L),\qquad F(t)=\min\{X(t),F(t-L)+P\}\ (t\ge L).
$$

This is the largest departure clock meeting the X and lane constraints by induction. For any lower rate r shared by X and P/L, the lower-cut proof in [VSystem](lean/VSystem.lean) transfers it to F. In real notation for each r′<r take X(t)≥r′t−C for all t, enlarge C for the first L ticks, and induct using P≥r′L. The converse follows from F≤X and occupancy. A finite minimum commutes with liminf in this setting. The proof uses one F for every strict lower rate.

Set d*(0)=0 and d*(n)=n+2⌈log₂(n+1)⌉. Release the largest n satisfying d*(n)≤F(t). This is [Boundary.completed](lean/VBoundary.lean). The bonus weights sum to 1/2 by dyadic grouping; the Lean proof instead bounds each finite sum by telescoping 1/(n(n+1)), strictly below one. Integer K=1 suffices. Increment spacing ≥1 means this inversion cannot increase any positive burst, so all lane and ceiling constraints are preserved. Its cost O(log(n+1)) is negligible relative to n; the proof `sameRate` establishes the transfer for each rational cut, even with uneven jumps or an infinite limiting lower rate. [System.optimum](lean/VSystem.lean) and [EndToEnd.frontier](lean/VEnd.lean) combine both directions. This optimum is for **liminf**, not finite-horizon optimality of this particular calendar.

For a prescribed positive target r, the three inequalities in the minimum, D≤m and full path support form the inverse feasibility test. In continuous units with constant usable rate β, the least wire slope is r, attained under these rules, not with exactly dₙ=n. If the item count ceiling and all service must be available before a job starts, delay the clock by L ticks under the simple start model of [the review](ADVERSARY.md). Causal discovery of new content is a different constraint.

## 5. What changes when future information is limited?

For a fixed time-indexed decoder, states reached after the same target prefix must be distinguished only when their future obligations differ. [VInterface](lean/VInterface.lean) obtains a bounded integer flow from the minimal number of reachable states across prefixes. [VMargin](lean/VMargin.lean) proves uniform service slack by divisibility and repeated integer losses. [VWindow](lean/VWindow.lean) gives the converse flow. [VBlock](lean/VBlock.lean) builds actual rank, packet and buffer functions with a public clock. It checks both exact equivalences, not just one direction:

$$
 \text{finite persistent decoder state}\ \Longleftrightarrow\
 \text{some fixed stage lookahead}\ \Longleftrightarrow\
 \exists b\ge1\ \forall i,\ d_{i+b}-d_i\ge b+2 .
$$

The common size b may depend on the design. Initial K is finite but may be chosen. No pointwise computation cost or clock-generation memory is included. For a b-window one can use at most 2^(2b+4) persistent states, the rank of the current remaining suffix and the partial next block, and 2b digits of anticipation. The transition is deterministic on all reachable (state, packet) pairs; an arbitrary default handles unreachable pairs. The arithmetic witness is not a minimization of buffer size.

At B(t)=t with no other bottlenecks, exact unit average is attainable without fixed lookahead, but **not** under either bounded restriction. Windows force d(n)≥(1+2/b)n−O(b). Conversely d(n)=n+2⌊n/b⌋ meets the window and a count floor bt/(b+2) works. Letting b grow across designs approaches one. [VCausal](lean/VCausal.lean) checks both directions of this open boundary. If the sender sees only the current and previous digits and has no future-dependent preamble, the stricter test is rᵢ≥bᵢ at every stage: two continuations with identical past must be separated immediately, and the digit itself suffices. With one physical bit per tick and simultaneous ordered decisions, the minimal dₙ is 2⌊n log₃2⌋; the achievable rate is log₂(3)/2. Requiring at most one decision per tick or forbidding any anticipation of future **opportunities** is an additional constraint.

See [EFFECTIVE](EFFECTIVE.md) for the mathematical proof of the window criterion, finite-query encoder, operation counts, and comparison of differing memory notions.
