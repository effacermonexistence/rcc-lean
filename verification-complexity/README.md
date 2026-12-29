# Verification cost: singular tests, large domains

[Model and exact dense cases](../partition-separation/README.md) · [Reduction](../reductions/README.md) · [Search certificates](../experiments/certificates.json) · [Provenance](../prior-art/README.md)

**Unit of cost:** one deterministic function on the whole raw domain, with up to k output classes. No charge per cell. V is the minimum fixed universal family, with unrestricted output meaning no bound (k=m suffices when m>0). This is not the number of validation examples, time to evaluate a predicate, or the separate active-query cost n/k. `possible` and `optimum` in [Families](../independent-proofs/Families.lean) use an injection of each support into Fin d, including d=0.

## D1. Sparse hazards

Take m≥3, d≥1. Label the m raw values by their words of length q over the test alphabet. For every anchor a write S(b) for the coordinates where a and b coincide. The required condition on pairs is exactly

$$S(b)\not\subseteq \bigcup_{z\in B} S(z),\qquad b\ne a,\quad B\cap\{a,b\}=\varnothing,\quad |B|\le d.$$

All anchors are required. Singletons correspond to b=a, with S(a) the whole coordinate set. If d≤m−2, one may extend a singleton to a pair outside B, then pad B up to d for pairs; otherwise keep the singleton constraints explicitly. Thus at d=1 this **is** wide-sense 2-frameproofness: for each coalition of size at most two and outsider z there is a coordinate unanimous within the coalition but different at z. The empty-B requirements follow by adding an outsider. For m=2 there may be no outsider: 0,1 separates singletons but never groups the pair.

At every anchor the other m−1 sets form a d-disjunct column family (with size cap min(d,m−2)). In particular they are incomparable, so

$$m-1\le {q\choose \lfloor q/2\rfloor}\le 2^q.$$

The [standalone Lean proof](../independent-proofs/Antichains.lean) constructs chain labels on a Boolean cube times an integer interval. Split the last bit times [0,k] into a long chain and a shorter shifted chain, and count their central layers by Pascal recursion. Only the elementary Fin injection lemma is imported as earlier mathematics. This re-proves Sperner, not a new cardinal inequality. A **single** anchor loses information: words 00,01,10 at anchor 00 give incomparable {1},{2}; 01 and 10 never coincide, so cannot be separated from 00. For any k, equality patterns across anchors must come from the same equivalence relations. See [Zhao and Zhang, Theorem 19, crediting Panoui](https://arxiv.org/pdf/2402.05596#page=9).

## D2. Existence, construction and asymptotics

Uniform independent fair bits give probability 2^(1−|A|−|B|) per demand, since the common bit has two choices, and every forbidden point must take its opposite. This includes B empty. Thus p≥2^(−d−1). Across q independent tests the miss probability is ≤(1−p)^q. Sum over demands, not tests. With

$$N=(m+\binom m2)\sum_{j=0}^{\min(d,m)}\binom mj,$$

N(1−p)^q<1 suffices: the expected number missed is below one. The actual count is the sum over i=1,2 of binomial(m,i) times the corresponding sum with m−i in place of m; N overcounts. The [Lean counting lemma](../independent-proofs/Trials.lean) proves the finite-list product and union argument for arbitrary miss tables (L all assignments, z maximal miss count); the binary specialization and asymptotic estimates are hand derivations. For fixed positive d and any k≥2, including growing k, **V=Θ(log m)**. At d=0 the constant solution wins instead.

For iid labels with weights w the hit probability is Σ w_j^|A| (1−w_j)^|B|. A preferred cell of mass 2/(d+2) maximizes its own pair contribution but need not optimize the total. With l=min(k,d+1) use l−1 labels of mass 1/(d+1) and put the remainder in the last. The first labels alone give probability ≥(l−1)/(4(d+1)²) for d≥1. Consequently V=O(d³ log(m)/min(k,d)) for 1≤d≤m−2, also bounded by the dense construction. Derandomize for fixed d by assigning the q·m labels in order, always taking a choice no worse than the conditional mean of the remaining miss count. Compute each probability by summing over allowed common colors consistent with the partial row, multiplying the remaining independent probabilities, then multiplying row misses. Polynomial time in m for fixed d and rational weights of polynomial bit length; not a claim of near-optimality. The random argument alone gives existence, not an exhibited code.

For growing d let C(m;2,d) denote the optimal **binary incidence-row** count. Each partition expands to ≤k rows and each row can be a two-cell test. Padding as above gives C/k ≤ V ≤ C. The anchor gives an independent lower bound by the minimum length of a d-disjunct matrix on m−1 columns. [Shangguan–Ge](https://arxiv.org/abs/1501.03566) give the bound min(m−1,(15+√33)d²/24) on this length. [Abdi–Bshouty, Thm 1](https://arxiv.org/pdf/1502.03578#page=2) give Ω(d³/log²d) for sqrt(m−1)≤d≤m^(2/3), d>2 and d≤m/2, on **rows**, not partitions; and Θ(m²) rows once d=Ω((m log m)^(2/3)) in the indicated range. For larger d use monotonicity. Combining the anchor, cell expansion and dense schedules therefore gives

$$V(m,d,k)=\Theta(m+m^2/k),\qquad d=\Omega((m\log m)^{2/3}),\ k\ge2.$$

Another tight growing regime: if d≥c√m for fixed c>0 and k≥m/2 rounded up, the anchor and dense schedule give Θ(m). This does not close all intermediate regimes. An information bound also follows by coding a uniform point among m−1 with its binary agreement vector: the entropy log₂(m−1) cannot exceed the sum of the binary marginal entropies; very unbalanced partitions can be expensive. This does not assume independence of the coordinates.

## D3. A checkable example: m=1000, d=1, k=2

**13 to 70 is valid, but loose.** The central coefficients at 12 and 13 are 924 and 1716. With N=501,000,500 the exact integer comparisons N·3^69≥4^69 and N·3^70<4^70 give 70 by the proposed bound.

**19 to 30 is supported here; optimum unknown.** For the lower bound let U(n) bound the number of binary words of length n satisfying the outsider condition. U(0)=1, U(1)=2. Split n=i+j as evenly as possible and draw the bipartite graph of left and right projections with a word as edge. There is no path of three edges on four distinct vertices: the middle word would be a descendant of the outer two (on every coordinate it matches at least one). Components containing edges are stars. Assign each isolated edge one center. With x left and y right centers, the number of words is at most

$$\min(2^j-y,xU(j))+\min(2^i-x,yU(i)).$$

Indeed each left-centered star uses distinct noncenter right vertices and its suffixes satisfy the same outsider property (common prefix). Likewise on the other side. Maximize over 0≤x≤2^i and 0≤y≤2^j. This recursion defines valid upper bounds, not exact maxima. It gives U(9)=41, U(18)=998. Shorter codes may be padded, so length 18 cannot encode 1,000. This is a split/shortening argument related to [frameproof code bounds](https://doi.org/10.1137/S0895480101384633); no best-known-bound claim.

For 30 use an explicit punctured binary cyclic construction, following the dimension-ten idea credited to Cohen and Zémor by [Chubenko–Kurz](https://arxiv.org/pdf/2312.00885#page=14). Start with 10000 and append s(i+5)=s(i)+s(i+2) modulo 2 up to 31 bits. Form ten rows s((di+j) mod 31) with d=1,3; j=0,…,4; i=0,…,29. Take the first 1,000 indexed linear combinations, coordinates as tests. This recipe is executable, not a probabilistic existence claim. Two checks:

1. There are 1,024 distinct words and every two distinct nonzero words intersect. Subtract the outsider from both coalition words; an intersection gives the required common differing coordinate. Singleton demands use distinctness.
2. Independently of linearity, for each singleton or pair among the chosen words, intersect all coordinate cells containing it. Check that only those words survive. This covers 500,500 positive sets without iterating through every third point. The same equality ensures a common cell exists here since the universe has 1,000 points.

[Run](../experiments/verify14.py) the finite checks with Python 3.9+. The [certificate](../experiments/certificates.json) includes the basis, split bounds and optimal small witnesses. No bound in this section is asserted historically sharp.

## D4. Limits of exhaustive search

82 parameter triples through m=6; m=6 with 1≤d≤3 and k≥3 is not searched. Search uses restricted-growth strings to enumerate unlabeled partitions and exact set cover on demands. Dominated masks are removed, never mandatory rows. Recursion branches on every possible cover of an uncovered demand, prunes using disjoint option sets and maximum new coverage, and tries budgets in increasing order. The checker separately recomputes all required intersections from the returned partitions. A null q denotes infeasibility. For m=5 the binary costs at d=0,…,4 are 1,4,6,10,15; for m=6 they are 1,5,7,10,15,21. Finite witnesses do not extrapolate to larger parameters.
