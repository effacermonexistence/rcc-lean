# The 1,000-word question: 20 to 30, not an exact answer

[Old problem and construction](../verification-complexity/README.md) · [Finite incidence lemmas](lean/Cube.lean) · [Search and checker](cube.py)

In V(1000,1,2) write each raw value as its word of test bits. For every triple of distinct words x,y,z there must be a coordinate where y and z agree and x differs. Conversely this outsider condition implies the required singleton conditions and nonempty pair coincidences on a set of this size. In geometric terms no word is in the Hamming interval between two others. We use the general-position interpretation, not a linearity assumption. The connection with [wide-sense 2-frameproof codes](https://arxiv.org/pdf/2402.05596#page=9) and [binary separating systems](https://arxiv.org/abs/1010.5764) is prior work. The proof below sharpens this repository's previous lower bound, not a claim of the best bound in the literature.

For the same problem in graph-theoretic language, see [General Position Sets in Two Families of Cartesian Product Graphs, §4](https://doi.org/10.1007/s00009-023-02416-z). In a binary cube a shortest path may change each differing coordinate exactly once and never touches the others. Hence x lies on some shortest path from y to z exactly when x agrees on every coordinate where y and z agree. This gives both directions of the identification.

## A 19-coordinate obstruction

**Claim.** Such a binary family in dimension 19 has at most 992 members. Suppose there are 993, restricting to a subset if necessary. Let M=993 and R=binomial(19,9)=92,378.

Project to a set of coordinates and count the projection patterns with zero, exactly one, and at least two preimages. For a uniform nine-set B, write e, s, b for the respective counts. For a uniform ten-set A, write t for singletons and a for nonsingleton nonempty patterns. Let u=M−t count **words** rather than patterns in the nonsingleton fibres. Use capital E,S,B′,T,A′,U for sums over the R projections of the appropriate size. There are two different couplings below; their marginals are uniform.

1. **Complements.** A word must be unique on at least one side of a complementary split. Otherwise two other words matching it on the respective sides would have it in their interval. Summing gives S+T≥MR.
2. **One-coordinate extensions.** Instead take A by adjoining a uniformly chosen missing coordinate to B. Every A has ten nine-subsets and every B has ten extensions. A singleton B-fibre supplies one occupied child; a larger one at most two. Thus s+t+a ≤ 2(512−e), and t≤512+b. On summing, S+T+A′+2E≤1024R and T≤512R+B′.
3. **Deficit.** In 1024−s−t, an empty parent costs two, a singleton zero and a parent of size at least three costs at least one (at most one singleton child). A doubleton costs two when not split. Unless the two words differ on **all ten** remaining coordinates, the conditional probability of not splitting is at least 1/10. Each exceptional unordered pair can be counted for just one nine-set, its complete agreement set. Hence B′≤5(1024R−S−T)+X with X≤binomial(M,2)≤499,500.
4. **Large fibres consume empty patterns.** Return to complementary A and B. If x,y coincide on A, their difference set D lies in B. No other word can match x on D: x would lie between that word and y. The analogous statement holds for y. The two prescribed patterns on D are different. Consequently e≥2(2^(9−|D|)−1). If e<30 every such pair has |D|≥6, in particular at least five. In any one nonsingleton A-fibre of size l, the total pair distance is at least 5l(l−1)/2 and at most 9l²/4 by counting disagreements column by column. Thus l≤10. Now u≤10a. If e≥30, the complement argument gives u≤512≤20e. In either case u≤10(a+2e), so U≤10(A′+2E).
5. **Contradiction.** MR=T+U≤512R+15(1024−M)R+499,500. At M=993 the right side is at most 977R+499,500, less than 993R. Contradiction. Padding shorter words by constant coordinates preserves the outsider property. Therefore **at least 20 tests are necessary**.

[Cube.lean](lean/Cube.lean) checks the complementary uniqueness and forbidden-pattern lemmas, the distance and fibre arithmetic, and the contradiction given the aggregate inequalities. The projection counts and uniform averaging in steps 2–4 are hand proofs. The test script checks the counting relations on 70 small families. It does not enumerate all 19-cubes. This is not a full kernel proof of the minimum.

## Why simply shortening the 30-test construction fails

The inherited length-30 witness is still checked. We examined two binary 31-coordinate parent constructions (multipliers 3 and 5 in the executable recipe). In each case start with 1,024 indexed words. Delete any three coordinates, retain any 1,000 words and append **one arbitrary binary column**, even one not given by a linear rule. This would give length 29. All 4,495 deletion choices per parent fail.

Here is a compact witness for each failure. Write W(x) for the original linear word, with indexing by ten-bit vectors. When W(u) and W(v) have disjoint supports on the remaining coordinates, the triple x, x+u, x+v cannot distinguish x there. If all three survive, the extra column must flip from x to x+u, and to x+v. For each mask the program finds an odd list of such forced-flip directions u with sum zero, each with a partner v. It then **independently checks** disjointness outside the mask, odd length, zero sum and a count of exclusions. Follow the odd walk from any translated origin. Each step requires at most three indices present. At most 24 deletions exclude at most 3·24 origins per step. All found walks have length at most nine, so some translate survives in full. It would flip an odd number of times and return to its own bit.

| Parent multiplier | Length 3 | Length 5 | Length 7 | Length 9 |
|---|---:|---:|---:|---:|
| 3 | 1,471 | 2,106 | 868 | 50 |
| 5 | 1,285 | 2,301 | 864 | 45 |

The deterministic elimination routine constructs the witnesses; only their checked properties are needed. Run `python3 -B rate/cube.py`. The reported exclusion does not address other 29-coordinate designs. Neither a global lower bound of 30 nor an example of size 1,000 in 20–29 coordinates is provided. The exact minimum remains unresolved.
