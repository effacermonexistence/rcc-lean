# The 1,000-word question: 20 to 29, not an exact answer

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

## A published 29-test upper certificate

Use the first matrix on printed p. 17 of [V. Chubenko and S. Kurz, *Divisible minimal codes*, v3](https://arxiv.org/pdf/2312.00885v3#page=17). This **is not our construction**. The old 30-column example is valid but not the best upper certificate available in that source. Do not transfer a lower bound for even-weight linear codes to arbitrary sets.

In [cube.py](cube.py), `published29` encodes each column as a ten-bit integer with the first row at bit zero. For input x use the parity of its intersection with each column. The last ten coordinates are systematic. All 1,024 words are different and the weight counts are 1, 92, 234, 264, 231, 156, 46 at weights 0, 10, 12, 14, 16, 18, 20 respectively. The intersection test on all distinct nonzero pairs passes. For any triple, add its outsider to all three words. The other two nonzero words meet on a one, separating the translated outsider zero. Translation preserves this property. Keeping any 1,000 rows preserves it as well.

Independently, `certificate29` takes the actual rows indexed by 0 through 999. For each singleton or pair, intersect all coordinate cells containing that positive set. The result must equal the set itself, equivalently every outsider has a distinguishing coordinate. This passes all 500,500 cases in the [stock transcript](evidence/verification.txt). Thus **20 ≤ V(1000,1,2) ≤ 29**. The upper certificate is a finite computation and the preceding elementary argument, not a kernel proof.

## Why simply shortening the 30-test construction fails

The inherited length-30 witness is still checked. We examined two binary 31-coordinate parent constructions (multipliers 3 and 5 in the executable recipe). In each case start with 1,024 indexed words. Delete any three coordinates, retain any 1,000 words and append **one arbitrary binary column**, even one not given by a linear rule. This would give length 29. All 4,495 deletion choices per parent fail.

Here is a compact witness for each failure. Write W(x) for the original linear word, with indexing by ten-bit vectors. When W(u) and W(v) have disjoint supports on the remaining coordinates, the triple x, x+u, x+v cannot distinguish x there. If all three survive, the extra column must flip from x to x+u, and to x+v. For each mask the program finds an odd list of such forced-flip directions u with sum zero, each with a partner v. It then **independently checks** disjointness outside the mask, odd length, zero sum and a count of exclusions. Follow the odd walk from any translated origin. Each step requires at most three indices present. At most 24 deletions exclude at most 3·24 origins per step. All found walks have length at most nine, so some translate survives in full. It would flip an odd number of times and return to its own bit.

| Parent multiplier | Length 3 | Length 5 | Length 7 | Length 9 |
|---|---:|---:|---:|---:|
| 3 | 1,471 | 2,106 | 868 | 50 |
| 5 | 1,285 | 2,301 | 864 | 45 |

The deterministic elimination routine constructs the witnesses; only their checked properties are needed. Run `python3 -B rate/cube.py`. These exclusions are about two parents only. The published 29-column design above therefore causes no contradiction.

## Can the 29-test family reach 28 by changing a few tests?

Start with all 1,024 indices of the published family. Keep any 1,000, delete k columns and add k−1 new binary columns with arbitrary values on the retained rows. All newly supplied columns can be nonlinear.

| k | Deletion masks | Certified impossible | Unresolved | Witness |
|---:|---:|---:|---:|---|
| 2 | 406 | 406 | 0 | Odd walks of lengths 3, 5, 7, 9 occur 308, 88, 9, 1 times |
| 3 | 3,654 | 3,654 | 0 | Five vertices with pairwise distinct required suffixes |
| 4 | 23,751 | 22,461 | 1,290 | Nine such vertices when a certificate was found |

For k=2 use the odd-walk argument above. For k=3,4 the [supplementary search](extensions.py) finds a set of more than 2^(k−1) vertices and a set P of at most 42 indices containing those vertices. For each vertex pair x,y, a third index z in P prevents one endpoint from being singled out on the remaining columns. For example, if the remaining supports of W(x) xor W(y) and W(x) xor W(z) are disjoint, then x has no distinguishing old coordinate. This forces the new labels of x and y to differ, since otherwise not even a new coordinate can single x out. The checker uses the original word differences, not the search graph.

The test explicitly checks linearity on the ten basis directions, hence translation of all indices by any fixed vector preserves these differences. Deleting 24 rows spoils at most 24·42=1,008 translations out of 1,024. A surviving translate of P would need strictly more distinct suffixes than there are labels. This proves the claimed exclusions, even if the choice of replacement bits depends on which rows survive.

Run `python3 -B rate/extensions.py --four` from the root to reproduce both clique searches. The [separate log](evidence/extensions.txt) records a digest of the remaining masks in lexicographic tuple order (sum of 2^i for the deleted zero-based columns). The search looks for a particular kind of witness. Failure to find it is **not** a construction. Neither these tests nor a proof eliminating every such local modification would resolve the unrestricted interval 20–29. A new family of length 28 or less or a stronger universal obstruction is needed.
