# Adversarial reduction: two previous candidates, one all-budget law

[Paper](README.md) · [한국어](REPORT.ko.md) · [Source index](INDEX.md)

**Priority ruling.** Retire the earlier three-world and one-lie statements as *independent* originality claims. They are two boundary evaluations of one static cut test. Most ingredients of the new test are standard mathematics. The candidate for priority review is the exact correspondence between those static capacities and **all adaptive minimax depths** on an inventory of one-use tests subject to H. That is a novelty candidate, not an established first.

## 1 · Remove the application vocabulary

This is a game on a two-colored set. Each test partitions the set into fibers. A fiber crossing the color boundary has size exactly two; it pairs one world of each color. The other fibers are arbitrary one-color groups. A reply chooses a fiber or an unmatched symbol; at most b such replies may be false, and h others may be visibly missing. A coordinate is consumed after one use. Labels on symbols within each test can be changed bijectively. This reformulation preserves every depth. There is no physical assumption about waves or intelligent agents here.

A column's cross-color pairs are a matching. But contracting each one-color group into separate singletons can change the price: a lie may simultaneously support an entire rival family. Dropping this distinction is not a valid reduction for H. Under within-color injectivity every fiber is already a singleton or a pair.

## 2 · What is known or elementary?

| Part | Reduction | What it does not settle |
|---|---|---|
| Noisy game as a problem class | Expand worlds to all admissibly damaged words. Querying one symbol is then an ordinary coordinate test. Conversely every ordinary depth problem with a binary target is a zero-damage instance without imposing H. [Cicalese, Laber & Saettler, DFEP](https://proceedings.mlr.press/v32/cicalese14.pdf#page=2); [Golovin, Krause & Ray, §3](https://las.inf.ethz.ch/files/golovin10dtree.pdf#page=4). [Inherited Lean equivalence](proof/Reduction.lean#L154). | Expansion may be very large. The class-determination formulation by itself does not evaluate the optimal depth from the original small table. The clean lookup in Lean precedes collapsing duplicate words. If one word has conflicting labels the instance is infeasible. |
| Costs and adaptivity | [Pelc's survey of searching with errors](https://gwern.net/doc/statistics/order/comparison/2002-pelc.pdf#page=4) gives the interactive coding connection. Compare [Damaschke, Combinatorial Search in Two and More Rounds](https://www.cse.chalmers.se/~ptr/tcr.pdf). | We do not charge batches, assume an expected-cost prior, or allow arbitrary new questions. |
| Feasibility | Pair separation is the function-correction distance test ([Lenz et al., Def. 1](https://arxiv.org/pdf/2102.03094#page=3)), with h punctures, applied to fixed columns. [Proof](proof/Static.lean#L51). | It does not give optimal sequential cost. |
| Worst endpoint | [Maharjan & Watson, FSTTCS 2022, Lemma 2 and Observation 3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol250-fsttcs2022/LIPIcs.FSTTCS.2022.26/LIPIcs.FSTTCS.2022.26.pdf#page=3) allow re-query. Set their clean depth to two: $2(b+1)+b=3b+2$. Two-bit AND's lower strategy only requires the center 11 and rivals 10,01. An erasure prefix adds h. | That upper simulation expects repeated logical questions. Its direct three-copy implementation can fail on [six specific sites](proof/NoRepeat.lean#L70). This does not rule out more sophisticated reductions. |
| Outside and mixed columns | Separating the center from k+1 rivals is a directed type (1,k+1) separating test. Compare [Stinson & Zaverucha, Definition 1.2](https://cs.uwaterloo.ca/~dstinson/papers/shfv3.pdf). A mixed outside column separates the center and at least two different rival symbols; the rest of the rivals need not be distinct. | A separation count is not yet an adaptive deadline. In particular a test grouping all rivals can be neutralized by one center lie. |
| Rectangle slot assignment | Duplicate each capacity slot. Connect each separating test to every slot where it can be neutralized. Apply [Hall's theorem, Theorem 1.5 in these MIT notes](https://math.mit.edu/~goemans/18433S13/matching-notes.pdf#page=6). [Direct Lean slot induction](proof/Rectangle.lean#L50). | A matching tells us when a specified rectangle can be neutralized. It does not say why this obstruction matters only at zero extra depth. |
| Joint summaries and inverse design | H makes the center's agreements with distinct rivals disjoint. Subtract their total and, if needed, the rival unanimity count. Sort by decreasing agreement in the injective case. Fixed arrangement feasibility is a monotone hardware predicate; inverse support unions are standard [decision-tree operations](proof/InverseTree.lean#L92). | These accounting operations alone do not prove that a feasible next coordinate always exists. |

**Hall reduction, precisely.** On the subinventory separating two shores draw one vertex per test. Give it access to h hole slots, plus b left-loss slots if the right shore is constant, plus b right-loss slots if the left shore is constant. A matching saturating the test vertices can neutralize all separating queries. Any nonempty subfamily has as its neighborhood one of four unions of slot types. Among subfamilies confined to a particular union, count the largest: both-split tests, left-split tests, right-split tests, or all separating tests. Their four capacity inequalities are exactly the rectangle inequalities, including zero-capacity cases. The formal proof uses direct integer inequalities, not Hall's theorem as a custom axiom. The dynamic game still needs the [backward tight-rectangle argument](proof/BoundaryUpper.lean#L67).

## 3 · Candidate A: saving one read

The [old mixed-triple condition](proof/ExactCost.lean#L69) used $b>0$ and a budget of $3b+h+1$. This is $r=b$ in the new formula. If $k\ge2$ then $kr>b$, so no larger rival group imposes a constraint. There is no rectangle surcharge at positive r.

- k=0: the rival set is a singleton. The mixed count is zero and the second inequality is exactly distance feasibility.
- k=1: two rivals. The mixed count A is the number of all-distinct columns, since the center must differ from both. M counts center-isolating columns. The two conditions reduce to $A>h$ or $M>b+h$.

These are precisely the two parts of the previous test. At positive b, static feasibility and H, Lean proves the **two-way** reduction in [oldTriples](proof/MatchingDepth.lean#L65). For two rivals H gives the previous identities by counting whether a column contains one equal pair or three distinct symbols. Thus the earlier three-world result is not a second independent foundation.

## 4 · Candidate B: all depths with one lie

Assume conditional injectivity, b=1, and both labels present. After distance feasibility:

- At $r=0$ the global opening needs more than h universally separating sites. For each center all sets of at least two rivals have $M=A$. The strongest requirement uses the full rival class and requires at least $h+2$ sites exposing the center. If there is only one rival, the distance test already gives $h+3$ such sites. The [old opening iff](proof/MatchingDepth.lean#L58) is therefore the zero-slack specialization.
- At $r=1$, only k=1 can impose anything beyond distance; every pair of rivals needs $M>h$.
- At $r=2$, only distance remains.

This recovers the [previous full classification](proof/OneFault.lean#L145). It also explains why the previous equal-distance twins diverge: the entire positive-slack spectrum is determined by cross agreements in this class, but the count of globally separating columns can vary. The [new histogram theorem](proof/MatchingDepth.lean#L44) and [actual twin results](evidence/cost.json) give the mathematical and computational checks, respectively.

## 5 · Strongest surviving claim and falsifiers

For the previously studied class we replace a game over histories by a **necessary and sufficient static combination** of:

1. one directed family of separation/unanimity inequalities at every rival-set size,
2. the zero-extra-depth Hall obstruction, and
3. a local policy that permits *every* currently separating choice on the urgent cross product.

The broad search over decision trees, noisy identification and search games, function correction, separating systems, assignment and feedback codes did not establish priority. No absence-of-search-hit argument is used. To remove the remaining claim, find a prior theorem implying this exact depth characterization on the undamaged table, or a simpler standard reduction that yields both directions and the same resource model. A generic minimax recurrence alone solves the instance in principle but does not derive these inequalities. A theorem restricted to arbitrary repeatable tests, binary alphabets, full world identification, fixed error fractions or expected depth needs a bridge.

**Ways to challenge.** Keep the same table, goal, single-use restriction and budgets. Provide a faster decision tree than the fee bound; or a table satisfying H and all price cuts with a losing tree search. A counterexample to the policy need only reach a certified history and exhibit a permitted coordinate with no winning continuation. For a scope attack, dropping H really can break the formula: see [wideFailure](proof/LimitsAll.lean#L57). None of these statements is an empirical guarantee about a real verifier.
