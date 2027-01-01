# Can the non-repeat theorem be eliminated?

[Paper](README.md) · [한국어](REPORT.ko.md) · [Reproduction](VERIFY.md)

## Finding

The game can be eliminated as an independent **problem class**. For a fixed inventory it is ordinary worst-case class determination on a larger table, exactly at every depth. The sharp **numerical value** was already present in repeatable binary query theory. The **lower adversary** also reduces. An inverse union over branches is ordinary logic. Do not use any of these as the priority claim.

The remaining candidate is much narrower: **necessary and sufficient tests stated directly on the small, undamaged observation table for specified minimax depths**. In particular, the mixed-triple disjunction of [Theorem 3](proof/ExactCost.lean#L69) and the complete one-lie classification of [Inverse.allOne](proof/OneFault.lean#L145). A second contribution is their formal derivation, including the bridge to ring sensor placement. Historical priority has not been established.

## Reduction ledger

### 1. Static behavior → function correction and multicover

Map a world to its reply vector and demand only the target label. The cross-answer distance criterion is the decoding condition in [Lenz, Bitar, Wachter-Zeh & Yaakobi, Definition 1](https://arxiv.org/pdf/2102.03094#page=3), extended from their binary systematic coding convention to prescribed reply columns with marked erasures. Puncture the erased coordinates, then use the ordinary two-ball argument. This is a decoding equivalence, not equivalence of encoder optimization problems.

With a binary decision, take every opposite-label pair as a demand. A sensor covers those it distinguishes. Demand $2b+h+1$ hits per pair. Conversely, encode any such uniform multicover with one positive background row all zero, one negative row per element and the test/element incidence matrix. The converse need not obey conditional injectivity. This is the cross-class version of [test cover](https://users.dimi.uniud.it/~giuseppe.lancia/psdir/TestCover.pdf). The static feasibility criterion is not a new coding bound.

### 2. Full adaptive game → ordinary tests on expanded objects

For each original world, enumerate every complete damaged word under its two budgets. A test now simply projects a coordinate of the word. All expanded objects inherit the answer of their original world. [Golovin, Krause & Ray, §3](https://las.inf.ethz.ch/files/golovin10dtree.pdf#page=4) use the noisy-outcome expansion and equivalence-class viewpoint. More directly, [Cicalese, Laber & Saettler, DFEP and worst testing cost](https://proceedings.mlr.press/v32/cicalese14.pdf#page=2) allow multiple outcomes and a worst-case test cost. For their complete-test convention, merge identical rows of one class. Identical rows in different classes are a certificate that no decoder exists. On the remaining finite table unit costs give the minimax read count. A full-support prior can be arbitrary when optimizing only worst cost. Re-asking a deterministic column cannot help.

[Lean reduction](proof/Reduction.lean#L154): for every budget, a policy in the original game exists iff a policy in the deterministic lookup game exists. The [projection invariant](proof/Reduction.lean#L82) proves both directions *after each reply*: consume the observed location and its budget, or extend a remaining sheet at that location. A state with no erasure allowance assigns no sheets to the erasure branch. Thus an adversary responding adaptively is no stronger here than choosing a sheet against a known deterministic tree. The quantification is over policies, not an extraction of a particular implementation.

The normalized instance does not preserve table size. With $n$ sites and uniform alphabet size $q$, one row can generate

$$\sum_{i=0}^{\min(n,h)} {n\choose i}
 \sum_{j=0}^{\min(n-i,b)} {n-i\choose j}(q-1)^j$$

sheets. This is a counting observation, not a lower bound on all algorithms. Conversely any finite binary decision table is a zero-damage instance. We make no claim that arbitrary DFEP tables satisfy the structured assumptions or reduce to fixed positive budgets. The Lean theorem covers the raw catalog semantics. The finite merging convention and the sheet count are mathematical explanations.

### 3. Overlapping actions → decision region determination

Replace labels by sets of allowable actions. For each action form its region of supporting expanded objects. A decision is valid when one region contains the remaining candidate set. This is the stopping condition of [Javdani et al., Decision Region Determination](https://proceedings.mlr.press/v33/javdani14.pdf#page=3). Their expected-cost result is not an exact minimax formula. The extension argument works at a leaf by taking an intersection instead of checking equal labels. The formal [action target](proof/Compile.lean#L117) is proved separately by the inverse recursion; the Lean DFEP expansion theorem is specifically binary. The three sets {L,R}, {R,S}, {S,L} show why pairwise action compatibility is not enough.

### 4. Repeated questions → the old constant and fork lower bound

[Maharjan & Watson, FSTTCS 2022, Lemma 2 and Observation 3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol250-fsttcs2022/LIPIcs.FSTTCS.2022.26/LIPIcs.FSTTCS.2022.26.pdf#page=3) bound repeated-query depth by $D(b+1)+b$, with equality for AND on $D$ bits. For $D=2$ this is $3b+2$. Erase the first $h$ responses for a lower bound; skip erasures and re-ask for the repeatable upper bound.

On a fork, restrict to its center and two rivals. At zero within-label agreement each coordinate matches the center with exactly one rival. These are the two coordinate questions on the promise inputs 11, 01 and 10, up to renaming symbols and the answer. Observation 3's adversary needs only those inputs. Giving more coordinate copies to a reader cannot make it weaker. This proves the lower reduction, not the fixed-inventory upper bound.

For the latter, the parent [six-site counterexample](proof/NoRepeat.lean#L70) rules out one particular simulation: a clean common first statistic separately extractable at three fixed sites followed by a single clean chosen site. Its connected-component argument is standard [common-function reasoning](https://arxiv.org/pdf/1206.1282#page=21). A different reduction, adaptive recoding or joint statistic is not ruled out. Replacing a non-repeatable inventory by unlimited copies is a relaxation and can change the answer.

### 5. Inverse installation → monotone logic, not a new theory of computation

For an availability vector $X$, write the winning predicate at a nonterminal node as an OR over possible first tests of the AND of $X_i$ with all reply predicates on the menu excluding $i$. Distributing yields the exact support-union construction. The minimal true vectors form an antichain, the ordinary [monotone Boolean correspondence](https://mathworld.wolfram.com/BooleanFunction.html). [ExactDemand](proof/InverseTree.lean#L92) and [prune](proof/Compile.lean#L11) establish the relevant semantics. Tests used on different paths are paid once if shared. This model is not identical to minimizing only path length or minimizing the sum of the subtree sizes.

### 6. Closed thresholds → separation counts plus a sequential proof

For a center $x$ and two opposite worlds $y,z$, a column counted by $E$ separates one symbol from the other two. A column counted by $R$ separates all three. These are the classical types (1,2) and (1,1,1) for functions separating disjoint sets, restricted to the specified roles and counted with multiplicity; compare [Stinson & Zaverucha, Definition 1.2](https://cs.uwaterloo.ca/~dstinson/papers/shfv3.pdf). Restricted to a mixed triple with no unanimous reply, the two counts are just inclusion-exclusion on the three distances.

This accounts for the **building blocks** but not automatically their **operational thresholds**. The precise question is whether every mixed triple must have $R>h$ **or** $E>b+h$, in addition to static distance, for depth $3b+h+1$. Plain $E>h$ is insufficient once same-label replies can agree. The [five-column counterexample](proof/Frontier.lean#L83) and [exact theorem](proof/Distances.lean#L47) separate the cases.

The sequential proof compresses the relevant response history to mismatches. A threshold-tight pair forces a split now. All such pairs must intersect. At the critical depth they form at most a two-edge star. The two alternatives in the triple test keep a separating root available even after spending lies and erasures. Conversely a failed disjunction supplies a legal response strategy defeating all choices. For one lie, at the shorter depth $h+3$, column-dependent full and per-world exposures enter; ordinary distances cease to suffice.

### 7. Ring placement → modular occupancy

On the ring, translate each test at site i to the class $2i\bmod q$. A single central wave chooses one common modulus for all rivals. A rival shadows at most one class. Two rivals can shadow two; any two classes can be realized using the same regular center. This is elementary period arithmetic once the criterion is known. On nine cells it reduces to counting three bins. The exact [8/7 versus 9/6 boundary](proof/Trade.lean#L71) illustrates the design consequence; it is not proposed as a new pigeonhole principle.

## Priority and falsification

- To supersede the main candidate, exhibit an earlier theorem implying the mixed-triple threshold or the complete one-lie table on fixed inventories, matching the target, allowed answers, deletion convention, and cost. A more general theorem need not use our vocabulary. An exact specialization is enough.
- To refute a claim, provide an admissible counterexample on the same inputs and quantifiers. In particular, do not substitute a noisy repeated test, an expected cost, independent random faults, or an unknown time-varying truth table for our deterministic one-use model.
- To test the boundary of the reductions, compare a fixed labeled distance matrix at depths $h+4$ and $h+3$ for one lie. The supplied equal-distance examples distinguish the latter, not the former. Constant-label problems are excluded from the lower endpoints. The original 4-divisible ring retains its fork, so it cannot be accelerated by this design trick while preserving its entire world family.
- Search coverage is a targeted comparison across decision trees, error-correcting search, diagnosis, active learning, separating systems and set cover. It is not an exhaustive historical review or outside peer assessment. The absence of an exact citation is not evidence of priority. The package does not count its number of Lean commands as a number of new discoveries.
