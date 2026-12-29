# Question 2 · Two-step preview has an exact scalar test; three-step preview has an effective finite search

**Scope.** These are additional hand arguments for the [fixed-preview problem](https://github.com/effacermonexistence/rcc-lean/blob/573500af82302f4cf9cb842994eca4438d4d2f4d/sustainable/STATUS.md#L32) on the prescribed tree. They are not statements in the historical release. The [finite checks](checks/second.py) compare the two-step rule with local cover searches and test the three-step order relation.

## 1. Model and the cover test

Use $P_t=3^{\lfloor t\log_3 2\rfloor}$, $b_t=P_{t+1}/P_t$, $r_t=2^{d_{t+1}-d_t}$ with $d$ the nondecreasing integer bit calendar starting at zero. Digits are chosen from $[b_t]=\{0,\ldots,b_t-1\}$ and all paths are possible. At stage $t$, before packet $t$, the receiver has already emitted exactly the first $t$ digits. The transcript to that point, including the preamble, depends only on source digits at indices strictly below $t+L$. On packet $t$ the receiver emits digit $t$ and updates its state by a deterministic, time-dependent rule. The stage and schedule are public, the preamble has at most $K$ values, and there are at most $M$ states between packets (initial state determined by the preamble). Assume integers $K,M\ge1$ and $L\ge1$.

For clarity, a window at time $t$ is a pending word in $W_t=\prod_{i=t}^{t+L-1}[b_i]$. A layer is a family of at most $M$ nonempty subsets covering $W_t$, with at most $K$ sets initially. State $S$ promises the actual pending word lies in $S$. For a transition from $S$ to a family $F'$ at time $t+1$, write
$$
D_x(S)=\{uy:xu\in S,\ y\in[b_{t+L}]\}.
$$
The sum over first digits $x$ of the minimum numbers of sets from $F'$ covering $D_x(S)$ must be at most $r_t$. The empty set costs zero. Choices for different $x$ must be paid separately even if they use the same successor set.

**Why this test is exact.** In any code, take the union of reachable pending words for each receiver state over all pasts. Any witnessing past and pending word still leads to that state under every choice of the newly appended digit, by the preview constraint. A state and packet determine both the emitted digit and successor; hence the indicated covers exist. Conversely, select one preamble state containing the first window. Assign a packet to each required digit/successor pair locally at each state. The sender knows the appended digit when transmitting that packet, so it can choose one of the specified pairs, retaining the window invariant. The receiver need not recover the sender's past.

## 2. Exact scalar recursion for $L=2$

There are no adjacent unary steps, since $2^2>3$, and no three consecutive ternary steps, since $2^3<9$. Thus the possible consecutive fanout windows are

| Name | Fanouts | Pending choices | Possible next windows |
|---|---|---:|---|
| A | $(3,1)$ | 3 | B |
| B | $(1,3)$ | 3 | A or C |
| C | $(3,3)$ | 9 | A |

Start at $t=0$ in B with $m=\min(3,K,M)$. Visit only A and B, skipping C in a two-packet jump. For $m>0$ set $q=\lceil3/m\rceil$, $r=r_t$, $R=r_{t+1}$, and use this table:

| Jump | New bound $n$ | Increment of $t$ |
|---|---|---:|
| A → B | $\min(3,M,\lfloor r/q\rfloor)$ | 1 |
| B → A | $\min(3,M,mr)$ | 1 |
| B → C → A | $\min(3,M,\lfloor rR/q\rfloor,\lfloor MR/3\rfloor)$ | 2 |

Replace $m$ by $n$. **The exact code exists if and only if the bound never reaches zero.** This is a survival criterion, not a terminating yes/no test for every infinite calendar index. At supplied feasible budgets a computable calendar gives a uniform effective code, not just a compactness argument.

### Necessity

At any visited window let the actual count be the minimum cardinality of a full subcover, at most three. For the following one-jump argument let $m,n$ denote those actual counts at the two ends. A set in a minimizing current subcover contains at least $q$ pending choices. The underlying full families can have overlaps and additional states.

- **A → B.** For each possible first digit in this set, every B choice is possible after the append. At least $n$ packet labels are required for each digit, so $qn\le r$.
- **B → A.** The emitted digit and appended digit are forced. A current subcover of size $m$, with at most $r$ target states per member, covers all A choices. Hence $n\le mr$.
- **B → C → A.** View C words as row/column pairs $(x,y)$. A B state with row set $S$ must be able to reach C states covering all of $S\times[3]$. For each such row, the outgoing packets across those C states must reach A sets covering all three columns. This costs at least $n$ labels per row, counting a label by its C state and packet. Rows cannot share a label because their emitted digit differs. Therefore $|S|n\le rR$. Applying the same count to all rows across all C states gives $3n\le MR$.

All right-hand sides of the table are nondecreasing in the incoming bound. The computed sequence consequently upper-bounds these actual minimum cover counts by induction. Zero is fatal.

### Sufficiency and the intermediate-state bottleneck

At each A, partition its three digit values into the current number of nonempty classes, as evenly as possible, for example by residue modulo that number. These classes are fixed independently of what comes next. B states will be chosen from the following A and the jump leading to it. They may number *fewer* than the propagated upper bound.

- **A → B.** From one A class, send the actual digit and the B state for the appended ternary digit. At most $qn\le r$ choices are needed.
- **B → A.** Group the $n$ A classes into at most $m$ B groups of size at most $r$. A packet specifies the A class inside its group; the current digit is forced.
- **B → C → A.** Partition the rows evenly among $m$ B groups. For each row make $n$ jobs, each consisting of that row and one of the following A classes of columns. Pack the jobs into at most $M$ bins of capacity $R$ so each B group touches at most $r$ bins. One bin is one C state. At B the sender already sees the newly appended column when it sends the packet. It sends the index, within its B group's bin list, of the bin containing the actual job. At C the sender sends the job's location inside the bin. The receiver now emits the row and retains the column class as its A state. This also works when $r=1$ or $R=1$.

Here is a packing proof for the only nontrivial jump. The table gives $qn\le rR$ and $3n\le MR$.

1. If $m=1$, pack all jobs consecutively. The number of bins is at most both $r$ and $M$.
2. If $m=2$, groups have $2n$ and $n$ jobs. For $2n\le R$, use one bin per group since $M\ge2$. Otherwise pack consecutively with the heavier group first. This uses $\lceil3n/R\rceil\le M$ bins. The first group touches $\lceil2n/R\rceil\le r$ bins. The second touches at most $\lceil n/R\rceil+1\le\lceil2n/R\rceil$, since $n/R>1/2$.
3. If $m=3$ and $n\le R$, use one bin per row. If $R=1$, use one bin per job. Otherwise $n>R>1$, $n\le3$ forces $R=2,n=3$. Then $M\ge5$ and $r\ge2$. Labeling rows by 0, 1 and 2, the bins $(00),(01),(11),(22),(2)$ assign each row's three distinct jobs and touch just two bins per row.

The M-bound on the skipped C layer is real. For example from B with $M=m=2$, $r=4,R=2$, row capacity alone allows $n=2$ but four total C packet positions cannot cover six required jobs. The term $\lfloor MR/3\rfloor$ limits $n$ to one.

All transitions are determined by a finite neighborhood of public calendar values and the computed counts. The sender's actual packets need only the stated window and one newly appended digit, corresponding exactly to the transcript bound at the next stage. Arbitrary missing transitions may emit zero and choose any in-range state. There is no permanent history register.

## 3. Effective search for $L=3$ via three-word anchors

The simple scalar packing proof is special to $L=2$. For $L=3$ another reduction removes the need to select an infinite path of families nonconstructively.

**Anchors.** The window has cardinality three when $\{t\alpha\}<2-3\alpha$, with $\alpha=\log_3 2$. This occurs at zero and infinitely often by irrational rotation. Equivalently test $P_{t+3}=3P_t$ by integer arithmetic. Such a window contains exactly one ternary coordinate. Its three words admit all permutations by relabeling just that coordinate.

**Order.** Remove redundant states contained in other states of the same layer. Incoming covers only get easier, and the remaining states keep their outgoing transitions. The resulting family is an antichain. At an anchor write $F\preceq G$ if, after a permutation of the three words in $G$, each set in $F$ is contained in some set in the relabeled $G$. Inclusion here is per set, not an injection. The five antichain types up to permutation, ordered from weakest to strongest, are

$$
\{0,1,2\}_{\rm singles}
\preceq \{01,2\}
\preceq \{01,02\}
\preceq \{01,02,12\}
\preceq \{012\}.
$$

Each comma separates states: for example $01$ denotes the set of words numbered zero and one. Exhaustion follows by separating the full triple, the number of pairs present, and the necessary singleton complements. The finite check tests all nine labeled antichains and all 81 ordered comparisons.

**Why weaker is better for continuation.** With a fixed orientation, each weaker state may use the outgoing rule of any stronger state containing it: all required successor sets only shrink. Multiple weaker states may copy the same rule. If the orientation must change, permute the names of the ternary digit at its absolute source position in the *subsequent* candidate segment, including every window and transition in which that digit occurs. If emitted there, the output digit is relabeled too. The full source tree and the packet alphabet sizes are invariant under this change. This produces a rule on the actual source coordinates from the desired orientation; it does not change a previously emitted digit or mutate the preceding segment. Any effect on the next anchor is only a permutation of its pending words.

**Forward choice.** Initially choose the weakest type allowed by $K,M$. From the current concrete anchor family, enumerate all legal family segments to the next anchor, respecting the cap $M$ at every intermediate stage. Select a segment with weakest reachable terminal type; break ties deterministically. Keep the actual labeled endpoint of that segment as the next starting family. Reject if the set of segments is empty.

Inductively, the greedy anchor family is weaker than or equivalent to the family at the same anchor of every competing feasible history. Indeed the competing next segment can be relabeled and its first transition restricted as just described; this makes its endpoint type available to the greedy search. Hence no infinite feasible history can be lost. Conversely if the searches always succeed their concatenation supplies all transitions, so §1 gives a code. With a computable calendar the next anchor and the finite segment are searchable; no lookahead into source digits beyond $L=3$ is spent searching the public schedule.

This is a finite procedure **per segment**, not a complexity guarantee or a general decidability claim for an infinite input. For larger $L$, one cannot assume the same total order merely because the layer graph remains finite.

## 4. Independent finite comparisons

Run **python3 -B checks/second.py** from this directory. Python 3.9.6 returned:

| Test | Result |
|---|---:|
| A → B comparisons | 1,020 |
| B → A comparisons | 1,020 |
| B → C → A comparisons | 5,100 |
| Scalar/cover mismatches | 0 |
| Positive B → C → A rows | 4,059 |
| Routing checks of actual row/column pairs in the constructed tables | 36,531 |
| Ordered anchor comparisons | 81 |

The independent direction enumerates all full-cover antichains on three target words, all unlabeled partitions of the three incoming choices with at most $m$ parts, caps $1\le M\le9$ consistent with the target family and $m$, and wire radices $1,2,4,8,16$. The target's minimum full-cover number need not equal its size. For C the oracle checks all 511 nonempty subsets of the nine pairs by actual successor cover costs, then minimizes the number of distinct bins by a subset search, enforcing a per-group packet budget. This search does not use the scalar formula or the constructive bin arrangement.

Why partitions and disjoint C masks suffice for this **local search**: assign each incoming row to just one serving B state, then each pair to just one serving C state available from its assigned B group. Shrinking those sets cannot increase their outgoing needs, nor the number of bins touched by a group. This argument concerns a fresh incoming family at one jump, not a general rule that all overlapping families can be discarded in a long history. The proof in §2 checks separately that the chosen B family is usable from the preceding A. The tests do not exhaust infinite calendars, and the $L=3$ check concerns the order relation, not every segment search.
