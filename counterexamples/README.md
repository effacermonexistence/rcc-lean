# Falsification guide · 1.4.0

Use the [85 earlier audit cases](../scope/COUNTERMODELS.md) for the four original conditions, Q1–Q7 and the distinction between a structural loss and its signatures. The examples here challenge derived verification claims, not the four conditions. A type rejection is a check on a proposed witness, not by itself a proof that no other proof exists.

| Wrong extrapolation | Small witness | Discriminating check |
|---|---|---|
| M has a new value, so a specified gain is lost under every disclosure | a=0, B empty, M={1}, disclose the identity | Its cell misses M. Merge 0 and 1 in the disclosure to lose the gain. |
| Finding a newly merged hazard suffices for loss | a already belongs to B | No original repair is lost. |
| Singleton and pair tests can be conflated | Two points with only the identity test | No common cell for the pair. Use the realization with empty B. |
| Counting incidence rows gives a test lower bound without a divisor | Four points, all supports | Ten exact cells, four unrestricted rounds, seven binary tests. |
| Covering each outsider individually covers them simultaneously | Five words from the m=5,d=1 optimum in the certificate | The same four tests cannot meet d=2 (minimum six). |
| One anchor suffices | 00,01,10 | At 00 sets are incomparable; 01 and 10 never agree. |
| Extra calculation always resolves an unsafe twin | Same view, opposite binary labels | Any deterministic postprocessing remains constant on the pair. |
| Extra observation is always needed | Constant true verdict, unrelated hidden bit | A constant decoder suffices. |
| Every strict improvement requires a stronger checker | Append one trivial certified fact at a time | The same inductive rule covers every finite prefix. |
| Validation by a predecessor is sufficient on its own | All trust propositions false | Every step implication holds, but there is no base. |
| A uniform slowdown or speedup follows from partial observation | Protected work grows, or construction grows instead | See S4. Capability and visible information can be held fixed across cost assignments. |
| Average supply is enough | Increasing overload/idle blocks | Interval excess is unbounded even at equal long-run means. |
| All deadline prefix counts suffice | 1,1,3,3,9,27 | At depth four, 18 prefixes are needed but only 16 available. |
| A common multiplier must equal the minimum initial budget | Branches 1,3 then 2 forever; binary channel | Minimum one slot; clearing 3/4 requires a multiple of three. |
| The band assumption can be deleted | Fanout two, radix three at every step | One slot works; no finite clearing multiple. |
| Every stream needs growing initial advice | Binary verdicts with one timely trusted bit each | Identity transmission works forever. |

## Reproduce or refute

Run [the verifier](../REPRODUCE.md) first. For a smaller partition claim supply m,d,k, all cells in each test and the support convention. A failed lower bound needs an actual smaller covering family. A failed construction needs a disjoint positive and negative pair with no cell. For a stream, give the radix schedule, allowed continuations, availability of future knowledge, initial budget and decoding deadlines. For a counterexample to the finite obstruction, exhibit valid disjoint prefix assignments at or beyond the alleged horizon for the **same** schedule. For a historical reduction, give the prior theorem with hypotheses, maps in both directions if claiming equivalence, and the cost transformation.

The [new controls](../verification/controls.json) pair a typed positive instance with the same witness against its negation. [Compiler rejections](../verification/evidence/controls.json) are archived. [Independent execution](../experiments/verify14.py) compares gate search with separation, small optimal families with their constraints, two checks of the code witness, unequal slot allocations with the recurrence, and reflected queues with interval excesses. The cost formulas and negative examples carry no claim about actual deployment failures.
