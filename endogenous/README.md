# Can an improving system verify its own next step?

**RCC v1.7.0 · Ben Bae · Lua (AI collaborator) · Omar AGI**

[Paper](../paper/endogenous.pdf) · [한국어](KOREAN.md) · [Formal core](lean/) · [Joint law](Joint.lean) · [Literature audit](PRIOR.md) · [Falsification](FALSIFY.md) · [Build and checks](BUILD.md)

**Yes for some sequences, not for all of them.** A verifier can derive a new certificate from known rules. It cannot select the correct answer to a fixed question in two indistinguishable worlds that require opposite answers. It can also avoid the question by choosing a different improvement that is certified throughout its information cell. That changes which property must be verified, not which hidden world is true.

## A–H: independent answers

**A. Can intelligence generate its own verification evidence?** Yes in the sense of a checkable witness or a newly completed deduction. No in the sense of an additional distinction about a fixed hidden target by pure processing of the same view. A previously unread internal sensor may supply such a distinction. Its physical location alone settles neither sufficiency nor trust.

**B. Can a closed intelligence overcome its own observational limitations?** Relative to a narrow initial interface, yes if it gains access to an already correlated register. Relative to a fixed, complete information partition, no for a conflicting pair that remains coupled. Information available to the entire system and to one of its parts must be specified separately. The decision can also become easier without a change in observation.

**C. Can unlimited computation replace missing information?** No for a fixed mixed cell and exact worst-case decisions. Conversely an informationally well-defined function need not belong to a specified computational menu. The diagonal example separates these statements without assuming that all functions are effectively enumerable.

**D. Can autonomous verification continue indefinitely?** Yes. A concrete successor-checking program extends its covered task set at every step, with no changing external input. The example has a fixed trusted specification, unbounded state and time. For arbitrary recursive choices on a sufficient information state, the precise criterion is membership in a controlled invariant of certified, strictly progressive, nonblocking actions. This is an existence theorem; an executable rule needs effective selection. Requiring a decision for every proposal is a stronger problem than selecting some certified improvement forever.

**E. Is there a necessary minimum external rate?** Not universally: zero may suffice. If h proposals require hr unconstrained hidden bits not distinguished by the complete internal view, and nothing else reveals them, an exact batch decision needs at least hr distinguishing binary bits in the worst case. An unrestricted truthful encoder attains this. For one repeatedly reused hidden bit, one observation can suffice forever. With a fixed initial hint only, unbounded conditional path counts rule out every fixed finite hint budget. The weighted sum concerns a different resource: delivery after the sender has enough information.

**F. When is it impossible?** A persistent unresolved conflicting pair defeats exact discrimination. If all actions that can be justified in a cell violate progress or lead adversarially out of viability, no robust indefinite policy exists there. A missed deadline or inadequate throughput may block verification even when static facts suffice. Abstention is not evidence of progress.

**G. What is new?** The factorization, support, counting, dynamic programming, compactness and service arguments are established mathematics or direct reductions. The main contribution here is a checked integration of actual prefix codes, a one-off source budget and the earlier rate law. It is not a new proof of historical priority. The unresolved prior-art question concerns the inherited weighted lower bound on the particular changing tree. [Reduction table](PRIOR.md)

**H. What would connect this to a frontier system?** Identify the real protected task family, enforceable checker invariant, measurement error model, permitted interventions, actual information flows (including shared state and feedback), reachability, causal lookahead, and resource budgets. Demonstrate these mappings against independently grounded observations. A self-score is not ground truth. There is no new model experiment in this release.

## The strongest combined result

Let a trusted sender see V(w). An optional full-world helper gives the sender **one** of m labels, never shown directly to the receiver. The sender chooses one of K initial signals and sends a base bit each step plus g(t) cumulative extra bits. The receiver must decide by each deadline without revision. The required path A(w) ranges over the full v1.6.0 fixed tree, not a sparse subset. The sender can anticipate the entire path. Let D be the supremum over views of the number of distinct required paths in that view. Then

$$
\exists K<\infty:\ \text{one code works forever}
\quad\Longleftrightarrow\quad
D\le m\quad\text{and}\quad \sum_{t=1}^{\infty}2^{-g(t)}<\infty.
$$

Here g is nondecreasing, natural-valued and g(0)=0. At m=1 no external content is supplied. In that case the first condition says **same view implies same full target**. An unrestricted view can itself contain infinite information; the separate procedural example does not need such an archive. A single code may be noncomputable. The displayed condition is not an online learning result.

- [EClasses](lean/EClasses.lean): a finite hint exists exactly when no cell contains m+1 distinguishable targets. A finite conflict is witnessed at finite depth, so a fixed number of labels sufficient at each horizon works for whole paths.
- [EWire](lean/EWire.lean): count distinct actual received prefixes needed inside each target subtree, not nominal channel bits. [ECoherent](lean/ECoherent.lean): the forward capacity survives iff the backward count fits. Choose compatible slots across all horizons by a finite inverse-limit argument.
- [EOriginCost](lean/EOriginCost.lean): combine independent source and delivery tests. `singleCode` does not assume a pre-existing infinite code. [EPayment](lean/EPayment.lean): with a total extra-bit budget on a finite horizon, front-loading is optimal.
- [Joint](Joint.lean): specialize to the [verified v1.6.0 law](../rate/math/VerifiedRate.lean) with the logarithmic bound discharged. Full [local compiler report](evidence/analytic.txt).
- [EOrigin](lean/EOrigin.lean) and [ESource](lean/ESource.lean): provenance, postprocessing and admissible reports. [EProbe](lean/EProbe.lean): exact adaptive probe criterion. [ETapes](lean/ETapes.lean): randomized list-success bound.
- [EChoice](lean/EChoice.lean) and [EControl](lean/EControl.lean): indefinite policy, quantifier failure and checker preservation. [ETiming](lean/ETiming.lean) and [EFrontier](lean/EFrontier.lean): pipelined execution, exact residual uncertainty and rate cuts.

[Stock index](INDEX.md) · [Machine-readable classifications](classification.json) · [Stock closure](evidence/graph.json) · [Negative controls](controls.json) · [Exact examples](examples.py)

RCC means **Recursive Collapse Constraint**. It studies limits faced by an observer embedded in the system it investigates. Here the mathematical condition is explicit indistinguishability, not an assertion that every physical or intelligent system satisfies it. The earlier countermodels and qualifications remain in force.
