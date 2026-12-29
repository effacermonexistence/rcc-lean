# Irregular and noisy verification: a finite nonrecursive formula

The question has no single numerical answer without defining the channel, observation time, admissible strategies and success criterion. For the finite model below the exact answer is a finite sum with no recursive allocation calls. It is generally exponential. This is a cost identity, not an efficient general-purpose solver.

## Setup and quantifiers

Take nonempty finite worlds W, initial sender observations V, deadlines T, reports Z and answers Y. Times, messages, latent branches and alphabets need not be homogeneous. A truthful initial label in {1,…,K} is determined only by v(w). At later times a plan f in a finite allowed set F determines all transmission decisions. It must use only permitted observations, not future labels unless lookahead is granted. Include the initial observation in the sender's memory. Any dependence on its own initial label can then be compiled into the plan for that fixed labeling. The allowed plans, the channel law and the set of possible reports for a fixed plan must be independent of the chosen initial label itself. The first label is received reliably and separately.

O(f,t,w) is the set of receiver-visible reports possible by t, including source-side noise, side information, retained context and past signals where available. Encode the entire usable history, not just the latest symbol. This may include delayed or erased signals. The target is y(t,w). Require correctness for **every** supported history at **every** deadline. Exclude a feedback loop that changes the target or the channel according to a future decoder choice unless that loop has first been unrolled with the requisite causal constraints. Zero-probability impossible reports are not included. In a physical model every world has some possible report. A risk target or a distribution needs a separate formulation below.

## Formula

For plan f, draw an undirected edge between v(w) and v(w′) whenever at some common t the targets differ and O(f,t,w) intersects O(f,t,w′). Keep self-loops but merge parallel edges. Write E_f for the result and κ(V,S) for the number of connected components including isolates in the spanning subgraph with edges S. Put n=|V| and

$$
Z(k)=\sum_{f\in F}\ \sum_{S\subseteq E_f}(-1)^{|S|} k^{\kappa(V,S)} .
$$

If Z(n)=0 set K*=∞. Otherwise

$$
K_*=\sum_{k=0}^{n-1}{\bf 1}\{ Z(k)=0\}.
$$

Required reliable fixed-length bits are ceil(log₂ K*) when finite. This is a **finite combinatorial closed form**, not an elementary formula in the marginal fanout sizes. For unrestricted noiseless initial advice take v(w)=w. With a single decision and fixed transmitter it reduces to the characteristic graph of zero-error side-information coding. See [Witsenhausen 1976](https://doi.org/10.1109/TIT.1976.1055607). The alternating sum is the ordinary spanning-subgraph expansion of a chromatic polynomial, not a new graph invariant.

**Proof.** Conflicting worlds cannot share their initial label because the same report at that deadline would demand two different answers. Conversely under a proper coloring every attained triple (deadline, initial label, report) has a unique required answer. Define the decoder by this value and arbitrarily off the image. A looped graph has no solution. For any selected equal-color constraints S, the assignments satisfying them are constant on components and number k^κ. Expanding the product over edges of one minus the equality indicator gives the displayed inclusion-exclusion sum, including cancellation for loops. Thus Z counts feasible plan/color pairs, not decoders. One feasible positive k implies all larger k are feasible by reusing labels. A loop-free graph admits n colors. Summing the initial infeasible segment gives the exact optimum.

[Noisy.lean](lean/Noisy.lean) checks the equivalence with coloring, monotonicity, loop criterion and counting the infeasible segment. The inclusion-exclusion expansion above is by hand. [noise_check.py](noise_check.py) compares a direct decoded-table check with the expanded polynomial in 21,870 finite cases, including ambiguity, loops, repeated observations and infeasibility.

## Where the parameters matter

- Same binary signal budgets and two equiplausible states: a fully informative noiseless report needs one initial label; a common possible erasure requires two labels for exact recovery when the initial sender sees the truth. If the initial view is also identical, no number of initial labels suffices. Thus neither the alphabet nor the positive magnitude of an erasure probability alone determines the zero-error answer.
- When V=W, all continuations are legal and signals are noiseless, this formula and the [tree recurrence](../stream/lean/TreeSlots.lean) minimize exactly the same K: a code is a disjoint slot assignment and vice versa. For varying deadlines group the newly available symbols before each decision. For a growing sequence of compatible finite models with finite actions and observations, a uniform K at all truncations suffices for a consistent infinite strategy by finite branching, provided admissibility is prefix-closed and infinite admissibility is exactly satisfaction of all finite constraints. This is an existence statement.
- For a **finite stochastic** channel with a fixed error tolerance, enumerate deterministic causal strategies π at budget k, including decoders and any allowed feedback. Integrate each strategy over its specified noise law to get p(π,w), probability of meeting all deadlines in w. A deterministic Bayes solution maximizes Σμ(w)p(π,w); the worst-world version maximizes min over w. Randomization for the Bayes objective cannot beat a best deterministic strategy. With independent shared coins the worst-world value is the largest last coordinate v in the polytope λ≥0, Σλ=1, 0≤v≤1, Σλπp(π,w)≥v for all w. Equivalently, enumerate every nonsingular square active-constraint system including the equality, take the determinant ratio for v, discard infeasible vertices and take the largest remaining ratio. Compactness and linearity justify this finite expression. Replace Z(k)=0 by value below 1−ε for the same initial-segment formula when extra labels can be ignored and n is a sufficient saturation bound. For a general label-dependent channel one needs an independently supplied cap; the n cutoff no longer follows.
- If a reliable prefix is replaced by a noisy preamble, two different label values can also conflict. Then use the finite allowed-pair constraint product rather than the ordinary chromatic polynomial: sum over plans and assignments, multiplying the indicator of consistency at each attainable decoder input. This is exhaustive, not a promise of tractable computation. For arbitrary unbounded memory, noncompact actions, or no specified channel law, the finite formula does not settle all possible models.
