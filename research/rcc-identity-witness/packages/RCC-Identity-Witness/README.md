# How many possible pasts certify that one observer cannot recover its identity?

**Exact dual Helly numbers for causal response tables**  
Ben Bae · Lua (AI collaborator) · Omar AGI  
[한국어 연구 보고서](REPORT.ko.md) · [Open the offline experiment](Lab.html) · [Prior-art reductions](ORIGINALITY.md) · [All Lean statements](INDEX.md) · [Run the checks](VERIFY.md)

## Abstract

What can be decided about a pre-reset state from one adaptive interrogation of a changing witness? We quantify the size of a smallest certificate that **no** common protocol works. For Boolean targets and depth D ≥ 1, r available questions per round and m possible replies, the worst such size is 2 for m=1, $(r+1)r^{D-1}$ for m=2 and $2r^D$ for m≥3. The domain consists of all deterministic response tables indexed by the history of **questions**, without rewind. A sharper final-round argument explains the binary exception. Deterministic machines attain both bounds. The upper bounds extend to specified adversarial transition relations. We also characterize the surviving cue as a coloring problem and connect the results to restoration of future behavior. The theorems concern information needed to recover a specified target, not whether subjective experience exists.

## 1. The object and quantifiers

Let Q have r≥1 elements and O have m≥1 elements. A table $x:Q^*\times Q\to O$ gives the next answer after the questions asked so far. An example is $(x,b)$ with an immutable Boolean label. A depth-D plan is a complete tree, its internal nodes labeled by questions and its outgoing edges indexed by replies. The plan follows one path, choosing questions causally, then predicts b. Repeating a question need not repeat an answer. The plan has neither the full table nor the label as input.

Let $\mathcal C_D$ be the class of induced Boolean maps on tables. Write H for the least N such that every unrealizable set of labeled examples contains an unrealizable subset of size at most N. This is the dual Helly number, not the number of examples a random audit must sample. In particular, checking **every** subset up to this size and checking **one** such subset have different meanings. The finite-depth plan family is finite even on the unrestricted domain of tables.

**Theorem 1.** In the model above,

$$
H(r,m,D)=
\begin{cases}
2 & D=0\ \text{or }m=1,\\
(r+1)r^{D-1} & D\ge1,\ m=2,\\
2r^D & D\ge1,\ m\ge3.
\end{cases}
$$

[Formal statement](proof/Alphabet.lean#L99) · [Depth zero](proof/Alphabet.lean#L125). The code uses D=d+1 for positive depths. In Lean, a witness is a tuple of N examples and its image; repetitions allow padding smaller nonempty obstructions. An empty sample is realizable. At depth zero or with one reply, only constant hypotheses are available and conflicting labels suffice.

### The smallest asymmetric example

Two questions, one reply bit and one step. Three labeled tables are (11,1), (10,0), (01,0). Each two-element subset is realizable, but neither column suffices on the full sample. The pair (10,0), (01,0) calls for the same label, not necessarily the same starting state. This is the d=0 case of [TwoReply.sharp](proof/TwoReply.lean#L158).

## 2. Upper bounds, also for changing systems

A [lab](proof/Audit.lean) consists of a hidden state, a possibly nondeterministic question/reply/next-state relation and a terminal acceptance relation. Success requires that the selected query have a successor in every possible state and that the continuation succeed for every permitted outcome. No result is certified by a dead transition. All branches use exactly the stated depth. With total queries, a nonempty menu and preservation of already valid terminal actions, [padding](proof/Limits.lean#L11) makes this equivalent to allowing early termination. Those assumptions do not apply automatically to mutable targets.

**Lemma 2 (lifting).** If at depth j a failed problem always has a witness of at most h≥1 states, then at depth j+d one of size at most $hr^d$ suffices.

*Proof.* If the first choice q fails, either it is dead on a single admitted state or at least one reply z produces a failing successor set. Otherwise the continuation for each reply gives a common tree. Take the bounded witness in that successor set and pull each state back to one initial predecessor with that particular reply. The union over the r possible first questions still defeats every possible plan. Induct. The choice of a continuation on an arbitrary response space is classical. [Split](proof/Audit.lean#L45) · [Pullback per question](proof/Audit.lean#L119) · [Iteration](proof/Audit.lean#L148).

An exact answer at depth zero needs at most two conflicting examples. For h terminal actions with arbitrary acceptability, choose one refuting example per action. This gives $2r^D$ and $hr^D$ respectively. The latter is tight for h≥2 when a separate blank and h label symbols are available [by construction](proof/Size.lean#L113).

**Lemma 3 (two replies).** With two replies, total queries and a fixed Boolean target, the one-round witness bound improves to r+1.

*Proof.* For some initial query choose two states giving the same possible response and requiring opposite labels. They rule out both constant decoders. Include the first state and choose one possible reply for it under each question. This forces the orientation of any remaining nonconstant decoder, since a nonconstant Boolean map of one bit is a bijection. For each question choose one state and a possible reply contradicting that orientation. For the initial question use the second state already chosen. This gives 1+r states, not 2r. The argument also works when more than one outcome is possible for a query in a state. Iterate Lemma 2 from this improved base. [Proof](proof/Binary.lean#L53).

## 3. Matching lower bounds

**Three replies.** Use hidden states $(u,b)$ with $u\in Q^D$. Each question consumes one address symbol. On a match return the same blank for both labels; otherwise return b. The all-blank branch of any proposed tree determines an address, and both labels there are possible. Delete any one example. Ask according to its address; a nonblank identifies b, while an all-blank run must have the opposite label. Every proper subset therefore works. The reply alphabet is fixed to three, independent of r and D. Replacing b by an h-valued tag that forbids exactly the like-numbered terminal action yields the general h construction. [Construction and deletion](proof/Shadow.lean) · [Cardinality](proof/Size.lean).

**Two replies.** Use $r^{D-1}$ hidden prefixes of length D−1 and r+1 possibilities per prefix. A prefix match emits 0; a mismatch emits 1 and on the following tick the actual label is read. There is always a tick left. In the final test for a matching prefix the distinguished positive state returns 1 on every question. Negative state j returns 1 only on question j. Hence every last question fails on the whole group. If a negative is removed, ask its index; if the positive is removed, use the constant negative. Following the deleted example's prefix therefore solves any proper subset. [Full group fails](proof/TwoReply.lean#L45) · [Deletion succeeds](proof/TwoReply.lean#L77) · [Sharpness](proof/TwoReply.lean#L158).

**Why this proves Theorem 1.** Every deterministic sensor above has a table obtained by folding the question history into its state. For every plan, table prediction agrees with plant execution because the target does not change. Pulling back any too-small obstruction would contradict the tight lab example. In the other direction, a residual table and its label form a special total lab. [Equivalence](proof/Census.lean#L37) · [Simulation](proof/Census.lean#L67) · [Two](proof/Census.lean#L87) · [Three](proof/Census.lean#L98). Larger alphabets admit the smaller examples by relabeling and retracting symbols [without changing the plan budget](proof/Alphabet.lean#L18).

## 4. Behavioral identity is an operational target

The [ISEI essay](https://www.effacermonexistence.com/isea) discusses an anchor line and relational continuity. The prior [Atlas model](https://github.com/effacermonexistence/rcc-lean/blob/3944432a6a984530d07928f164a381c1be5abfe6/research/rcc-theory-atlas/packages/RCC-Theory-Atlas/proof/Mind.lean#L189) requires the profile after every finite future input word to be preserved. This is stronger than reinitializing a self-description. Write B(s) for that function. A constant cue by itself restores all behaviors iff B is constant across starting states [for a nonempty system](proof/Identity.lean#L47).

For a changing relational witness with an inaccessible reference to the original state, a terminal action is a restored state a; require $B(a)=B(s_\mathrm{original})$. The leaf bound is still two because every required trace has a representative. The general upper bound follows [here](proof/Identity.lean#L82). With binary replies, total transitions and preserved original reference, **any number of behavior profiles** still admits the sharper bound: if three distinct traces occur, three states already refute any one-round scheme. Otherwise reduce to the bit problem. For r=1 the general bound suffices. [Proof](proof/Profiles.lean#L105). The lower examples embed via two different five-coordinate profiles with identical scalar sum; the profile dynamics in this embedding are intentionally constant. [Sharp examples](proof/Identity.lean#L109). This does not assume all real identity profiles are binary.

**Pre-change vs post-change.** Under exactly D questions, allow the desired bit itself to become false on a mismatch and report only the match flag. Every path with a mismatch then ends with known target false. The all-match path remains ambiguous. The same deletion construction restores $2r^D$ as a sharp worst case even with binary replies [for this changed task](proof/Mutation.lean#L90). It is a counterexample to dropping target preservation, not proof that the original identity was recovered.

**Information vs access.** In the three-reply family with r≥2 and D≥1, polling two different first questions on copies with the same initial state suffices. Yet no finite budget on one copy guarantees recovery: after the hidden word ends, this particular lab answers blank forever. One surviving bit about whether the first address symbol is 0, not the target itself, suffices [instead](proof/Continuity.lean#L41). [Single-copy separation](proof/Continuity.lean#L65). A passive countermodel in which every response can be read on the same copy, without mutation or a binding budget, reduces to a pairwise obstruction [after the complete finite menu](proof/Limits.lean#L74).

## 5. The price of an anchor

A fixed encoder sees a local cue v. A decoder knows both the public scene e and the code symbol and then selects the adaptive plan. Place a hyperedge on the cues of each bounded failing tuple in each scene. For **each fixed code**, a successful decoder exists iff no such edge is monochromatic. Thus for finite cues the least alphabet size is the weak chromatic number when feasible. A singleton obstruction can make even unlimited coding insufficient. This is not simultaneous disclosure of the world to the encoder. [Equivalence](proof/Anchor.lean#L28).

Conversely every family of nonempty edges up to the corresponding sharp rank can be realized by one such architecture: pad edges by repetitions, index the minimal bad cohort by the positions in the edge, and return the associated vertex as the surviving cue. A color class fails precisely when it contains the whole cohort. This direction assumes freedom to design the cue map and use a public scene per edge. It does **not** assert that any specific physical memory implements such a map. [Three-reply representation](proof/Anchor.lean#L91) · [Two-reply representation](proof/Anchor.lean#L114).

## 6. Interior state and conclusion

A hypothetical attribute H with nonempty codomain is readable from the complete counterfactual behavior precisely when equal B implies equal H. In a doubled model whose extra bit does not enter the outputs, behavioral restoration coexists with inability to recover the bit. This is an identifiability result, not a demonstration that experience is such a bit. Nothing here determines whether a given person or AI has phenomenal experience. [Criterion and countermodel](proof/Identity.lean#L13).

The key distinction is between access to **all possible responses**, access to **one actual response history**, and recovery of **whatever lies beyond the chosen behavioral equivalence**. Only the first is available in a static factorization argument. The exact witness sizes measure the cost of certifying impossibility in the second. No observation model establishes the third without a bridge. The [prior-art audit](ORIGINALITY.md) separates old ingredients from the unresolved priority question.
