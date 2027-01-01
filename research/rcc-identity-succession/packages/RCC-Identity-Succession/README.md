# Identity under self-modification: sharp failure certificates for selecting implementations

**Ben Bae · Lua (AI collaborator) · Omar AGI**  
[한국어 보고서](REPORT.ko.md) · [Prior-art audit](ORIGINALITY.md) · [Lean index](INDEX.md) · [Reproduce](VERIFY.md)

## Abstract

A replacement may implement the same protected behavior in several ways. Which command realizes it can depend on an unobserved environment, and diagnosis can change that environment. We separate a fixed behavioral contract from the set of implementations that satisfies it. We characterize continuity under arbitrarily interleaved replacements, distinguish existence of an unbounded succession from finite tests, and determine exact worst-case witness sizes for the failure of a single adaptive installer. In particular, with r questions per round, D rounds, at most b successful commands at a state and two replies, the bound is $(br+1)r^{D-1}$ when the allowed set is preserved. With a mutable set and exact horizon it is $(b+1)r^D$, even for the same fixed reference. Both are attained in a concrete behavioral transition system. These are conditional mathematical statements, not claims of validated cognitive models.

## 1. From language to a test

[ISEI](https://www.effacermonexistence.com/isea) motivates persistence through invariants and reconstruction from cues. [RCC](https://www.effacermonexistence.com/rcc) motivates incomplete observation; [TDR](https://www.effacermonexistence.com/tdr) motivates distinguishing a pre-change state from what follows a reset. The following are chosen definitions, not quotations. The [earlier study](https://github.com/effacermonexistence/rcc-lean/tree/f5270bd471faab4fc27b01dc7a8851f4db351822/research/rcc-identity-witness) tested behavioral restoration. We now allow replacement during operation and selection among multiple admissible commands.

In a deterministic transition system with ordinary inputs I write $B_x(u)=P(\delta^*(x,u))$ for the protected profile after finite word u, including the empty word. We keep the profile rule P fixed across versions. State can include the implementation, the version, and mutable memory. Put $x\sim y$ iff $B_x=B_y$. This means agreement at the chosen interface, not shared internal history or phenomenal identity. A successful improvement is a permitted edge from x to y satisfying $x\sim y$ and $G(x)<G(y)$ for a specified natural-valued rank.

**Theorem 1 (interleaving).** Run two machines from the same arbitrary state. Both consume identical ordinary inputs. Only the second can take atomic replacement steps between inputs. Agreement of the two current profiles after every finite mixed prefix is equivalent to each allowed replacement having behaviorally equivalent endpoints.

*Proof.* Follow one replacement by an arbitrary ordinary suffix for necessity. For sufficiency, equality of B is preserved by ordinary input, by restricting to words with that first symbol. A replacement preserves it by transitivity. Induct on mixed prefixes. [continuationIff](proof/Continuum.lean#L57). Equivalently there is a relation on the two states preserving current observations and closed under every common input [invariantIff](proof/Continuum.lean#L27). The theorem quantifies over all starts; a restricted set of starts would require a reachability qualification. It does not model an update interrupting an atomic ordinary step.

**Finite tests.** For every N, two counters starting at N+1 and N+2 emit identical profiles on all words of length at most N. At length N+1 one has reached zero and the other has not. [delayed](proof/Continuum.lean#L89). This is a family with no uniform test horizon, not impossibility of verifying a given finite machine.

## 2. Can identity coexist with unbounded improvement?

If rank factors through B, then strict gain inside an equivalence class is impossible [noGainInside](proof/Continuum.lean#L71). If the protected interface excludes the capability to be improved, incompatibility need not follow. In the [construction](proof/Continuum.lean#L134), the protected bit is the XOR of payload and encoding flag; ordinary input can change it. An upgrade toggles the encoding and repacks the payload without changing that bit. A separate task interface answers task i with i+1 exactly when i is below a cutoff. Each upgrade preserves all previous answers and adds one. The chain is unbounded in this rank [for every finite index](proof/Continuum.lean#L145) while every mixed prefix retains the protected behavior. It is an abstract expanding task domain, not a training algorithm or an assertion that an unrestricted agent will adopt such upgrades.

**Theorem 2 (feasible paths).** For a directed permission relation R an infinite path from x with strict gain and preserved B exists iff some set X contains x and

$$
\forall y\in X,\ \exists z\in X:\quad R(y,z)\land B_y=B_z\land G(y)<G(z).
$$

Take the path image in one direction and select an in-set successor at each state in the other [regionIff](proof/Indefinite.lean#L17). This is an existence statement using classical choice, not a computability result or a guarantee about every scheduler. If R permits every replacement, the exact criterion becomes unbounded rank inside the initial behavioral class [freeIff](proof/Indefinite.lean#L40). Otherwise even arbitrarily long successful finite paths need not suffice. Our [counterexample](proof/Indefinite.lean#L58) makes an infinitely branching first choice of a finite fuel budget and then spends fuel monotonically. The branch selected for a longer demonstration need not extend a shorter one.

## 3. A common installer under partial observation

Each hidden context w gives an immutable reference old(w) and installation map install(w,a). Define the actual allowed set

$$
L(w)=\{a:B_{\mathrm{install}(w,a)}=B_{\mathrm{old}(w)},\
G(\mathrm{install}(w,a))>G(\mathrm{old}(w))\}.
$$

There are r≥1 questions per round. A depth-D plan is a deterministic tree, with next question chosen from prior emitted replies alone. A query can have adversarial outcomes and change the hidden state; every query is live in the operational model. A terminal command must be in the terminal world's L. Reference preservation and preservation of L are *different* conditions.

**Theorem 3 (interface transfer).** Let a plan induce a replacement edge for every terminal execution from any admitted context, including all nondeterministic outcomes. Every such query run can finish, all induced edges strictly increase rank and all mixed prefixes preserve current readings iff that plan succeeds in every admitted context. [runIff](proof/Succession.lean#L13) unfolds all possible endpoints, [keeps](proof/Succession.lean#L56) transports the reference, and [operational](proof/Succession.lean#L69) applies Theorem 1. This concerns the induced edges. Existence of an indefinitely available succession still needs Theorem 2. No test input is assumed to reveal a hidden state to the controller.

Define H as the smallest N such that every infeasible set of possible starting contexts has an infeasible subset of size at most N, taking the worst case over the stated class. Subsets can each choose their own plan; within a subset a single plan must work. The Lean predicate uses tuples of N, permitting repetitions. Empty sets are feasible here. H is not a sample guarantee or a failure rate.

## 4. Exact sizes for multiple acceptable implementations

**Theorem 4.** Let $b,r,D\ge1$, command alphabet nonempty and $|L(w)|\le b$ at every state. A list of b slots covering the valid commands formalizes the cap. Assume total queries. Frozen means precisely that every transition preserves the entire set L, even when distinct contexts require different sets.

| Class | Worst-case H | Formal upper and matching lower |
|---|---:|---|
| Binary replies, frozen | $(br+1)r^{D-1}$ | [upper](proof/Aliases.lean#L147) · [lower](proof/Menu.lean#L102) |
| Three or more replies, frozen | $(b+1)r^D$ | [upper](proof/Aliases.lean#L47) · [three](proof/Menu.lean#L108) · [larger](proof/Tables.lean#L141) |
| Binary replies, mutation allowed, exactly D | $(b+1)r^D$ | [upper](proof/Aliases.lean#L47) · [lower](proof/Rewrite.lean#L104) |

At b=1 the first two formulas recover the [earlier bit bounds](proof/Menu.lean#L122). With frozen permissions, early answers can be padded by further queries [without losing validity](proof/Limits.lean#L11). No such inference is made in the last row. In Lean, positive D is often written d+1.

### Upper bounds

At depth zero choose one pivot world, then one blocker per permitted action of the pivot. At most b+1 suffice. At positive depth every failing first question has a failing reply branch. Pull witnesses back to predecessor worlds and unite over questions, multiplying by at most r per round [iteration](proof/Audit.lean#L148). This already gives the last two bounds.

For two replies, at the **last** question select a failed branch for one fixed question. Its terminal witness S uses at most b+1 worlds. Frozen permissions make S terminally inconsistent already at the source. For any other question take a failed reply. If a member of S can give that reply, use it as pivot and add at most b blockers from that branch. Otherwise all of S can give the opposite reply, already precluding a common command. Thus $(b+1)+(r-1)b=br+1$ suffice. [Pivot reuse](proof/Aliases.lean#L78) · [binaryBase](proof/Aliases.lean#L105). Applying the general iteration to the preceding D−1 rounds gives the first row. The proof needs no distribution, independence or favorable selection of nondeterministic outcomes.

### Matching constructions

Use commands 0,…,b, with exactly one veto in each context.

* Two replies: one central context vetoes 0 and replies 1 to every question. For each q there are b private contexts, one per veto 1,…,b; only question q receives 1 from that group. Every question has a reply-1 branch vetoing every command. Deleting the central context permits command 0. Deleting a private context permits its question, its missing veto on 1, and 0 on 0.
* Three replies: each question has its own complete group of b+1 vetoes. The matching group returns a blank. Other groups return one bit indicating whether the veto is zero. This bit admits a common legal action. A single deletion makes the corresponding question successful.
* Extend either construction with D−1 address symbols. On a match advance; on a mismatch flag the mismatch and reveal whether the veto is zero next round. The all-match branch selects an intact last-round obstruction. Deleting one world allows its prefix to be followed and its last-round deletion rule to be used. [Lift and exact count](proof/Lift.lean#L165).
* With a mutable installer, use D address symbols and b+1 possible initial vetoes per address. On any mismatch emit a bit and set the veto to zero. With no mismatch it stays unchanged. On the all-match branch all vetoes remain possible. Deleting one case lets the tester follow its address, choose the missing veto on that branch, and a nonzero command after a mismatch. The increase over the frozen binary bound is [exactly](proof/Rewrite.lean#L129) $(r-1)r^{D-1}$, independent of b.

These are not merely opaque feasibility predicates: a [one-step latch](proof/Transfer.lean#L20) realizes the vetoes. Every installation raises the rank and looks unchanged immediately, but the vetoed command corrupts the next protected observation. The reference stays fixed even when vetoes change. [Binary transfer](proof/Transfer.lean#L94) · [ternary transfer](proof/Transfer.lean#L99) · [mutation transfer](proof/Rewrite.lean#L124).

## 5. Attempts to weaken or reduce the result

**A common dictionary can remove the entire extra cost.** Suppose every command raises rank, each command has one protected meaning across contexts, and the dictionary covers every behavior. Then choosing a command and choosing the required behavior give identical feasibility on every subset. Translate at leaves and induct on queries [noAliasCost](proof/Dictionary.lean#L18). Even with b distinct implementations per behavior, binary replies recover the previous $(r+1)r^{D-1}$ bound [including tightness](proof/Dictionary.lean#L113). Thus counting the number of implementations alone is misleading.

**Terminal Helly number two is not the same as a unique answer.** Commands can also be r-bit vectors, with each context constraining just one coordinate. An incompatible pair suffices at a leaf. At the last question q hide the demanded bit of coordinate q, exposing the demanded bit at all other coordinates. Removing either demand at coordinate q makes q usable. Prepend the address construction. This attains [exactly $2r^D$](proof/Coordinates.lean#L149) with two replies and frozen requirements, despite a [pair at the leaf](proof/Coordinates.lean#L27). It does not violate the theorem: each context has $2^{r-1}$ valid vectors. This separates two tempting definitions of the complexity parameter.

**Known mathematics vs research candidate.** [Tables.lean](proof/Tables.lean#L43) identifies an ordinary intersection problem on the space of causal plans. Examples are a reply table and one forbidden command. [The two](proof/Tables.lean#L94) and [three-symbol](proof/Tables.lean#L99) exact bounds hold on that domain as well. Neither Helly theory nor behavior equivalence is claimed as new. See [the reduction audit](ORIGINALITY.md). The present verification proves neither publication priority nor a physical or phenomenal model.
