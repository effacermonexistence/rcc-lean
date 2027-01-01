# Inverse design of reliable collective decisions

**When can one read be saved? Exact tests for non-repeating observations**  
Ben Bae · Lua (AI collaborator) · Omar AGI · RCC research

[한국어](REPORT.ko.md) · [Design tool](TOOL.md) · [Prior-art audit](REDUCTIONS.md) · [Lean index](INDEX.md) · [Reproduce](VERIFY.md)

### Main result

A target need not specify the hidden world, only an action allowed in that world. We give an exact inverse recursion from targets and observation constraints to sufficient installations. This recursion reduces to standard decision-tree methods. The more specific result is a **closed test for the penultimate worst-case depth**. For binary decisions with no three-way agreement across both labels, pairwise distances determine whether $3b+h+1$ reads suffice. They need not determine whether $3b+h$ suffice. With at most one lie and injectivity within each label, we classify **all** budgets, without enumerating decision trees.

Our running example has nine possible sensor positions, one arbitrary wrong record and two marked omissions. Specify the maximum number of installations $K$ and reads $m$. The design is possible exactly when

$$ (K\ge8\ \land\ m\ge7)\quad\lor\quad(K\ge9\ \land\ m\ge6). $$

[Kernel-checked equivalence for every pair of budgets](proof/Trade.lean#L71). There is a trade, not one universally cheapest architecture.

## 1 · Model and reduction

A fixed world $x\in W$ determines a normal reply $c_i(x)$ at each test $i$. Every installed coordinate is usable at most once. Distinct coordinates may implement the same partition. At most $b$ replies can be replaced by arbitrary symbols and at most $h$ others by a marked erasure. Each consumes one read. A deterministic reader selects the next unused coordinate from past replies. It must succeed for every world and damage pattern. No probability, trust label or truthful oracle is given.

For the binary problem the target is $v(x)\in\{0,1\}$, not full reconstruction. For a panel $S$ let $D_{xy}$ be the number of its entries with different replies for $x,y$. Write $x\perp y$ for opposite labels. $Q(S)$ is the minimum worst-case number of reads, infinite if impossible. The static condition is

$$ P:\qquad D_{xy}\ge 2b+h+1\quad\text{for all }x\perp y. $$

This condition is necessary even adaptively and sufficient when reading everything. Erase up to $h$ disagreements and split the rest between two worlds; conversely count the mismatches in any common record. [Inherited equivalence](proof/Static.lean#L51).

**Exact reduction.** Expand each world to all its permitted damaged answer sheets. Regard each sheet as an object with deterministic coordinate tests, labeled by the original answer. Every legal branch extends to a full sheet by filling unused coordinates truthfully. Conversely every sheet supplies a legal sequence of replies. [Reduction.toDFEP](proof/Reduction.lean#L154) proves equivalence for **each** depth and distinct-site list, not just eventual solvability. Inside the proof, after a test the surviving sheets projected to unread sites coincide with the new damage budget [by extension at the deleted coordinate](proof/Reduction.lean#L82). Repeated readings with independent new noise would not have this justification.

For a finite table, merge identical observable rows with identical labels. Identical rows with conflicting labels prove impossibility. Otherwise the result is a worst-case discrete function evaluation problem with unit test costs, in the sense of [Cicalese, Laber & Saettler, §1](https://proceedings.mlr.press/v32/cicalese14.pdf#page=2). We do not use their average-cost criterion. See [the audit](REDUCTIONS.md) for which additional conclusions do and do not follow.

## 2 · Design before deployment: necessary and sufficient

Use a public sufficient state $z$ (e.g. the remaining budget of each hypothetical world, plus remaining holes). A terminal action must work for **all** live worlds. For a general action relation $A(x)$ this means $\bigcap_{x\ \mathrm{live}} A(x)\ne\varnothing$. Treat an impossible leaf as vacuous. The available menu $U$ is fixed, but the installation has not been chosen. Let $\mathcal F_m(z,U)$ be the family of required supports, reduced to its inclusion-minimal members for finite menus.

1. If a common action exists, return $\{\varnothing\}$: no further hardware needed.
2. Otherwise, if no read remains, return $\varnothing$: no solution.
3. Choose a root $i\in U$. For each admissible reply $r$ obtain a child demand $D_r$ from $\mathcal F_{m-1}(z_{i,r},U\setminus\{i\})$. A reply with no child solution invalidates this root. Form the support
   $$\{i\}\cup\bigcup_r D_r.$$
4. Take the union of alternatives over all root choices and all child selections. Remove supersets only after preserving the alternatives that can change a later union.

**Theorem 1.** A legal installation $S\subseteq U$ supports an adaptive tree of depth at most $m$ iff some generated demand $D$ is contained in $S$. To encode installation constraints $\mathcal P$, require $\exists D\in\mathcal F_m,\ \exists S:\ D\subseteq S\subseteq U,\ \mathcal P(S)$. For nonnegative upper costs and size caps, test $S=D$. For nonmonotone wiring requirements, allow a larger legal completion. The game must remain the same when unused hardware is present.

*Proof.* Extract the root and all reply subtrees from a winning tree. Their support union is installed. In reverse, choose a witnessing root and corresponding subtree per reply. Because every child removes the root, no read repeats along a path. Branches can reuse hardware not used in the common prefix. The bound concerns a single pre-installed union, not a different installation after seeing the reply. [Reachable-leaf semantics](proof/InverseTree.lean#L43) · [inverse recursion](proof/InverseTree.lean#L92) · [permitted installations](proof/InverseTree.lean#L142) · [binary game bridge](proof/Compile.lean#L80) · [action-valued specialization](proof/Compile.lean#L117).

The Lean relation includes nonminimal solutions. [Pruning](proof/Compile.lean#L11) proves that retaining a subfamily with a representative below each demand preserves its upward closure. Existence of minima uses finiteness in the implementation. [The dual](proof/Compile.lean#L26) says that to defeat a proposed installation one must exclude every common action and exhibit a defeating reply for **each** available root. Failure of one suggested tree is not such a certificate.

**Why the union matters.** In the [address example](examples/address.json) a world contains two independent bits and a selector. Recover the bit indicated by the selector. Reading the selector and one bit takes two queries, but all three addresses must be installed. Counting the largest child support alone underestimates installation. Conversely adding branch costs double-counts shared sites.

## 3 · A weaker premise than conditional injectivity

Let $a$ bound the number of sites where three distinct worlds with both labels represented all return the same symbol. This is a count per triple. The parent assumed that distinct same-label worlds themselves agreed at most $a$ times. This implies the new condition, but the reverse fails [even at zero](proof/Frontier.lean#L72).

**Theorem 2.** Under this mixed-triple condition and $P$,

$$Q(S)\le\min\{|S|,a+3b+h+2\}.$$

[Three-way theorem](proof/Three.lean#L103). To see why, let $t$ be the count of nonerased replies, $\ell_x$ the mismatches for world $x$, $H$ the remaining erasure budget, and $U$ the unused tests. A world is live if $\ell_x\le b$. Maintain:

$$D_{xy}(U)+\ell_x+\ell_y>2b+H\quad(x\perp y),$$

$$t\le r+\ell_x+\ell_y\quad\text{for live }x\perp y.$$

The second inequality is necessary for a root deadline $2b+h+1+r$: a pair whose remaining allowances can hide all remaining queries cannot be separated. When it is tight, the next test must separate the pair [or the common answer defeats the deadline](proof/Gate.lean#L88). Conversely separating all tight pairs preserves the inequality; erasures do not change it.

Use $r=a+b+1$. For any third distinct world $z$, $t\le a+\ell_x+\ell_y+\ell_z$. At tightness $z$ cannot be live. Thus only one pair can require attention and the first inequality supplies a separating test. After $r+2b+1$ unmarked replies no opposite pair remains. The $|S|$ bound is independent.

## 4 · Exact test for saving one read

Assume $a=0$ and $b\ge1$. For each ordered center $x$ and distinct rivals $y,z$ both opposite to $x$, define

- $R_{xyz}$: number of tests with **three distinct** truthful symbols;
- $E_{xyz}$: number where $x$ differs from **both** rivals, even if $y,z$ coincide.

**Theorem 3.** The exact inverse test is

$$ Q(S)\le3b+h+1\quad\Longleftrightarrow\quad P\ \land\
  \forall(x;y,z):\ [R_{xyz}\ge h+1\ \lor\ E_{xyz}\ge b+h+1]. $$

The disjunction is evaluated separately for each triple. If $P$ holds but one triple fails, then $Q(S)=3b+h+2$. [Exact threshold](proof/ExactCost.lean#L69) · [endpoint](proof/ExactCost.lean#L74).

**Necessity (even without the mixed-triple restriction).** Suppose $R\le h$ and $E\le b+h$. While protecting $x$, answer as $x$ whenever it matches at least one rival. This increases the sum of rival mismatches by at most one. When $x$ differs from both and the rivals agree, answer as both rivals while the center can absorb a lie. Otherwise erase this location. There are enough resources: keep the unused three-distinct count at most $H$ and unused center-separating count plus $\ell_x$ at most $b+H$. When the sum of rival losses reaches $2b+1$, at least one rival is still live. The remaining two-world lower bound forces at least $3b+h+2$ reads overall. A policy stopping before that threshold still has conflicting worlds. [Adversarial induction](proof/ExactCost.lean#L10).

**Sufficiency.** Set $r=b$. Tight pairs are edges between live opposite labels. Two disjoint tight edges are impossible: their four losses would sum to $2t-2b$, but at most two of those four can match an ordinary reply, so the sum is at least $2t$. A pairwise-intersecting bipartite edge family is a star. Two tight edges with center $x$ force $\ell_y=\ell_z=b$ and $t=2b+\ell_x$. This follows from the three-world mismatch inequality. Three different leaves are impossible: over the star's four vertices, $2t\le2\ell_x+\ell_y+\ell_z+\ell_w$, contradicting $b>0$ at the forced losses. [Star analysis](proof/Star.lean#L7).

Thus at most two edges need a simultaneous discriminator. In the two-edge case, for each mixed triple preserve at least one of

$$H+t<R(U)+\ell_x+\ell_y+\ell_z,$$
$$b+H+t<E(U)+2\ell_x+\ell_y+\ell_z.$$

Every nonerased reply charges at least one mismatch. Three distinct symbols force two, and when the center differs from both the center-weighted charge is at least two. Each erasure consumes at most one witness. At the forced losses, the first inequality leaves $R(U)>H$ or the second leaves $E(U)>H+b-\ell_x$. Either yields a test splitting both edges. With one tight edge use pair separation. With none use any available test. [Invariants](proof/Triad.lean#L84) · [site selection](proof/Star.lean#L78) · [termination](proof/Star.lean#L106).

**Reduction to distances.** A mixed triple never has a unanimous column, so counting the four possible equality patterns gives

$$R_{xyz}=D_{xy}+D_{xz}+D_{yz}-2|S|,\qquad E_{xyz}=D_{xy}+D_{xz}-|S|.$$

[Distance identities](proof/Distances.lean#L7) · [exact distance-only characterization](proof/Distances.lean#L47) · [constrained synthesis](proof/Distances.lean#L53). Column positions are not needed to decide this deadline from the labeled distance matrix and size; they are needed to implement the policy. Under conditional injectivity $y,z$ never coincide, so $R=E$; the criterion becomes just $E>h$. Equality of distance matrices does **not** determine the next shorter deadline in general (§5).

**Why two kinds of triple counts?** Use three worlds $x,y,z$ with only $x$ positive. A test named for a world reports whether that world is true. Take $x,y,y,z,z$ with independent positions. Under one lie and no erasures every opposite pair has distance three. The sole center-separating position has the rivals agreeing. The weaker $E>0$ test passes but exact cost is five, not four. Adding another $x$ position permits four reads. [Checked counterexample and repair](proof/Frontier.lean#L83).

## 5 · All depths for one lie

Assume both binary labels occur and each column is injective within each label. A *full* column separates all opposite pairs. A column *exposes* $x$ if it separates $x$ from every world of the opposite label. Let $G$ be the number of full columns and $L_x$ the number exposing $x$. Use the first applicable row in the table.

| First applicable condition with $b=1$ | Exact $Q(S)$ |
|---|---:|
| Some opposite pair has distance less than $h+3$ | Impossible |
| $G\ge h+1$ and every $L_x\ge h+2$ | $h+3$ |
| For every triple, $E_{xyz}\ge h+1$ | $h+4$ |
| Otherwise | $h+5$ |

[All deadlines](proof/OneFault.lean#L145) · [inverse installation test](proof/Frontier.lean#L37). Zero lies has the corresponding complete two-level rule: after $P$, use $h+1$ if $G>h$, else $h+2$ ([Lean](proof/Frontier.lean#L17)).

At the shortest possible nontrivial deadline every opposite pair is tight initially. Even erasing successive openings must leave a full question. A truthful first answer for $x$ then forces another exposure of $x$ even if the remaining erasures fall there. This gives both counts. Conversely obtain a full reading, then expose the indicated world using a second site, retrying on erasures with fresh sites. An out-of-image first answer costs all worlds one mismatch and can be handled by a harder supported branch. If conflict remains after two ordinary replies, every survivor has spent its lie. At most one rival of the indicated world can survive. If it has only one opponent, use the residual pair distance. If it has more, the second test did not expose that rival, so there are still enough exposing sites for it. [Last step](proof/Last.lean#L49) · [opening and second selection](proof/OneFault.lean#L7).

The earlier [equal-distance pair](https://github.com/effacermonexistence/rcc-lean/tree/fe268c4103477447d944567f0212ed66f4866779/research/rcc-observer-design/packages/RCC-Observer-Twins) illustrates the missing variable. With one lie, zero erasures, both panels have the same six distances and require four fixed tests. X has two full columns; Y has none. X needs three adaptive tests, Y four. Both pass the distance-only four-read threshold, as they must.

## 6 · From wave geometry to a design frontier

Use the parent [excitable-ring orbit family](proof/Trains.lean). A nonempty, aligned, periodic pulse train with at least two nonfiring ticks after each pulse moves in a single unknown direction. The number of pulses and phase are unknown. A read is one entire circuit at a distinct position; a lie corrupts one whole record, not one bit. Phase is stable across reads. A single position cannot expose the sign. Conditional on sign, one truthful tape fixes the train.

Take a divisor basis $B$: every entry divides $N$ and is at least three, and every divisor of $N$ of size at least three contains a basis divisor. For $q\in B$ classify positions by $2i\bmod q$. Static feasibility means at least $2b+h+1$ selected positions outside each single class. The condition to attain $3b+h+1$ reads for $b\ge1$ is additionally at least $h+1$ selected positions outside **every union of two classes at the same modulus**, allowing repetitions.

*Bridge.* Fix the central train first. Its least period selects a common basis divisor for every opponent. The positions agreeing with any one opponent must be in a single residue at that modulus. Conversely fix a single regular train of spacing $q$ and choose two opposite phases, one per residue. If the phases coincide, the pair condition already controls the case. [Common center](proof/TwoResidues.lean#L12) · [two phases](proof/TwoResidues.lean#L59) · [equivalence](proof/TwoResidues.lean#L94). For one lie no full position exists, so the only finite optima are $h+4$ or $h+5$. [All ring deadlines](proof/RingInverse.lean#L32).

**Nine sites.** For $N=9$, only the modulus three is needed. Under one lie and two erasures, outside every class we need five sites. Sum the three inequalities: $2|S|\ge15$. Outside every pair we need three sites for the faster goal; summing gives $|S|\ge9$. The first eight positions have multiplicities 3,3,2 up to ordering. All nine give 3,3,3. These attain both lower bounds. The [inverse theorem](proof/Trade.lean#L71) and a [separate decision-tree solver](evidence/inverse.json) agree: of 512 subsets one has optimum six, nine have optimum seven, and 502 are infeasible.

## 7 · Boundary

The inverse recursion is exact at every finite depth, not a constant-size formula for all games. The nonrecursive test for every budget with one lie requires within-label injectivity. The more general triple condition resolves the penultimate depth and the worst endpoint, not every shorter depth for arbitrary $b$. These are worst-case guarantees in a chosen observation model. No empirical transfer to an agent, biological observer, physical interlock or self-improving system has been established. The scope and novelty judgments are in [REDUCTIONS.md](REDUCTIONS.md).
