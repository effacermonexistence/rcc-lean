# Infinite selectors: reductions, separations and the price of losing homogeneity

**Scope.** This audit addresses §§7–8 of the brief. The release reference is [EFFECTIVE §2](https://github.com/effacermonexistence/rcc-lean/blob/573500af82302f4cf9cb842994eca4438d4d2f4d/sustainable/EFFECTIVE.md). The separate same-budget argument in the pre-existing local audit `RCC-Adversarial-v1.0-v1.8/SELECTOR.md` was examined *after* independent investigation of the basic selection question and the binary obstruction below. It is not a published antecedent or part of the frozen release. The direct-address comparison now incorporates inspection of the retrieved Selector.lean and RCC-Independent-Audit.ko.md; it is not the separate compiler audit. The parity illustration below also appears in the retrieved report and is not claimed as a new counterexample. Statements proved below are hand mathematics unless explicitly distinguished.

Write $[m]=\{0,\dots,m-1\}$. A source path is given as a digit oracle; the algorithm need only halt on valid paths. At depth $i$ the wire has the preamble in $[K]$ and exactly $d_i$ bits, with $d_0=0$, and $d$ nondecreasing and computable. A decoder fixes the entire source prefix of length $i$ from that record. Source anticipation is allowed; the earlier packets on a path must be the actual prefixes of the later record. A computable encoder is one algorithm for all paths, not a separate choice of a computable transmission for each computable path. By a computable pruned tree here I mean a finitely branching rooted tree with effective finite child lists and every vertex extendible. Use depth 1 for the first digit.

## 1. What the literature does and does not give

### 1.1 Hierarchical requests and oracle use

Assign a request of length $d_i$ to every source vertex at depth $i$. If necessary, coalesce equal-length stages into the final level of the plateau, decoding all intervening digits together. In the finite-weight case the plateaux are finite. For $K=1$ and $S=\sum_{i\ge1}P_i2^{-d_i}\le1$ this is exactly the weight budget for [Barmpalias–Lewis-Pye, Defs. 2.6–2.8 and Theorem 2.9](https://arxiv.org/pdf/1710.02092#page=13). For $K=2^q$ add $q$ to all lengths, interpreting the first $q$ bits as the initial label. Padding a non-power-of-two $K$ upward does **not** preserve that exact budget. An arbitrary integer capacity can instead be modelled by $K$ root unit bins in the allocation proof: the root starts with $K$ unit cells and the ordinary binary free list below unit size. If a positive dyadic request cannot be met, no unsplit unit remains and the total smaller free cells have mass strictly below that request. This is a proof adaptation.

The effective object supplied by the layered theorem is a **growing family of sets of codes**. Along an infinite branch the compatible infinite records exist by compactness. [Shen, §4, p. 5](https://arxiv.org/pdf/2304.04852#page=5) distinguishes exactly this final choice from the effective allocation. This is a limitation of that argument, **not** a universal nonexistence claim. In particular, a fixed deadline for reading code bits does not bound the search time for discovering allocation membership on unused words. The distinction between $\exists D\,\forall x\,\exists y$ and $\exists D,E\,\forall x$ with both computable is material; §3 below separates them even with a computable total decoder and a continuous section available.

The [optimal random-oracle theorem](https://arxiv.org/pdf/1606.07910#page=1) and [Levin approach, discussion of use](https://arxiv.org/pdf/2111.00516#page=8) constrain recovery from an oracle. They do not exhibit a computable uniform producer of Martin-Löf random codes; a computable source under a computable transformation would be computable, immediately precluding that target. Relaxing randomness changes that obstacle but supplies no new choice algorithm. Also, a divergent sum of retained request weights lies outside the direct layered reduction.

**Forward search, 2026-12-29 UTC.** I queried the OpenAlex records and incoming-citation lists for [Shen W4365441059](https://api.openalex.org/works?filter=cites:W4365441059&per_page=100), [Compression W2763708930](https://api.openalex.org/works?filter=cites:W2763708930&per_page=100), and [Optimal redundancy W2461598505](https://api.openalex.org/works?filter=cites:W2461598505&per_page=100), returning respectively 0, 8 and 15 indexed citing records. The OpenAlex update fields for the base records were Dec 8, Dec 23 and Dec 23. These are index counts, including potential duplicate versions, not proof of the absence of successors. A Semantic Scholar API cross-check returned HTTP 429. Complementary web and arXiv full-text searches covered the exact title/identifier, layered/hierarchical Kraft, bounded oracle use, quantitative Cantor representations, effective right inverses and local radix conversion. I screened titles/records, then checked primary sources for the strongest leads, not every article's full text. In particular:

* [Nandakumar, Akhil & Tiwari, May 2026 preprint](https://arxiv.org/pdf/2605.21546#page=1) studies resource-bounded recovery from polynomial-time random sequences with $n+o(n)$ use, not an arbitrary exact schedule and computable reverse transform.
* [Barmpalias & Liu, October 2026 preprint](https://arxiv.org/pdf/2610.39174#page=2) addresses bounded descriptions of equal-length prefixes relative to a Martin-Löf random sequence. Such a list need not identify the required answer. The coding quantifier and source restrictions differ from the present deadline problem.
* [Franz, Antonenko & Soletskyi](https://arxiv.org/abs/1908.03781) describe incremental feature decomposition of strings; “incremental” alone is not prefix consistency under a prescribed calendar.

### 1.2 General selection machinery

* [Hoyrup, Rojas, Selivanov & Stull, proof of Lemma 3.2](https://members.loria.fr/MHoyrup/cqp.pdf#page=5) constructs a computable right inverse of a computable effectively open surjection in its Baire-space setting. The relevant step adapts immediately: if for every wire cylinder $[w]$ the statement $x\in D([w])$ is semidecidable uniformly in $w,x$, search among the finitely many next packets for a viable extension, and repeat. Effective openness gives precisely the needed positive information. Finite-level reachability gives, instead, tests for eventual **failure** of extension. Surjectivity does not imply the hypothesis.
* [Escardó, Theorem 4.1](https://martinescardo.github.io/papers/journal-equations.pdf#page=4) gives computable inversion for a unique solution on an exhaustible domain. In this setting one can eliminate candidate prefixes whose continuations fail a finite test. If exactly one infinite name exists, all incorrect prefixes are eventually eliminated. A layered allocation need not supply that uniqueness property.
* [Lim–Ziegler, Definition 32 and Theorem 34](https://arxiv.org/pdf/2002.04005#page=35) gives quantitative **continuous** selection for compact ultrametric multifunctions with the stipulated continuity hypothesis. That property is not given merely by a computable surjection in the other direction. Nor is a continuous section alone the requested algorithm.
* [Balka–Keleti, Proposition 4.1 and Lemmas 7.4–7.5](https://arxiv.org/pdf/2308.02639#page=15) supply useful geometric surjection and covering-number machinery. On finite source/record boundaries, splitting a target into separated children adds their demands; splitting the wire into $r$ interchangeable packet cylinders rounds the demand divided by $r$ upward. This is the usual backward recursion. It neither demands nor provides a uniform encoder through infinitely many such partitions. [Nairne, Theorem 5](https://arxiv.org/pdf/2204.03983#page=9) is an obstruction for rough-isometric embeddings under extra hypotheses, not a constructive section of a one-sided deadline map.

For a small, direct obstruction to the general-inversion shortcut, let a binary decoder read a preamble bit $b$ and copy binary input until the first 1. If its position has parity $b$, copy the rest; otherwise replace that 1 and everything following by zeros. This is total, computable, onto, and uses one wire bit per digit. Every output with a first 1 forces the corresponding preamble. Alternating parities at first-1 positions tending to infinity prevent any continuous section at the all-zero output. In contrast, simply copying the input with a fixed preamble gives a new decoder/encoder pair. A problem of synthesizing **both** maps is not inversion of every fixed decoder.

### 1.3 A closer coding antecedent: local carries

[Dodis, Pătraşcu & Thorup, *Changing Base without Losing Space*, Lemma 4 and §4.1](https://cs.nyu.edu/~dodis/ps/prefix.pdf#page=11) already exploit a spill depending on one block alone, recoverable from an adjacent block's storage. This is a substantive antecedent, not merely similar terminology.

Here is a direct specialization of their quotient-remainder proof, not a claim that their optimized lemma lets one prescribe all parameters. For $x\in[T]$, $z\in[v]$, and $R=2^M$ with $1\le v\le R$, put $c=\lfloor R/v\rfloor$. If $T\le u c$, use
$$s=\lfloor x/c\rfloor,\qquad m=(x\bmod c)v+z.$$
Then $s\in[u]$ is independent of $z$, $m\in[R]$, $z=m\bmod v$ and $x=sc+\lfloor m/v\rfloor$. Thus one may set $z$ to the *next* block's $s$ without an infinite regress. Even the direct-address budget $v=\lfloor u(R+1)/(T+u)\rfloor>0$ with $T\ge u$ and no internal tax implies this capacity: $Tv\le u(R-v+1)\le uv\lfloor R/v\rfloor$. This accounts for the block-link principle **when only block endpoints matter**.

It does not force intermediate deadlines. For $u=v=1$, $T=9$, $R=16$, two ternary digits with two bits due per digit, ranks 2 and 3 have different first trits but their four-bit values start with the same two bits. This is a failure of the direct specialization, not an impossibility for the calendar. The extra work is to place boundaries, account for their cost, and keep the fixed budget through infinitely many blocks. In the brief's direct-address formula, $w=R-v+1$ is the count of admissible starts for a $v$-run inside one packet range. Parent labels are determined by those starts. Distinct source ranks with equal parent must still have enough separation at every first-difference grid. The no-regress trick alone is not a defensible first-discovery claim.

## 2. Sufficient reserve, and the independent same-$K$ test

On the full prescribed tree set $P_i=3^{\lfloor i\log_3 2\rfloor}$, $b_i=P_{i+1}/P_i$, $r_i=2^{d_{i+1}-d_i}$ and $p_i=P_i2^{-d_i}$. Set
$$U_0=K,\qquad r_iU_i=b_i U_{i+1}+e_i,\quad 0\le e_i<b_i.$$
An all-path exact code forces positivity: at each level minimize the count of reachable past records over source prefixes. The children of a minimizing prefix each need at least the next minimum, on disjoint extensions. These minima are bounded above by $U_i$. Conversely, the following check of the pre-existing local audit yields the effective direction:

1. From cut $a$, write $T(a,i)=P_i/P_a$, $W(a,i)=2^{d_i-d_a}$. Then $T(a,i)U_i\le W(a,i)U_a$. Find $s\ge a$ with $T(a,s)\ge U_a$, some $h\ge s$ with $e_h>0$, then $b>h$ with $T(h+1,b)\ge U_{h+1}$. Exactness forever after $s$ would force arbitrarily large powers of three to divide $U_s$, since $W$ is dyadic. All searches terminate from the promise of positivity. In particular $U_h\le W(a,h)$ and $U_b\le W(h+1,b)$.
2. Give each suffix the canonical interval of width $U_i$: start at zero, extend the start $A$ to $r_i A+x_{i+1} U_{i+1}$. There are $e_i$ unused addresses at the right end of each expanded parent. A fixed $h$-prefix's entire expanded interval at $b$ has length at most $W(a,b)$, so contains at most one **strictly interior** multiple of $W(a,b)$. Disjoint terminal intervals therefore have at most one straddler *per that prefix*.
3. Relocate only that terminal word, all $U_b$ copies together, under the first unused $h+1$ address of the same $h$-prefix. The second width bound pays for it. This preserves earlier digits; from $h+1$ the spare identifies the entire word. Distinct spares are disjoint, and no canonical word uses them. An empty packet from depth $h$ to $h+1$ does not matter: the spare can be distinguished by the previous record. Parent label is now independent of terminal copy. Feed each block the next block's parent as that copy. Enumerating finite prefix tables suffices for decoding, with a fixed continuation at first invalid input. The next cut after the current block bounds source use.
4. $U_np_n=K-\sum_{i<n}(e_i/b_i)p_{i+1}$. Therefore $K\ge S$ already suffices for positivity, even at equality. For fanouts $\{1,3\}$ the factor $e_i/b_i\le 2/3$ even gives the sufficient test $K\ge(2/3)S$ for finite $S$, using the positive omitted tail. Neither test is necessary. The test that is exact is positivity for every stage. This makes a supplied $\eta$ unnecessary **for this different construction**, not a hidden input to the release.

No effective test for feasibility is asserted. For example fix $K=1$, $d_i=2i$ until a machine first halts at $s\ge1$, hold $d=2s$ through $4s$, then increase by two each step. If no halt occurs, direct transmission works. Otherwise $P_{4s}>2^{4s}/3>2^{2s}$, so a working $K$ would have to exceed $4^s/3$; some finite $K$ always works by prepaying the finite prefix. Deciding feasibility at 1, or computing any sufficient bound from the calendar alone on this promise, would decide halting.

A particularly simple divergent-$S$ example uses record minima of $P_i/2^i$. Starting with $t_0=0$, choose $t_{j+1}$ the first later strict minimum. These exist by density of irrational rotation. Put $d_i=t_{j+1}$ on $(t_j,t_{j+1}]$. A whole intervening word fits in the first packet because $P_{t_{j+1}}/P_{t_j}<2^{t_{j+1}-t_j}$. Yet each retained endpoint has $p_i>1/3$. This is a direct witness against using summability as the necessary condition on irregular clocks.

## 3. Dropping homogeneity: constructive and negative results

For a pruned subtree let $Q_i$ be its **actual** level count, $S_T=\sum_{i\ge1} Q_i2^{-d_i}$. Restricting any effective full-tree code to valid paths is trivial if its budget is available. Replacing the full-tree sum by $S_T$ is a materially stronger conjecture.

### 3.1 Positive theorem with a modulus; continuous theorem without it

On an ordered pruned tree with $S_T<K$, place a gap of length $2^{-d_i}$ between each pair of adjacent child cylinders of each parent at depth $i-1$. Total gap length is
$$G=\sum_{i\ge1}(Q_i-Q_{i-1})2^{-d_i}\le S_T.$$
Let $F(x)$ be the sum of all gaps lying lexicographically before path $x$. First disagreement at $i$ forces distance at least $2^{-d_i}$. The depth-$n$ cylinders map to compact sets whose convex hulls have total length at most the tail after $n$; indeed the hull for a cylinder comprises exactly its interior gaps in length, by the leftmost/rightmost paths. The image is compact and null; continuity follows from the uniform tail bound.

Choose a shift $c\in(0,K-G)$ so $c+F(X)$ avoids every dyadic, including integers. This is possible since countably many translates of a null set are null. Use the integer part as preamble and the fractional bits sequentially. The first $d_i$ bits with that preamble partition into half-open intervals of length $2^{-d_i}$, proving all deadlines. Each finite transcript depends continuously on the source by dyadic avoidance.

With computable finite levels, computable $d$, and a supplied convergence modulus for $S_T$, $F$ has uniform computable approximations on finite cylinders. For the shift, start with a certified closed rational interval inside $(0,K-G)$, then at step $k$ search for a positive-length closed rational subinterval of length at most $2^{-k}$ in its interior avoiding the $k$-th dyadic minus $F(X)$. Disjointness is semidecidable by enclosing $F(X)$ by all finite truncated sums thickened by their known tail bound, refining these enclosures. A suitable interval exists because the excluded compact set is nowhere dense. The nested intervals compute $c$. For each deadline increase the input depth and arithmetic precision until all cylinder enclosures avoid the corresponding finite grid; compactness gives positive separation and termination. A finite table then determines all labels and their unique decoded prefixes. Invalid records can follow a computable canonical continuation from the last valid prefix. **Without the modulus this argument is only topological.**

### 3.2 A single computable binary tree refuting the general effective claim

**Theorem.** There is a computable pruned binary tree and a computable $d$ with $S_T\le55/256$ admitting a total computable decoder and a continuous encoder at $K=1$, yet **no computable encoder for any finite $K$, even with an unrestricted decoder**. Thus a supplied $K=1,\eta=1/2$ under the actual-level mass promise does not suffice.

Let $d_0=0$, $d_i=8+\lfloor i/2\rfloor$ for $i\ge1$. Keep the all-zero spine and every offshoot $x_e=0^e1 0^\omega$, $e\ge0$. Enumerate all partial oracle programs that on input $n$ purport to output the *entire* transcript through $n$; any encoder with any hardwired finite alphabet induces one. For program $e$ take $n=e+1$. Let $t$ be the first integer at least $n$ by which the computation on $x_e$ has halted using only digit positions $\le t$; if undefined, leave the offshoot unary. Otherwise allow all binary words during depths $t+1,\dots,m$, with
$$m=2(t-\lfloor n/2\rfloor+1),\qquad L=m-t,$$
after that offshoot's prefix of length $t$, then only zeros. To decide membership at finite depth $i$ one needs only bounded simulation to time $i$ on the offshoot indicated by the first 1. The construction never removes a legal continuation; there is no oracle for a halting set in the membership test.

A total encoder at index $e$ halts on $x_e$. On every one of the $2^L$ continuations it outputs the same transcript through $n$, including its preamble. The number of extensions of that record through $m$ is only $2^{d_m-d_n}=2^{L-1}$. Exact decoding is impossible.

The skeleton contributes $\sum_{i\ge1}(1+i)2^{-d_i}=13/256$. Each active burst has terminal mass $E=2^{L-d_m}=2^{1-\lfloor n/2\rfloor}/256$. Counting its whole contribution again, rather than just its increment over the skeleton, costs at most $4E$ through $m$ (stepping back two stages halves the weight) and $3E$ thereafter (first unchanged, then pairs at half, quarter, etc.). Since $\sum_{n\ge1}2^{-\lfloor n/2\rfloor}=3$, the stated upper bound follows.

For the **total computable decoder**, the offshoot at depth $n$ is tagged by the prefix-free string $0^{\lfloor n/2\rfloor}1(n\bmod2)0^5$ of length $d_n-1$. Use all zeros on the spine. On that offshoot put its burst word, if any, immediately after the tag, then zeros. Exactly $1+d_m-d_n=L$ positions are available by $m$. Through each $i\in(t,m]$, $1+d_i-d_n\ge i-t$, since the wire gains at most one bit per stage there. The decoder tests the tag at the offshoot deadline, and bounded simulation determines whether a burst has started by each subsequent deadline. Malformed or unmatched inputs cause no ambiguity: the tags are prefix-free and absent tags leave the spine. The encoding is continuous because the tags tend to the all-zero stream and each fixed offshoot has finitely many paths. By the diagonal argument it cannot be computable. This counterexample uses no arithmetic lower bound.

### 3.3 Same negative conclusion on a pruned subtree of the actual RCC tree, $g=1$ off the root

**Input lemma.** Let $C\ge1$ be an integer such that a length-$L$ full prescribed source with exactly one bit per step needs initial alphabet $k$ satisfying $L\le Ck$. This is the linear specialization [RCC16.verifiedLinear](https://github.com/effacermonexistence/rcc-lean/blob/573500af82302f4cf9cb842994eca4438d4d2f4d/rate/math/VerifiedRate.lean) with the finite operational cost interpretation. The rest of this subsection and the negative uniformity result in §3.4 are conditional on this lemma. A single finite constant can be hardwired; no sharp value or convergence oracle is needed.

The same lower bound holds on every phase-$t$ block, because with $\alpha=\log_3 2$,
$$\lfloor(t+i)\alpha\rfloor-\lfloor t\alpha\rfloor\ge\lfloor i\alpha\rfloor.$$
Map the $k$-th ternary symbol at phase zero to the $k$-th ternary position of the shifted block, which occurs no later; pad any extra trits with zeros. Sending this shifted block would decode the phase-zero block in time, so the lower bound transfers. Conversely a finite phase-$t$ block can always be sent with $3L+1$ initial slots: place gaps as in §3.1 at the first difference depth of consecutive terminal words, start the first at 0, and note that total length is at most $\sum_{j=1}^L(P_{t+j}/P_t)2^{-j}<3L$. No shift is needed for rational terminal labels; use half-open cells with trailing zeros.

Take $d_i=i+1$ for $i\ge1$. Choose $q=\lceil\log_2(3C+4)\rceil$ and increasing ternary depths $n_e\ge e+q+10$ (i.e. $P_{n_e}/P_{n_e-1}=3$). Keep the spine and $x_e=0^{n_e-1}1 0^\omega$. Define $t$ as in §3.2, now at $n=n_e$. If found, allow **all actual host digits** during the next
$$L=C\,2^{t-n}+1$$
stages after $t$, then zeros. This again yields a computable pruned tree. A putative computable encoder through $n$ has committed to one record on all these continuations. There are at most $2^{t-n}$ extensions by $t$. Reindex those records as the initial alphabet of the shifted length-$L$ problem. This contradicts $L\le C\,2^{t-n}$.

The spine costs $1/2$, and each unary offshoot costs $2^{-n}$. Each burst costs at most $(3/2)L2^{-t}$ extra through its end, plus $(3/2)2^{-t}$ thereafter, since $P_{t+j}/P_t<3\cdot2^j$. Hence
$$S_T\le \tfrac12+\sum_e \big[1+\tfrac32(C+2)\big]2^{-n_e}<\tfrac34.$$
This still leaves $K=1,\eta=1/4$.

There is again a **computable total decoder with continuous section**. Use the prefix-free tag $0^{n-q}1$ for offshoot $n$, so that $q+t-n$ bits are left by $t$ for the initial slot. There are at least $3L+1$ such slots, by $2^q\ge3C+4$. If activation occurs, use the finite phase code above, prepaying this slot, and send its remaining bits one per stage; otherwise pad with zeros. The decoder determines activation by bounded simulation, outputs zeros after entering the offshoot until the burst, and decodes the finite block once active. Use any valid completion after the first invalid record. The tags converge to the spine code, proving continuity as before. Thus the failure is not caused merely by binary fanout or by average wire speed below one.

### 3.4 What if the homogeneous envelope itself has finite mass?

**Nonuniform positive answer at the smaller subtree budget.** Assume a computably pruned subtree of the prescribed full tree, $S_T<K$, and finite *ambient* $S=\sum_i p_i$. Choose $0<\epsilon<K-S_T$ rational. Fix one $n$ with $\sum_{i>n}p_i<\epsilon/2$ and $p_n<\epsilon/2$. Put $v=\lfloor\epsilon/p_n\rfloor$. Allocate $v$ consecutive terminal cells to every actual depth-$n$ word, inserting a gap of $2^{d_n-d_i}$ cells between consecutive words first differing at $i$. Normalized terminal mass is at most $\epsilon$, and normalized gaps at most $S_T$. Thus all deadlines are respected with $K$ labels. Each depth-$n$ word now has an initial alphabet of $v$ slots for the **whole** remaining ambient suffix; its normalized mass is $\sum_{i>n}p_i/p_n<v$. The release block construction applies on that phase with a sufficiently small positive rational margin; equivalently use §2 with $v$. Encode the required suffix preamble as the terminal offset. The finitely many constants can be hardwired. This is existence for each fixed instance, not a uniform method of finding $n$ from the indices.

**No uniform version from just the two indices, the smaller budget and its margin.** Choose fixed $n$ with $(3C+4)4^{-n}<1/6$. Given a machine, prior to its first halt at step $j$ keep the source unary and use $d_i=2i$; switch after depth $t=n+j$ if the halt occurs. On $(t,t+L]$ allow all prescribed digits and increment $d$ by one, where $L=C4^{t-n}+1$. Thereafter use only zeros and increment by two. All instances are uniformly computable. The ambient mass is finite on each instance (eventually two bits per step). The actual mass is at most
$$\tfrac13+3L4^{-t}+4^{-t}\le\tfrac13+(3C+4)4^{-n}<\tfrac12.$$
Here the post-burst tail is bounded by the endpoint weight times $\sum_{j\ge1}4^{-j}=1/3$. Thus $K=1,\eta=1/2$ are fixed valid promises. All instances admit individual effective codes.

Run a hypothetical uniform constructor's encoder through $n$ on the all-zero path and note the maximum queried digit $q'$ (0 if none). If $t\ge q'$, all paths have identical records through $n$. There are at most $4^{t-n}$ possibilities by $t$, impossible by the shifted lower bound. Therefore a halt must have $n+j<q'$. The computably obtained bound decides halting, a contradiction. This proof uses the output algorithm on exactly the given instance, **not** an assumption that it cannot inspect program indices. It disallows uniformity for the smaller actual-level reserve, not for the ambient full-tree budget.

## 4. Changing fanouts and schedules: three distinct quantifiers

**Known homogeneous data, unbounded odd branching.** The interval-relocation proof in §2 works for arbitrary computable positive integer level fanouts if the odd part of every tail product is unbounded. All formulas are unchanged; its only arithmetic requirement is that persistent exactness would force that odd part to divide a fixed positive integer. If instead only finitely many non-power-of-two fanouts occur, a nonuniform construction fixes $A$ after the last exception. Use the canonical finite code through $A$ with $U_A$ terminal copies per word. Prepay $\ell=\lfloor\log_2 U_A\rfloor$ binary tail bits via the copy. Every remaining digit has a fixed integral binary length, so the integer logarithm of $T(A,i)$ is at most $\ell+d_i-d_A$ by the product bound in §2. Send the rest in order. If infinitely many nontrivial bits occur, finite prefixes are found by search; otherwise also choose $A$ after the last nontrivial fanout. This proves instancewise existence, not uniform knowledge of the final exceptional stage.

**Uniform synthesis over arbitrary computable homogeneous fanouts is false**, even with an everywhere-known constant one-bit packet schedule. Here is a version using a single future event. Index transitions by $j=0,1,\ldots$ (from depth $j$ to $j+1$). Let $K=3$, always $r_j=2$, and $b_j=2$ except possibly at a single step when $b_j=6$. Every instance is feasible: the preamble can prepay a ternary component of the exceptional digit and all other bits travel one per step.

Given a machine, arrange that the exception occurs exactly at the first halting step $j$ if any. From the hypothesized uniform encoder, **effectively find** $n$ such that its preamble is fixed on every length-$n$ source cylinder. Dovetail simulations over all finite levels and time bounds, accepting only when every word at a tested level determines the preamble with no queries beyond it. Totality on paths, compactness, and effective finite child lists guarantee termination. If $j\ge n$, then the first $n$ levels are binary, and one preamble color contains $m>2^n/3$ words, by indivisibility. At depth $j+1$ this color alone requires
$$m\,2^{j-n}\,6>2^{j+1}$$
distinct records behind its fixed preamble, impossible. Thus $j<n$ for any halt, again deciding halting. An equivalent example uses a ternary exceptional digit with zero bits at that step, rather than a six-way digit with one bit. The distinction is pointwise existence versus uniform synthesis over a changed source class, not a counterexample to the prescribed full tree.

**Causally revealed calendar.** Even for the original tree, suppose no future schedule information is available to the encoder when issuing packet 1. Fix $d_1=1$, $K=1$. The first source digit is unary. Any total finite-query procedure at that point colors all depth-$n$ prefixes for some finite $n$ with two colors, a larger class having $m>P_n/2$ because $P_n$ is odd. Choose $N>\max(n,1)$ with $P_N/2^N>P_n/(2m)$ by density of the fractional parts of $N\log_3 2$. Set $d_i=N$ for $2\le i\le N$, and $d_i=N+2(i-N)$ thereafter. This computable schedule is feasible when known: send the $N$-prefix as an $N$-bit name by depth 2, then send digits directly. But the larger first color would have to accommodate $mP_N/P_n>2^{N-1}$ words. No uniform calendar-causal policy works for all these feasible schedules. This is distinct from **source** causality, where the elementary necessary and sufficient test is $r_i\ge b_i$ at every stage.

## 5. Validation and priority limits

* Finite arithmetic stress checked **4,020** binary parameter pairs ($1\le n\le40$, $n\le t\le120$), verifying $m>t$, burst capacity, every intermediate deadline, terminal mass, and the within-burst geometric bound. **195** pairs ($1\le n\le13$, $n\le j\le n+14$) checked the ternary/empty-packet variant of the fanout obstruction. Reproduction below. These checks do not certify a general diagonal theorem, computability, host arithmetic, or the Lean executable.
* The counting law, set-allocation theorem, computable section *under effective openness*, and no-internal-deadline spill construction have direct antecedents (N1–N2 for the indicated specializations). The modulus-assisted gap method is a synthesis of elementary embedding and effective avoidance (N3, conservative). The charged block construction's **exact deadline/no-modulus combination** is at least a nontrivial synthesis in this comparison; the independent address formula may be an alternate realization. The same-$K$ relocation argument is the stronger N4 candidate on the homogeneous source. No independent priority verification or claim of N5 follows. The subtree and changing-fanout obstructions here are hand results with standard diagonalization ingredients; I assign N3 conservatively and leave their independent priority open. Confidence in the logical distinctions is high, confidence about absence of a historical equivalent is limited.
* The obstruction against arbitrary pruned trees does **not** state that a modulus is logically necessary on each instance. Nor does a general impossibility for arbitrary surjections imply the optimal homogeneous selector. The quantifiers over source families, choice of decoder, and effective access to future calendar entries each change the conclusion.

```python
from fractions import Fraction as F
count = 0
for n in range(1,41):
    for t in range(n,121):
        m = 2*(t-n//2+1)
        L = m-t
        assert L == 1+m//2-n//2 and L > 0
        assert all(i-t <= 1+i//2-n//2 for i in range(t,m+1))
        assert 2**(L+n//2) == 2**(1+m//2)
        mass = sum(F(2**(i-t), 2**(8+i//2)) for i in range(t+1,m+1))
        assert mass <= 4*F(2, 2**(8+n//2))
        count += 1
assert count == 4020
for n in range(1,14):
    for j in range(n,n+15):
        m = 2**n//3+1
        assert m*2**(j-n)*3 > 2**j
        assert m*2**(j-n)*6 > 2**(j+1)
```

## 6. Addendum after inspection of the supplied direct-address source

### 6.1 Exact distinction between the constructions

In the supplied source, `Grid` uses a suffix cardinality and a wire suffix capacity; `cost` charges $((T-1)\mathbin{/}f+1)r$ per grid, with integer division. Because $f\mid T$, this is exactly $(T/f)r$. The actual increment of `pad` between two consecutive ranks is the **sum** of all grid capacities at levels where the two prefixes differ. The row expansion in `Box.expand` adds $(v-1)\lfloor y/w\rfloor$, nondecreasing with the rank. Hence `Box.sep` obtains separation strictly greater than the chosen grid's capacity. This is a stronger separation than is needed to rule out equality of quotient cells. In contrast, the release rounds to a grid only at first disagreement; it need not leave even one wholly vacant grid between successive words. The algorithms do not have the same addresses.

The block from [§1.3](#13-a-closer-coding-antecedent-local-carries) distinguishes the spill shortcut from deadline coding. For a direct comparison where the supplied box itself fits, take $T=9, u=1, R=32$, **three** bits by the first trit, five by the second. With one internal grid $(f,r)=(3,4)$ we have $C=12,v=2,w=31$. Plain spill packing puts ranks 2 and 3 at starts 4 and 6, sharing wire quotient 1. The supplied pad places these at 4 and 10. The release-style first-difference rounding at this fixed $v$ places them at 4 and 8. These are finite block comparisons, not claims about where the algorithms select their cuts.

For the actual code, `carry` depends on one block rank and `packet` uses the next rank only for its carry. The receiver's `decode` takes a function of *whole block packets*, not a bit oracle whose accesses are syntactically restricted. At intermediate deadlines its only dependence on the current packet is via quotient by the remaining capacity, so replacement of the hidden bits by zero preserves the answer. Implement a prefix wrapper by feeding that padded integer, real previous packets and arbitrary later values; `replay` recursively reads only earlier packets. This is a valid semantic-to-operational adaptation even though directly calling an eager supplier of complete future packets would not be an on-time implementation. `System.reserve` is a proof hypothesis. A promised computable calendar and the prescribed source make cuts computable; arbitrary function fields in a Lean structure are not automatically algorithm indices. These distinctions survive a successful kernel check.

### 6.2 Less mass suffices for a modified direct-address code

Here is a **hand derivation, not present as such in the supplied Lean file**. For any computable full level-homogeneous source with positive finite fanouts and unbounded cumulative product, put
$$S_* = \sum_{i\ge1}(P_i-P_{i-1})2^{-d_i}.$$
For the prescribed tree $S_*\le (2/3)S$. The direct-address method admits a strictly weaker **sufficient** hypothesis $S_*\le K-1/N$ using the same type of cut and the following modified padding.

On $[a,b]$ write $t_i=P_i/P_a$, $f_i=P_b/P_i$, $R_i=2^{d_b-d_i}$, $T=t_b$, $R=R_a$. Let
$$
 B(x)=\sum_{a<i<b}
 (\lfloor x/f_i\rfloor-\lfloor x/f_{i-1}\rfloor)(R_i-1),\qquad
 C_*=\sum_{a<i<b}(t_i-t_{i-1})(R_i-1).
$$
For the adjacent pair $x-1,x$, divisibility $f_i\mid x$ first holds at the first differing stage $j$ and then persists. Thus $B(x)-B(x-1)=R_j-1$ (also 0 when $j=b$). This proves monotonicity and $B(T-1)=C_*$. Use the original formula for $v$ with $C_*$ in place of $C$, and $y=xv+B(x)$. Retain $w=R+1-v$ and the same quotient and remainder transforms. Across that adjacent pair the minimum gap between actual occupied cells is at least $1+(R_j-1)=R_j$, after accounting for the farthest copy $v-1$ and the nondecreasing row expansion. If arbitrary sorted ranks have different prefixes at $i$, some intervening adjacent pair has first difference $j\le i$, giving gap at least $R_j\ge R_i$. This suffices for every deadline, including equal consecutive wire lengths. The other box range and injection arguments require only $0<v\le R$ and $Tv+C_*\le u(R+1-v)$.

The sharper accounting identity is
$$
 C_*+T-1 = A:=\sum_{a<i\le b}(t_i-t_{i-1})R_i.
$$
Indeed $R_b=1$ and $\sum(t_i-t_{i-1})=T-1$. Write $F=N\,2^{d_a}\sum_{1\le i\le a}(P_i-P_{i-1})2^{-d_i}$ and $P=NP_a,D=2^{d_a},H=NK-1$. Then $F'=FR+PA\le HDR$. From $q(Pu+F)\ge qHD+D$ one gets $A<uR$; integrality yields $C_*+T\le uR$ and hence $v\ge1$. The floor inequality gives $Tv+C_*\le u(R+1-v)$, so $Tv\le uR$ and $v\le R$ since $T\ge u$. Crucially the strict upper floor bound gives the integer improvement
$$uR\le Tv+C_*+T-1+uv=Tv+A+uv.$$
The old cut condition $q(q+1)Pu^2\le TD$ together with $Tv\le uR$ implies $q(q+1)Puv\le DR$. Therefore
$$
 PTv+F'\ge R(Pu+F)-Puv
 \ge HDR+DR/q-DR/[q(q+1)]
 = HDR+DR/(q+1).
$$
This re-establishes the induction, with the same seed and the same two-block dependence. It uses a genuine change to both the cost and the separation proof, not a re-interpretation of the checked file. As a strict witness on the prescribed ternary/unary source take $d_i=2i-1$ for $i\ge1$. The first four terms of $S$ sum to $1/2+3/8+3/32+9/128=133/128>1$. The first four terms of $S_*$ sum to $1/4+6/128=19/64$, and the remaining tail is bounded by $\sum_{i>4}2^{1-i}=1/8$. Thus $S_*\le27/64<1/2$, admitting $K=1,N=2$ under the new bound while the old sufficient test fails.

### 6.3 Equality at the sharper threshold, uniformly even without the odd-tail hypothesis

For the same general homogeneous sources and a binary wire, assume $S_*\le K$ with no explicit margin. There is a **uniform computable selector at the given $K$**, with no assumption that an odd factor recurs. The proof modifies the spare-address search of §2.

Put $w_i=(1-1/b_{i-1})p_i$ for $i\ge1$. For any chosen widths define the finite, computable slack
$$\delta_i=U_ip_i-K+\sum_{k=1}^{i}w_k.$$
It starts at zero. An ordinary greedy step gives
$$\delta_{i+1}-\delta_i=(b_i-1-e_i)p_{i+1}/b_i\ge0.$$
Nonnegative slack ensures $U_i p_i\ge K-\sum_{k\le i}w_k>0$, since every tail still branches and has positive remaining mass. Obtain $s$ as in §2. Starting from $s$, examine branching steps until one of these conditions holds:
1. $e_h>0$: keep this step as the marker.
2. $e_h=0$ but $\delta_h\ge p_{h+1}/b_h$: lower the tentative greedy $U_{h+1}$ by one. This leaves $b_h$ spare addresses and $\delta_{h+1}=\delta_h-p_{h+1}/b_h\ge0$, still ensuring positive width.

If neither ever fires, the first exact branching step past $s$ earns strictly positive slack, and $p_{i+1}\to0$ along branching steps since $w_{i+1}\ge p_{i+1}/2$ there. So the second test must eventually fire. Continue greedily to the end cut in §2 and iterate. The argument there uses only $r_iU_i\ge b_iU_{i+1}$ and one spare at the marked step, not that an artificially generated spare be a Euclidean remainder. Thus the proof works even if the marker comes from a width reduction. It uses only finite arithmetic and the promise $S_*\le K$; it does not decide that promise.

This is consistent with §4: the obstruction to uniform synthesis there has $S_*=\infty$. Conversely, §2 on the fixed ternary/unary source needs no summability at all. The two hypotheses generalize in different directions. Both improvements in §§6.2–6.3 are extensions synthesized here from the supplied constructions, not priority claims or machine-checked end-to-end theorems.

**Reproducible finite stress for modified padding.** The following exact-integer sweep checks the telescope, parent bounds, non-straddling, injection and every quotiented intermediate prefix for small positive boxes. It also checks the sample's strict comparison by rational arithmetic. It is not induction on all widths.

```python
from fractions import Fraction as F
from itertools import product, accumulate
from operator import mul
from math import prod
boxes = pairs = 0
for b in range(1,5):
    for fan in product((1,2,3), repeat=b):
        t = [1] + list(accumulate(fan,mul))
        T = t[-1]
        for bits in product((0,1,2), repeat=b):
            d = [0] + list(accumulate(bits))
            r = [2**(d[-1]-di) for di in d]
            R = r[0]
            C = sum((t[i]-t[i-1])*(r[i]-1) for i in range(1,b))
            assert C+T-1 == sum((t[i]-t[i-1])*r[i] for i in range(1,b+1))
            for u in range(1,min(T,4)+1):
                v = (u*(R+1)-C)//(T+u)
                if v <= 0: continue
                boxes += 1
                w = R+1-v
                seen = {}
                for x in range(T):
                    h = [x//(T//ti) for ti in t]
                    pad = sum((h[i]-h[i-1])*(r[i]-1) for i in range(1,b))
                    if x == T-1: assert pad == C
                    s, a = divmod(x*v+pad,w)
                    assert 0 <= s < u and a+v <= R
                    for z in range(v):
                        pairs += 1
                        cell = s*R + a + z
                        for i in range(1,b+1):
                            key = i,cell//r[i]
                            value = h[i] if i<b else (x,z)
                            assert seen.setdefault(key,value) == value
p = [1,1,3,3,9]
assert sum(F(p[i],2**(2*i-1)) for i in range(1,5)) == F(133,128)
assert sum(F(p[i]-p[i-1],2**(2*i-1)) for i in range(1,5)) == F(19,64)
print(boxes,pairs)
```

**Observed sweep output:** 16,013 boxes and 894,808 word/copy pairs; all assertions passed.
