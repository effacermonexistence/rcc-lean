# Question 1 · Effective selection at the original preamble size

**Answer: yes, with the same $K$.** A forward integer allocation has an unused address at arbitrarily late levels. One such address **per prefix** is enough to repair every remaining boundary crossing in a suitably chosen finite block. This works even when the sum of the usual rounding bounds diverges.

This is an additional hand proof for the [v1.8.0 open problem](https://github.com/effacermonexistence/rcc-lean/blob/573500af82302f4cf9cb842994eca4438d4d2f4d/sustainable/STATUS.md#L31), not a claim that the release already proved it. The [executable check](checks/selector.py) implements both directions of the new code. Finite checks and any separately verified component lemmas are distinct from a machine-checked end-to-end effectiveness theorem.

## 1. Exact quantifiers

Put $P_i=3^{\lfloor i\log_3 2\rfloor}$, $b_i=P_{i+1}/P_i$, and $[m]=\{0,\ldots,m-1\}$. A path has digits $x_i\in[b_i]$; digit $i$ is due at stage $i+1$. Take a total computable, nondecreasing whole-bit calendar $d$ with $d_0=0$, and a positive integer $K$. The preamble lies in $[K]$; packet $i$ lies in $[r_i]$, $r_i=2^{d_{i+1}-d_i}$. Empty packets are permitted, as is negative $d_i-i$. The receiver has no other path information. The sender can query digits in advance.

**Theorem.** For each such $(d,K)$, the following are equivalent:

1. An unrestricted all-path, exact, irrevocable code exists.
2. The forward recursion
   $$
   U_0=K,\qquad r_i U_i=b_i U_{i+1}+e_i,\qquad 0\le e_i<b_i
   $$
   has $U_i>0$ for every $i$.
3. There is a **computable pair** $E,D$ with $D(E(x))=x$ for every path. The decoder's first $n$ digits use only the preamble and the first $n$ packets. The encoder's transcript through $n$ uses only the first $L(n)$ source digits for a total computable $L$ independent of the path, including $n=0$.

The construction of (3) from (2) is uniform given a program for $d$ and the integer $K$, on the promise of feasibility. It needs no limit, tail modulus, sum, extra slack parameter or oracle deciding future feasibility. Thus if *some* finite preamble works, the least working preamble size is the same with or without computability. **Finding** a working $K$ from the calendar index is a different problem (§6). We synthesize the pair; we do not compute a section for an arbitrary decoder chosen in advance (§5).

For (1) ⇒ (2), take the minimum $f_i$ over all length-$i$ source prefixes of the number of distinct transcripts through $i$ realized by their continuations. Then $1\le f_0\le K$. The children of a minimizing prefix require disjoint transcripts, hence $b_i f_{i+1}\le r_i f_i$ and $f_i\le U_i$ by induction. This is the counting direction of the [released packet law](https://github.com/effacermonexistence/rcc-lean/blob/573500af82302f4cf9cb842994eca4438d4d2f4d/sustainable/lean/VPulse.lean). The implication (3) ⇒ (1) is immediate. The rest of the proof establishes (2) ⇒ (3).

## 2. Finding an effective block

Write $T(a,i)=P_i/P_a$ and $W(a,i)=2^{d_i-d_a}$. Multiplication of the forward inequalities yields
$$
T(a,i) U_i \le W(a,i) U_a. \tag{1}
$$
At a checkpoint $a$, the incoming label is in $[U_a]$. Compute

- $s\ge a$ least with $T(a,s)\ge U_a$;
- $h\ge s$ least with $e_h>0$;
- $b\ge h+1$ least with $T(h+1,b)\ge U_{h+1}$.

Both product searches terminate since every tail has unbounded branching. If all steps from $s$ onward were exact, then $T(s,i)U_i=W(s,i)U_s$ for every $i$. The product is a power of three, so coprimality with the wire's power of two would give $T(s,i)\mid U_s$ for every $i$, impossible. This proves termination of the middle search without predicting a density of losses. Even before that first loss, $T(s,h)\mid U_s$.

In particular $b>a$, and (1) gives the two distinct bounds
$$
U_h\le W(a,h),\qquad U_b\le W(h+1,b). \tag{2}
$$
The first limits the number of bad words sharing a prefix; the second pays for the entire relocation. No sign or regularity condition on surplus entered either calculation. All tests can use integers: update $P_i$ by multiplying by three exactly when $3P_i\le 2^{i+1}$.

## 3. Repairing one finite block without enlarging $K$

**Canonical layout.** At level $i$ the available wire addresses are the integers in $[U_a W(a,i)]$, with the incoming label as the most significant component. A length-$(i-a)$ source suffix $w$ has a canonical interval of $U_i$ addresses starting at $A_i(w)$, where
$$
A_a(\varnothing)=0,\qquad A_{i+1}(wx)=r_i A_i(w)+x U_{i+1}.
$$
All intervals below are half-open. Extending an address by one packet multiplies it by $r_i$ and adds the packet. Thus the children fit disjointly inside the expanded parent with **exactly $e_i$ tail addresses left unused there**. Induction gives disjointness at every level and containment in the expanded interval of every ancestor.

**Which words are bad?** A terminal word $w$ has $U_b$ copies. Mark it bad if its canonical interval contains addresses with different incoming labels, that is, if
$$
\left\lfloor A_b(w)/W(a,b)\right\rfloor
\ne
\left\lfloor (A_b(w)+U_b-1)/W(a,b)\right\rfloor .
$$
Equivalently some multiple of $W(a,b)$ lies **strictly inside** the interval. Touching an endpoint is not enough.

**At most one bad descendant per $h$-prefix.** Fix an $h$-prefix $v$ relative to $a$. All its terminal descendants lie inside
$$
[A_h(v)W(h,b),\ (A_h(v)+U_h)W(h,b)).
$$
By (2) this interval has length at most $W(a,h)W(h,b)=W(a,b)$. It contains at most one incoming-label boundary in its strict interior. Disjoint terminal intervals cannot both contain that boundary strictly. This is a local statement, not a claim of one bad word in the entire block.

**Relocation.** Leave good words unchanged. For the unique bad descendant of $v$, if any, abandon its entire original interval and take the first $U_b$ descendants of
$$
J_v=r_h A_h(v)+ b_h U_{h+1}.
$$
This is the first unused address at level $h+1$ for $v$, since $e_h>0$. Its terminal descendants start at $J_v W(h+1,b)$, and (2) says that all $U_b$ copies fit. They have a common incoming label because they extend the **same** level-$(h+1)$ address. The reserve was never assigned to a canonical child; reserves for different $v$ are disjoint. No shifting, cascading re-rounding or offsetting loss elsewhere is needed.

**Every intermediate deadline survives.**

- Through $h$, a relocated word still lies under its own canonical $h$-prefix, so it preserves every earlier source decision. This need not preserve its old *wire* address.
- At $h+1$ and later, that reserve belongs to just one whole terminal word. Its entering address distinguishes it from all ordinary words and every other reserve. Sharing this address among copies of that one word compromises no intervening digit.
- At $b$, the full address identifies both the terminal word and the copy number. Use the offset from its final interval start.

If $r_h=1$, the unused address was already distinguishable from the previous record; a marker is a reserved address, **not** an extra bit or change in timing. If $s=a$, the same proof applies. If $b=h+1$, then $U_b=1$ and there are no bad terminal intervals.

Let $A'_b(w)$ be the final start. For each $z\in[U_b]$ the encoding of $(w,z)$ is the incoming label and block address obtained by quotient and remainder of $A'_b(w)+z$ by $W(a,b)$. **The quotient $C_{a,b}(w)$ is independent of $z$.**

## 4. Gluing, decoding and complexity

Iterate these cuts forever from zero. For adjacent blocks $[a,b]$, $[b,c]$ with words $w,w'$, use incoming label $C_{a,b}(w)$ and terminal copy $z=C_{b,c}(w')$. Send the remainder for $(w,z)$ in the stipulated packet sizes, preserving leading zeros. Only the very first incoming label is sent as a preamble. Every subsequent label is the copy number recovered by the preceding block. There is no terminal horizon and no chain of choices beyond the next block.

For the preamble take $L(0)$ equal to the first cut after zero. For $a<n\le b$ take $L(n)=c$. The searches are effective and the cuts increase, so these are total computable source-use bounds. At each deadline a computable decoder can enumerate a block table and read the unique decoded prefix on every occupied wire prefix. Extend to unused sequences by preserving the digits already output and emitting zero from first local rejection onward. This gives a total prefix decoder without changing any valid output.

**No exponential table is necessary.** On ordinary addresses the receiver divides the current slot times $r_i$ plus the incoming packet by $U_{i+1}$ to get digit and next slot. If the marker $J_v$ is reached, the unique candidate crossing is at the first multiple of $W(a,h)$ strictly above $A_h(v)$. Decode that hypothetical canonical address with zero extensions through $b$, checking containment and a strictly positive terminal offset. This computes the one relocated suffix, not a guess about future received packets. Actual subsequent packets encode only the terminal offset. The executable implements this online alternative.

**Near-critical bound.** For fixed $K$, $d_n=n+O(\log(n+2))$ implies $U_n\le K2^{d_n}/P_n=\operatorname{poly}(n+2)$. The three searches satisfy
$$
T(a,s)\le3U_a,\quad T(s,h)\le U_s,\quad T(h+1,b)\le3U_{h+1}.
$$
As $T(i,j)>2^{j-i}/3$, the three successive gaps are logarithmic in their respective starting indices. Thus $b-a=O(\log(a+2))$, and likewise for the next block. Even enumeration is polynomial in the stage index, since $T(a,b)\le27U_a U_s U_{h+1}$. Integer arithmetic and recomputation from zero take polynomial time and space if computing $d_n$ does. This is a stage-index complexity statement, not a per-packet physical latency guarantee.

**Relation to the accompanying formalization.** The [cut conditions](lean/Cuts.lean) require $a\le h<b$, $e_h>0$, and (2); the more conservative bounds there also give finite cuts. The logarithmic estimate here concerns the tighter search of §2 implemented in Python. The [address calculations](lean/Block.lean) can use absolute origins: on each fixed incoming source prefix,
$$
A^{\rm global}_i = A^{\rm global}_a W(a,i) + A_i^{\rm local}.
$$
This follows by induction from the recursion. At $b$ the translation is a multiple of $W(a,b)$; boundary detection is unchanged, the reserve translates by the same amount, and subtracting the incoming origin from the quotient recovers the local label.

**Extension by hand.** The same proof works for computable full level-homogeneous positive finite fanouts (with $P_i$ now the cumulative fanout product) whenever the odd part of the tail product is unbounded: that odd part would have to divide $U_s$ along an exact tail. For general computable fanouts there is also a nonuniform dichotomy on the binary wire. In the remaining case choose a finite $A$ after the last non-power-of-two fanout, taking $A$ after all nontrivial branching if there are only finitely many branching levels. The finite canonical layout through $A$ can carry $\ell=\lfloor\log_2 U_A\rfloor$ prepaid tail bits as its terminal copy index. All later digits have fixed integer bit lengths, and (1) gives $\log_2 T(A,i)\le\ell+d_i-d_A$ by integrality. If there are infinitely many binary tail bits, each finite prefix of them can be located by search. Prepay the first $\ell$ bits, then send the rest in order. In the eventually unary case chosen above, all tail bits can simply be zero. This extension does not supply a uniform test for the last exceptional fanout. No such test is needed for the prescribed RCC tree.

## 5. Adversarial check: even the obvious contiguous decoder can fail

Does the usual forward-slot decoder already admit computable selection, making relocation unnecessary? **No, not in general.** Here is a counterexample within the prescribed tree. Start at $K=2$. On unary levels take $r_i=1$; suppress them in the following argument. At each ternary step choose the least $k\in\{3,\ldots,8\}$ with $rU\equiv4\pmod9$, where $r=2^k$ and $U$ is the current width. Such a choice exists since powers of two cycle through all six units modulo nine, and $U'=(rU-1)/3\equiv1\pmod3$. Then $e=1$, all capacities are positive, and the calendar is computable. Use the canonical interval allocation without relocation. This is a computable onto decoder: each path has compatible records by finite branching. Complete invalid streams with zeros.

The boundary between preamble values starts at interior offset $\delta=1$ in the root interval. If $0<\delta<U$, then $0<r\delta<3U'$. Equality $r\delta=jU'$ with $j=1,2$ would imply $r\mid j$, impossible. Thus a unique child contains the boundary strictly inside at offset $r\delta\bmod U'$. This yields nested mixed prefixes of arbitrary depth.

From each such prefix both preamble values can be **forced**, not just reached. Measure descendant intervals in units of the current wire cells. After $t$ ternary steps every descendant has width at most $U/3^t$. The all-left descendant retains left endpoint zero, while the all-right descendant's right endpoint retreats by at most $\sum_{j\ge1}8^{-j}=1/7$, since one cell per step is lost on this branch. As both distances to the original boundary are at least one, sufficiently long extreme continuations yield finite cylinders wholly on opposite sides. Append infinitely many nonzero ternary digits to each so a malformed record completed by zeros cannot produce either path. Any section's first output must separate these two paths despite their arbitrarily long common prefix. At the limiting mixed path this contradicts continuity. The repaired layout avoids this obstruction; it is not a generic inversion algorithm.

## 6. Where effectivity still stops

A uniform constructor **at supplied feasible $K$** does not compute $K$ from $d$. A direct reduction for irregular clocks avoids the older weighted lower bound. Start with $d_n=2n$. If a given machine first halts at step $s\ge1$, hold $d=2s$ until $4s$, then deliver four bits per stage to catch up by $7s$, and resume the original schedule. This is uniformly total, with increments in $\{0,2,4\}$. Some finite $K$ always works by prepaying the finite exceptional prefix; but at $4s$ necessity gives $K\ge P_{4s}/2^{2s}>4^s/3$. A returned working seed would bound the possible halting time. Even deciding whether a specified $K$ works is impossible on this promise: use $K=1$.

More precisely, on the promise of total computable calendars, existence of some finite $K$ has the $\Sigma^0_2$ form and is hard for that class by reductions producing only such calendars. The upper test is “there exists $K$ with no finite witnessed zero,” using bounded simulation for witnesses. For hardness take any predicate $\exists m\,\forall t\,R(x,m,t)$ with decidable $R$. At stage $s$, compute the least $m\le s$ satisfying $R(x,m,t)$ for **every** $0\le t\le s$, or $s+1$ if none. This sequence is nondecreasing, bounded exactly on positive instances. Whenever it rises outside an active drought/recovery interval, start the above drought at $s$, ignoring triggers through $7s$; begin testing rises at $s=1$. Unbounded growth produces infinitely many disjoint droughts, defeating every fixed $K$; bounded growth leaves only finitely many, hence a feasible calendar. This does not classify the extra requirement that an arbitrary program itself be total.

The selector presupposes the actual path interface. A noncomputable permutation between an observer's view and required paths can still defeat effective source recovery. Future digits and the calendar program are available to the constructor; no causal sender, constant preview, bounded persistent memory, running-time bound on arbitrary $d$, or solution for adaptively chosen schedules follows.

## 7. Stress instance and reproducible checks

Use the first ten packet sizes $(0,2,1,2,0,0,2,1,0,0)$. Thereafter set $t_0=10$, and take $t_{j+1}$ to be the first later $i$ with $P_i/2^i<P_{t_j}/2^{t_j}$. Such cuts exist by the irrational rotation argument in [ADVERSARY §1.1](https://github.com/effacermonexistence/rcc-lean/blob/573500af82302f4cf9cb842994eca4438d4d2f4d/sustainable/ADVERSARY.md). On each tail block $(t_j,t_{j+1}]$, put $d_i=t_{j+1}-2$. A burst carries the whole suffix since $T(t_j,t_{j+1})<2^{t_{j+1}-t_j}$. At the tenth stage $U_{10}(3)=0$, $U_{10}(4)=1$, so $K=4$ is minimal forever. Yet $P_{t_j}2^{-d_{t_j}}>4/3$ at every cut.

The first constructed block has $(a,s,h,b)=(0,4,4,8)$, $U_h=13$, $r_h=1$, $e_h=1$, $U_b=3$. Two distinct prefixes need repairs: $[511,514)\mapsto[520,523)$ and $[767,770)\mapsto[840,843)$. The old addresses straddle multiples of 256. The replacements fit without even one extra bit at the marker.

Run `python3 -B checks/selector.py` in this audit directory. Observed with Python 3.9.6:

| Test | Finite result |
|---|---|
| Completed first blocks of length 1–8, $K=1,\dots,5$, increments 0–2 and at most 8 total bits | 3,508 blocks; 1,415,691 suffix/copy pairs. Independent prefix dictionaries checked every deadline; 384 suffixes moved in 185 blocks. |
| Drought/burst stress above | All 1,024 first-block wire addresses and every prefix checked; 729 accepted. All 243 first words linked to examples realizing each of the three possible next labels. |
| Path consistency at all tested truncations | Five deterministic paths per calendar; regular and paired through 80 (source lengths 115 and 127); divergent stress through 24 (source length 25,782). These are construction bounds, not minima. |
| Unrepaired allocation in §5 | All 64 tested nested mixed prefixes admit opposite forced flags; maximum extra ternary depth in those tests: 6. |

The finite sweep checks completed blocks only, not viability of all infinite continuations. The large source bound is a useful warning against equating computability with a viable latency budget.

## 8. Audit of the original argument and attempted reductions

The [released checkpoint proof, §2](https://github.com/effacermonexistence/rcc-lean/blob/573500af82302f4cf9cb842994eca4438d4d2f4d/sustainable/EFFECTIVE.md) survives the following objections. A grid alignment can move the cursor to the final endpoint but not past it from a nonoverflowing state; moving to an incoming boundary preserves every earlier grid requirement. Up to first attempted overflow, each boundary bump wastes less than one terminal group and crosses a distinct incoming boundary. The floor charge is strictly less than the excluded endpoint weight. Choosing the next incoming label from the next word, rather than the next terminal label, ends the regress. I found no missing modulus in that sufficient construction. Its limitation is **charging upper bounds for losses** that need not actually occur. In the new argument no summability is needed; even $K\ge\sum_{i\ge1}P_i2^{-d_i}$ already implies positive flow by telescoping when that sum is finite, and actual flow can survive far below that bound.

The closest sources inspected do not directly supply the implication of §1:

- [Barmpalias–Lewis-Pye, Definitions 2.7–2.8 and Theorem 2.9](https://arxiv.org/pdf/1710.02092#page=13) give an effective growing allocation of **sets** under a total request-weight hypothesis. Even collapsing equal wire lengths does not rescue that direct reduction on §7: the retained endpoints alone have divergent weight. [Shen, p. 5](https://arxiv.org/pdf/2304.04852#page=5) explicitly separates compactness of the infinite branch choice from effective selection.
- [Lim–Ziegler, Definition 32 and Theorem 34](https://arxiv.org/pdf/2002.04005#page=35) obtain continuous selection for compact ultrametric multifunctions satisfying a quantitative continuity condition. Surjectivity alone does not give that premise (§5), nor is a continuous section automatically a uniform algorithm from the calendar. [Kawamura et al., Remark 7](https://arxiv.org/pdf/1809.08695#page=6) allow a multiplicative change in the modulus; this can change feasibility at the prescribed deadlines.
- [Nairne, Theorem 5](https://arxiv.org/pdf/2204.03983#page=9) is a rough-isometric embedding obstruction with extra branching hypotheses. The resemblance of its integer iteration to a finite cost calculation does not yield a compatible effective transmitter.

The distinguishing step here is a **local spare subtree per mixed prefix**, together with an exact fixed-$K$ bound and a computable one-block dependency. This is an audit extension relative to the frozen release, not a claim of first discovery, exhaustive prior-art coverage or independent human review.

## 9. Joint resource bound from the same construction

This additional hand corollary concerns the [time-indexed state model](https://github.com/effacermonexistence/rcc-lean/blob/573500af82302f4cf9cb842994eca4438d4d2f4d/sustainable/lean/VInterface.lean). A decoder has a deterministic transition from state and packet to digit and next state, with the stage and public schedule free. Its initial state is a function of the preamble. There is no free access to prior packets in the new decoder.

**Claim.** Suppose some exact anticipatory code uses preamble size $K$ and at most $M\ge1$ decoder states. Then with the **same preamble budget** there is a computable exact code with at most $M^2$ states and uniform preview at most $2\lceil\log_2(81M^3)\rceil$ stages. The sufficient hypothesis is just positivity of the capped recursion
$$
f_0=\min(K,M),\qquad f_{i+1}=\min\{M,\lfloor r_i f_i/b_i\rfloor\}.
$$
Indeed, for the given decoder minimize the number of reachable states over source prefixes at each level as in §1. A current state and a new packet determine the child digit and next state, so the same counting inequality holds. These minima start at most $f_0$, stay at most $M$, and by induction are bounded above by $f_i$. This proves the sufficient hypothesis from the original code without requiring access to it.

Run §§2–4 with $f$ instead of $U$. Loss $r_i f_i-b_i f_{i+1}$ may now exceed a Euclidean remainder, but every argument uses only nonnegativity, an eventual positive loss and exactness on intervening zero-loss runs. Thus $T(a,b)\le27M^3$ and $2^{b-a}<81M^3$. Two consecutive blocks suffice for the stated preview.

**Bound on the decoder, not just on transcripts within a prefix.** At each stage the position relative to the public cuts is known. Only reachable states must implement the specified transitions; define all other transitions arbitrarily within the same alphabet.

1. Through level $h$, store the canonical slot $q\in[f_i]$ and one number $\delta_i\in\{1,\ldots,f_i\}$. This number is the offset from $A_i$ to the first strictly interior multiple of $W(a,i)$; use $f_i$ as sentinel if none exists. At $a$ it is always 1. This costs at most $M^2$ states, with no dependence on the past source word. The offsets of **all** such boundaries are the values $\delta_i+jW(a,i)<f_i$, $j\ge0$. At an ordinary transition the decoded digit $x$ is known by division. Replace each boundary offset $v$ by $r_i v-x f_{i+1}$, keeping only those strictly between zero and $f_{i+1}$. The smallest survivor, or the sentinel, is the new number. This works because an interior boundary of a child is strictly inside the expanded parent.
2. At step $h$ the local marker is recognized by $r_h q+\text{packet}=b_h f_{h+1}$. In a valid transmission there is then one interior boundary with offset $1\le\delta_h<f_h$. From this offset alone, the receiver can recover the exceptional continuation: run the ordinary inverse from hypothetical slot $\delta_h$ at level $h$ with zero packets to $b$. This is precisely the terminal boundary strictly inside the bad interval. Output the first recovered digit and retain $\delta_h$; the remaining forced digits are functions of that offset and public time. There is no need to remember the prefix, its origin, or the chosen suffix separately.
3. After the marker step and before $b$, an ordinary path needs only a slot in $[f_i]$. A redirected path needs the pair consisting of $\delta_h$ and the partial terminal offset. The latter is $\lfloor z/W(i,b)\rfloor\in[f_b]$ for eventual $z\in[f_b]$; initialize it at zero and append packets in order. These disjoint modes use at most $M+(M-1)M=M^2$ states altogether. At $b$ both modes yield $z$ and reset the boundary offset to 1 for the next block. When $b=h+1$ no marker is needed.

**Consequence in the other direction.** If an exact code with preamble budget $K$ and uniform preview $L$ is given instead, the possible transcripts through $i$ over a fixed source prefix number at most $T(i,i+L)\le3\cdot2^L$. The same minimizing-prefix argument gives a positive capped flow with $M=3\cdot2^L$. The construction then gives $O(4^L)$ states with $O(L+1)$ preview, at the same $K$. This is a tradeoff bound, **not** an algorithm for the exact joint minimum at a prescribed unchanged preview. The executable in §7 tests the uncapped selector, not this compressed state implementation.
