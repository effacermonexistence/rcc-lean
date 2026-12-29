# Direct-address selector: arithmetic, interfaces and adversarial checks

**Finding.** The supplied integer proof is sound at its stated rank-stream interface. With the explicit bridges below it gives a computable on-time code for the same full source and sufficient reserve as [v1.8.0, EFFECTIVE §2](https://github.com/effacermonexistence/rcc-lean/blob/v1.8.0/sustainable/EFFECTIVE.md). This is neither an inversion theorem for an arbitrary decoder nor an algorithm for discovering the required reserve. In particular, a literal call to the Lean decoder with an oracle returning whole blocks is **not** how to implement online reception.

**Evidence.** All Lean line references here are to the supplied [original archive](original/RCC-Selector-Lean.zip), member `Selector.lean`, SHA-256 `76934555397d252a9ee52028bca1be83cf6395f7a328e55d021a19adc1aad3ab`, read alongside [the supplied report, §2](original/RCC-Independent-Audit.ko.md). See [frozen manifest](evidence/frozen.txt) and [fresh verification output](evidence/verifiedB.log). The manuscript derivations, faster inverse, resource analysis, reduced-charge variant and [additional finite tests](checks/literal.py) below are review work. They are not attributed to the original Lean file.

## 1. Objects, quantifiers, reserve

Let $[m]=\{0,\ldots,m-1\}$. For any total computable nondecreasing integer calendar $d$ with $d_0=0$, set
$$
P_i=3^{\lfloor i\log_3 2\rfloor},\quad D_i=2^{d_i},\quad
p_i=P_i/D_i,\qquad S_n=\sum_{i=1}^n p_i.
$$
For each supplied positive integer $K,N$ under $\forall n,\ S_n+1/N\le K$, one uniform algorithm from the calendar and these integers works for **all** digit streams $d_i^{\rm src}\in[P_i/P_{i-1}]$ (stage $i\ge1$), at **every** deadline. It chooses a preamble in $[K]$ and packets of exactly $d_i-d_{i-1}$ bits. A packet of zero bits contributes one possible value, not a discretionary timing channel. Each transcript prefix is computable with a path-independent finite source-use bound. The decoder is determined by the same public parameters. Its output through $i$ requires only the preamble and first $d_i$ bits. Neither side has an oracle for the tail sum, the end of the transmission, or a path through an inverse limit.

**Real-to-integer map.** In the release's effective hypothesis $0<\eta\le1$ is supplied rationally, $S=\sum_{i\ge1}p_i<\infty$, $K>S+\eta$. Choose $N=\lceil1/\eta\rceil$. Then $N\ge1$, $1/N\le\eta$ and $S_b+1/N<K$ for every $b$. With $H=NK-1$, the file uses
$$
\mathcal P_i=NP_i,\qquad
F_0=0,\qquad F_{i+1}=F_i(D_{i+1}/D_i)+\mathcal P_{i+1}.
$$
By induction $F_b=ND_b S_b$. The condition $F_b\le H D_b$ is exactly
$$
N\sum_{i=1}^b P_i2^{d_b-d_i}+D_b\le NKD_b .
$$
Lines 634–665 (`massEq`, `reserveIff`) prove the integer identity and equivalence. Conversely, all those finite inequalities imply convergence with $S\le K-1/N$ by monotone boundedness. This is **not** an equivalence with the original *strict* inequality for the *same* $\eta$. With adjustable reserve, the two hypotheses imply each other by taking $\eta'=1/(2N)$ in this reverse direction. For arbitrary real $\eta$ the ceiling exists mathematically; computing that exact ceiling from a bare real approximation oracle should not be assumed. A supplied positive rational lower bound suffices instead.

**Products.** Lines 199–225 and 488–535 use $t(a,b)=P_b/P_a$ and $r(a,b)=D_b/D_a$ for $a\le b$. The update `tri` multiplies by three iff $3P_i\le 2^{i+1}$; the band $P_i\le2^i<3P_i$ proves the floor identity and rules out a second multiplication in one step. The concrete `binaryTernary` accepts nondecreasing $d$; without $d_0=0$ its wire is normalized by subtracting $d_0$, not an extra free initial budget. Its fuel $3m$ works since $t(a,a+1+3m)>2^{1+3m}/3\ge m$ for natural $m$. Fuel bounds **source growth**, not series convergence. The general `Span` result needs positive products, identity, composition and supplied source-growth fuel; arbitrary abstract function parameters are not thereby computable. A nondecreasing but noncomputable oracle calendar would give a relative statement only.

## 2. Exact one-step accounting

At a cut $a$ let $q$ start at 1 and count blocks, $u$ be the current slot count (initially $K$), $P=\mathcal P_a$, $D=D_a$, $F=F_a$. Use the first $b>a$ with
$$
T=t(a,b)\ge\max\left(u,\left\lfloor q(q+1)P u^2/D\right\rfloor+1\right).
$$
Thus $TD>q(q+1)Pu^2$; equality would also suffice in `nextBudget`. Lines 285–339 use finite search: either an earlier candidate passes or the last fuel-supplied candidate does. The strict version **does not** stop at equality. Define
$$
R=r(a,b),\quad f_i=t(i,b),\quad r_i=r(i,b),\quad A_i=t(a,i),
\qquad C=\sum_{a<i<b}A_i r_i .
$$
The grids omit both endpoints. Since $T=A_i f_i$, $\lfloor(T-1)/f_i\rfloor+1=A_i$, so `cost` is exactly this $C$, **not** the maximum actual padding. The charge identity is $F_b=FR+P(C+T)$; $T$ charges the terminal level once (lines 227–283). Write $E=(Pu+F)/D-H$. The initial budget has $E=1$; the inductive invariant is $E\ge1/q$. The reserve at $b$ implies
$$
P(uR-C-T)=(Pu+F)R-F_b\ge DR/q>0.
$$
Therefore the subtraction in
$$
v=\left\lfloor\frac{uR+u-C}{T+u}\right\rfloor,\qquad w=R+1-v
$$
does not truncate in natural numbers, and $v\ge1$. Division gives
$$
Tv+C\le u(R+1-v),\quad Tv\le uR,\quad v\le R
$$
(the last uses $T\ge u$). Also $uR\le Tv+C+T+uv$ from the upper division inequality. Thus
$$
E' = (PTv+F_b)/(DR)-H
  \ \ge\ E-Puv/(DR)
  \ \ge\ E-1/(q(q+1))\ \ge\ 1/(q+1),
$$
where $v\le uR/T$ and the cut inequality bound the loss. This proves the mathematical content of `nextBudget` (20–78) and `System.step`. In unscaled notation every visited cut satisfies
$$
K-1/N-S_a+1/(qN)\le u p_a\le K .
$$
The upper bound follows from $Tv\le uR$ iterated from the seed. This invariant will control both lookahead and cost.

## 3. Address map and prefix separation

For $0\le x<T$, $0\le z<v$ set
$$
Y(x)=xv+\sum_{a<i<b}\lfloor x/f_i\rfloor r_i,\quad
c(x)=\lfloor Y(x)/w\rfloor,\quad Q(x,z)=Y(x)\bmod w+z.
$$
Then $Y(x)<Tv+C\le uw$, so $c(x)<u$. Since $1\le w\le R$, $Q\le w-1+v-1=R-1$. The addition of $z$ is **outside** the remainder. It may move $Q$ beyond $w-1$ but never beyond $R-1$. Parent $c$ is independent of $z$. For the physical address
$$
M(x,z)=Rc(x)+Q(x,z)=Y(x)+z+c(x)(v-1).
$$
The correction is nondecreasing in $x$. If $x<x'$, the difference $M(x',z')-M(x,z)$ is at least 1. If the source prefixes differ by $i$ then $\lfloor x/f_i\rfloor<\lfloor x'/f_i\rfloor$, so the difference is at least $1+r_i$. Such addresses cannot share a quotient by $r_i$. If full addresses agree, the ranks agree, then so do the offsets. This proves `Box.parentBound`, `localBound`, `expand`, `sep`, `inject`, `deadline` (121–197). No alignment of $Y$ to a wire grid is required. The original deliberately overpays: a gap of $r_i$, rather than $r_i+1$, between physical cells would suffice.

**Digit/rank map.** Starting at rank 0, append digit $e_i$ by $x_i=(P_i/P_{i-1})x_{i-1}+e_i$. Inductively $x_i\in[A_i]$. Conversely repeated quotient and remainder by the fanouts in reverse order recover all digits, uniquely, including unary zeros. Appending a tail of multiplicity $f_i$ gives $x=x_i f_i+\ell$ with $\ell\in[f_i]$ by induction. Thus the due rank is $\lfloor x/f_i\rfloor$ and the latest digit is that rank modulo $P_i/P_{i-1}$. This is a bijection on each block. Concatenation gives the full product of rank streams, so `Valid` excludes no genuine source paths. The all-zero stream is valid.

**Wire map.** Concatenate packets most-significant first, retaining leading zeros. At stage $i$ the seen integer is $H_i=\lfloor Q/r_i\rfloor$, with $H_a=0,H_b=Q$. The individual packet integer is $H_i\bmod 2^{d_i-d_{i-1}}$, padded to the public width. Nested division gives $\lfloor H_j/r(i,j)\rfloor=H_i$ for $i\le j\le b$ (`splitPrefix`, 629–632). Since $R=r(a,i)r_i$, the observed address is $c(x)r(a,i)+H_i$ (`observable`, 466–474). Equality of these observations implies equality of the due source prefix, including when several consecutive packets are empty.

## 4. Infinite gluing, online decoding and proof boundaries

Denote block $j$ by $(a_j,a_{j+1}]$, its rank by $x_j$ and its parent by $c_j(x_j)$. Send $c_0(x_0)$ as preamble and, block by block, send $Q_j(x_j,c_{j+1}(x_{j+1}))$. The successor's incoming alphabet is exactly the predecessor's terminal alphabet, so every offset is legal (`chainOK`, 371–372). The same formulas govern every truncation. No finite-horizon solutions are spliced by a choice argument.

- `finiteUse` (378–380) gives dependence of a block on two rank values. `wireBounds` (374–376) includes the preamble. The cuts depend only on public parameters; `forward`, `cofinal`, `covers` give progress and coverage. The existential block index for $n+1$ in `selector` is path-independent: search $0\le j\le n$ for $a_j\le n<a_{j+1}$, uniquely by strict increase. Thus through stage $n>0$, for $a_j<n\le a_{j+1}$, read at most the first $a_{j+2}$ digits. At stage 0 use $a_1$. The bounds are not necessarily minimal.
- `scan`, `findCell`, `readAt` (382–433) select the lexicographically greatest matching rank and offset by descending finite search. There always is a match on a transmitted prefix. `onTime` (450–464) says the returned rank has the correct due prefix; its unseen suffix need not match. At the cut, `decoded` (438–448) recovers both the exact rank and the next parent. `replays` (568–572) is induction from the preamble; `recover`, `selector` (574–595) compose these results. The output is a rank prefix, not a forecast of the untransmitted bits.
- **Operational caveat and remedy.** `System.decode` (561–566) is written with a function returning full wire blocks. Evaluating `wire j / r` by evaluating `wire j` on the sender could demand future bits. Instead use the actual earlier blocks and, for the current block, the integer $H_i r_i$ (zeros in all unreceived positions); return zero on future indices. The replay for $j$ is unchanged by induction, as it only uses indices $<j$. The quotient of the zero-filled value is $H_i$. The result is therefore exactly the same on a valid partial transcript. Equivalently update the address online as $h\gets2^{\Delta d}h+\text{packet}$ from the current parent; call `readAt` with divisor $r_i$. At the cut reset $h$ to the recovered offset. On an impossible address one may keep previous digits and emit zeros from that point. No future bits are required by this wrapper.
- The program indices of $d$ and the digit interface are external inputs. Public arithmetic, product loops, search and integer division yield a uniform oracle procedure on the promise. Lean's `cap : reserve` is a proposition, not a real-valued computational oracle; the arithmetic needs no calls deciding it. Extracted proof obligations may be erased, or one can run the arithmetic with explicit failure on an invalid local budget. A supplied proof of all finite inequalities is not a required input to the latter algorithm. There is no uniform test claimed for validity of every calendar program.
- The fresh axiom traces for the requested original results use only `propext`, `Quot.sound` and/or `Classical.choice`. The actual data expressions use arithmetic, comparisons, explicit products, finite recursion and the input functions; the search never computes a witness by classical choice. `demoCap` supplies a concrete inhabited system. The original file does not itself formalize Turing-machine indices, external source recovery, a real-series implication or an express bitstream interface. Those are distinct claims from its rank theorem.

## 5. Resource audit and a faster exact inverse

Let $m=b-a$. Excluding public cut and product precomputation, a direct rank address takes $O(m)$ integer operations, while a literal unsuccessful search or a search for terminal cell 0 takes $Tv$ candidate tests, each costing at most $O(m+1)$ integer operations. Arithmetic is not constant-time in bit length. Replaying all earlier blocks is unnecessary in a streaming implementation.

**Binary inverse (review extension).** Let $L(x)=M(x,0)$. The physical intervals $[L(x),L(x)+v)$ are sorted and disjoint. A quotient $h$ by $r>0$ corresponds to $[hr,(h+1)r)$. Binary-search the largest $x<T$ with $L(x)<(h+1)r$. Reject if none or if $L(x)+v\le hr$; all earlier intervals then end too soon. Otherwise choose
$$
z=\min(v,(h+1)r-L(x))-1.
$$
This is exactly the greatest matching pair, not just a prefix-equivalent choice. It takes $O((m+1)\log(T+1))$ integer operations per deadline given the grid. It leaves the encoder, cuts and reserve unchanged.

**Complexity separation.** Even the very simple demo $d_i=2i$, $K=2,N=1$ gives $S\le1/4+\sum_{i\ge2}2^{-i}=3/4$. The budget lower bound implies $v\ge2^b/4$ at every cut. All-zero valid input gives terminal address 0, where the original descending enumeration takes exactly $Tv$ tests. At $a=13,b=31$, $T=177147$, $v=4217649693$: **747,143,990,165,871 tests** by arithmetic, not by timing a run. Thus the literal decoder admits no universal polynomial stage-index bound even on linear calendars. The binary inverse is polynomial in $b$ here: integers have $O(b)$ bits and the block lengths and next-block use are $O(a+1)$ from the cut formula and $u\le K/p_a$. This example separates implementations, not mathematical feasibility.

**Near-critical regime.** For fixed $K,N$, if $d_n=n+O(\log(n+2))$ and $d_n$ is polynomial-time in $n+1$, $u\le K/p_a=\mathrm{poly}(a+2)$ and $q\le a+1$. Since $p_a u\le K$, the cut target is at most $1+q(q+1)NKu$. The first successful $T$ overshoots by at most a factor three. From $T>2^{b-a}/3$ we get $m=O(\log(a+2))$, and the same for the next block. $R,T,v$ are polynomial in $a+2$. Consequently even the descending enumeration is polynomial in the stage index **for an implementation with efficient product calculations**. One can compute all needed $P_i$ by iterated multiplication and comparison, not repeated recursive reevaluation. The live incoming label and accumulated prefix require $O(\log(a+2))$ bits with phase and public tables available separately. This excludes work space for generating the public tables. No extracted-code cost theorem, polynomial in $\log n$, physical deadline performance, or constant preview follows.

## 6. Comparison and boundaries

| Feature | Released A, §2 | Supplied B | Earlier private spare-subtree argument, SELECTOR §§1–4 |
|---|---|---|---|
| Sufficient input | $K>S+\eta$, rational $\eta>0$ as specified | $S+1/N\le K$ with $N$ supplied | $U_0=K$, $U_{i+1}=\lfloor 2^{d_{i+1}-d_i}U_i/b_i\rfloor>0$ throughout, $b_i=P_{i+1}/P_i$ |
| Local mechanism | Round then bump a cursor | Direct rank padding, virtual rows | Canonical intervals; relocate straddlers into unused descendant subtrees |
| Why selection is local | A terminal label never changes the incoming one | Same invariant, algebraic | Same invariant, by relocation |
| Preview | At most through the following block | Same form; different cuts | Same form; different cuts |
| Inverse | Search a finite interval table | Descending enumeration; faster exact alternative above | Slot update except at a reserved marker |
| Divergent $S$ | Not covered | Not covered | Allowed under positivity |

**No identity of layouts.** Given a common feasible A cut with $T\ge uK/\varepsilon$ and $u p_a\le K$, put $c=P_a/D_b$. A's outgoing count $v_A$ satisfies $c(Tv_A+C)\le u p_a-\varepsilon$ and $cuv_A=(u/T)p_b v_A\le\varepsilon$. Hence $(T+u)v_A\le uR-C\le uR+u-C$. B's address formula can use at least this many slots **at that same cut, with that same incoming count**. Conversely from any valid B box one can use A's greedy alignment with its given $v$: inductively the greedy start of each interval is no later than B's physical start. Indeed when two consecutive ranks first differ at $i$, B leaves at least $r_i$ free cells between their intervals for an interior deadline, enough to round the earlier greedy end up to a grid point. At $b$ the grid step is 1. If a bump is required, no legal nonstraddling length-$v$ start between that cursor and the next row boundary exists. This proves the comparison for aligned finite blocks, not equality of the two programs or of their inductively chosen cuts.

**Lookahead depends on the parameters.** At $K=1$ and $d_n=n+2\operatorname{bitlength}(n)$ (bitlength of zero is zero), $S\le3/8$ by grouping $2^{-2\operatorname{bitlength}(n)}$ and using $P_1=1$. With $\eta=2/9$ the first two cut endpoints are A $(4,15)$ versus B $(5,16)$; with $\eta=1/8$ they are A $(5,18)$ versus B $(5,16)$. In both cases $N=\lceil1/\eta\rceil$. Thus neither advertised two-block use bound always wins. This does not establish the exact minimal query use, even for these specific programs.

**Exact-$K$ distinction.** In the earlier private argument, the first search ensures an $h$-prefix interval spans at most one incoming-row length. The strict local loss at $h$ leaves one unused child address per such prefix. The last search ensures its descendants can hold all copies of the at most one straddling word in that prefix. These addresses are disjoint from canonical descendants; through $h$ earlier source decisions survive, and from $h+1$ the marker distinguishes the whole word. A nonzero loss eventually exists because a tail of exact transitions would force arbitrarily large powers of three to divide a fixed positive slot count. This reasoning does not require bounded accumulated charges. Necessity follows by minimizing reachable transcript counts over each source level. Hence this argument, if used, covers a strictly larger feasibility class on the prescribed computable tree than either weighted certificate, not merely a smaller numerical constant. It is separate from the supplied selector. For example $d_i=2\lfloor i\log_3 2\rfloor$ allows direct causal digit coding at $K=1$, yet $S\ge\sum_{k\ge1}(3/4)^k=3$; the weighted sufficient condition is far from necessary even when the sum converges.

## 7. Optional arithmetic strengthening, not the submitted formula

One can exploit nested deadline grids. Keep $A_i,f_i,r_i$ as before and $r_b=1$. Replace the interior weights by $r_i-r_{i+1}$ and the cost by
$$
C_* = \sum_{a<i<b}(A_i-1)(r_i-r_{i+1}).
$$
If two source prefixes differ at $i$, they differ at **all** later levels. Thus the increase of the new padding is at least $r_i-1$ by telescoping; physical addresses differ by at least $r_i$ as required. Its maximum is $C_*$. Define
$$
D_* = C_*+T-1 = \sum_{a<i\le b}(A_i-A_{i-1})r_i.
$$
Use the same fraction for $v$ with $C_*$, on blocks with $T\ge u$ and $uR>D_*$. The latter implies $uR\ge C_*+T$, hence $v\ge1$. The integer remainder is at most $T+u-1$; therefore $(T+u)v\ge uR-D_*$. The proof of $Tv\le uR$, $v\le R$ and all prefix and gluing arguments still works. For $L_{a,b}=\sum_{a<i\le b}(P_i-P_{i-1})/D_i$, multiplication by $P_a/D_b$ yields
$$
u p_a-L_{a,b}-(u/T)K\le v p_b\le u p_a
$$
provided $u p_a\le K$. For example, choose the first cut with $T\ge 4u q(q+1)$. If $K\ge S$, then $L_{0,\infty}\le(2/3)S$ on the prescribed tree. Telescope from $K$, subtracting the charges and at most $K/(4q(q+1))$ per block. **Before** selecting $v$, $u p_a-L_{a,b}\ge K-(2/3)K-K/4>0$, which justifies $uR>D_*$ without circularity. This variant therefore works with $K\ge S$ and no supplied $\eta$ at all. More generally for a rational $0<\epsilon\le K$ with $K>L_{0,\infty}+\epsilon$, cuts $T\ge u K q(q+1)/\epsilon$ suffice by the same induction. This hand extension improves a sufficient charge, not the exact-$K$ result; no Lean attribution is made.

## 8. Independent finite falsification attempt

Run `python3 -B checks/literal.py` from this package, with assertions enabled. Python 3.9.6 gave:

- Across 7,370 local trials (lengths 1–4, fans 1 or 3, per-stage bit widths 0–2 and total at most six, $u=1,\ldots,5$), 2,020 boxes passed $T\ge u$ and $v>0$. All 77,369 rank/offset pairs were checked by actual digit-prefix dictionaries. The literal descending inverse and the binary inverse agreed on all 361,329 deadline addresses, including 206,498 unused ones. These are local tests, not 2,020 infinite reserve certificates.
- Five deterministic streams per calendar (not assumed distinct), each tested at all truncations through the third cut, gave 750 prefix tests in total. The calendars were the regular one above, advancing the next even stage's delivery to each odd stage, the original $2n$ demo, and $d_n=\max(0,2(n-3))$ at $K=16,N=2$. For this last example $S<15$ since the first three terms total 7 and the remaining geometric majorant sums to 8. These tests use the faster inverse, including actual stage packetization, the observed prefix only, and exact source-index read bounds.
- The original demo reproduced $(4,1,63)$ and $[0,2,2,7]$. Seven intentionally invalid changes have finite witnesses: reducing after adding $z$; replacing $w$ by $R$; discarding gaps; sending least-significant bits first; using $A_i$ instead of $f_i$ for the divisor; dropping the row overhead in $v$; ignoring the parent. For example $(T,R,u)=(3,4,2)$ with no interior deadline gives $v=2,w=3$: $(Y(1)+1)\bmod w=0$ collides with $(x,z)=(0,0)$ in row 0; the correct packet is $2+1=3$.

These checks seek counterexamples to the printed formulas and the faster inverse. They do not test the optional reduced-charge theorem, replace infinite proofs, or show that the original Lean program ran large cases.
