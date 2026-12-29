# Independent attack on the weighted floor and the run correction

**Scope.** Tasks 2 and 3. This is an independent mathematical reconstruction from the stated question and the pinned release [573500af82302f4cf9cb842994eca4438d4d2f4d](https://github.com/effacermonexistence/rcc-lean/tree/v1.8.0), not an audit of unpublished in-progress work. It does not rely on the alternative selector. Results in this note are **hand proofs**, except for explicit references to the released Lean interfaces and separately identified finite computations. A compiler receipt for an earlier lemma is not a receipt for all its mathematical extensions.

**Finding.** The uniform lower bound survives the tested reductions. The proposed run correction follows from the released flat-chunk lemma. A direct argument below gives **every fixed exponent between zero and one** in place of $1/2$, with the complementary exponent on each run weight. Simply taking exponent zero fails, even with increments restricted to $-1,0,1$, logarithmic surplus tending to infinity, and a computable one-label code. Another result gives a sharp power-summability threshold for calendars with bounded upward slope. The latter is a universal **necessary** condition, not an iff test for an individual calendar.

## 1. Exact objects and the two distinct rounding ledgers

The full product tree has $P_i=3^{\lfloor i\log_3 2\rfloor}$ nodes, $b_i=P_{i+1}/P_i\in\{1,3\}$, $\theta_i=P_i/2^i\in(1/3,1]$. The calendar is fixed independently of the source. Let $g(0)=0$, $g(i)\in\mathbb N$, $d_i=i+g(i)$ nondecreasing, $r_i=2^{d_{i+1}-d_i}$, $w_i=2^{-g(i)}$, and $W=\sum_{i=1}^h w_i$. The sender may examine the entire finite source word, while the receiver must output the correct digit at each deadline, for every word, without revisions. $K_h$ counts preamble labels, not bits. The scale can equivalently be multiplied by $2^{\lceil\log_2 K_h\rceil}/K_h\in[1,2)$ when using a binary preamble.

Set $u_h=1$ and work **backward**:
$$
u_i=\left\lceil b_i u_{i+1}/r_i\right\rceil,\quad
e_i=r_i u_i-b_i u_{i+1}\in\{0,\ldots,r_i-1\},\quad
F_i=\theta_i w_i u_i.
$$
At any depth-$i$ source prefix, the distinct received prefixes must jointly have at least $b_i u_{i+1}$ extensions: the children cannot share one since their due outputs differ. Conversely, enumerate that many extensions, assigning $u_{i+1}$ per child in disjoint bundles. Every leaf chooses a member and inherits every ancestor. Hence $K_h=u_0$ without a causality restriction on the encoder; a causal restriction would change the sufficiency argument. Direct multiplication gives
$$
F_i-F_{i+1}=\theta_i w_i e_i/r_i,\qquad
K_h=\theta_h w_h+\sum_{i<h}\theta_i w_i e_i/r_i.
\tag{1}
$$
Thus $u_i<3K_h/w_i$ and $1\le K_h\le1+W$, including $h=0$. On a flat-surplus edge $r_i=2$ and $e_i$ is a **bit**; on a descent $r_i=1$ and $e_i=0$. Nothing authorizes treating an arbitrary positive jump's residual as a bit.

For a feasible integer $K$, the **forward** process
$$
U_0=K,\quad U_t=\lfloor r_{t-1}U_{t-1}/b_{t-1}\rfloor,\quad
R_t=r_{t-1}U_{t-1}-b_{t-1}U_t,\quad G_t=\theta_t w_t U_t
$$
remains positive through $h$ iff $K\ge K_h$. This follows by induction on the remaining horizon using $v\le\lfloor rx/b\rfloor\iff\lceil bv/r\rceil\le x$. Its ledger is
$$
G_{t-1}-G_t=\theta_t w_t R_t/b_{t-1}.
\tag{2}
$$
In particular the loss is at most $(2/3)w_t$, and **if positive** exceeds $w_t/9$. Here the residual can be 2 even on a flat edge. Swapping (1) and (2) without changing the residual alphabet is a proof error. The relevant released interfaces are [Schedule](https://github.com/effacermonexistence/rcc-lean/blob/v1.8.0/rate/lean/Schedule.lean), [raw packets](https://github.com/effacermonexistence/rcc-lean/blob/v1.8.0/sustainable/lean/VPulse.lean), and [the end of the original analytic chain](https://github.com/effacermonexistence/rcc-lean/blob/v1.8.0/rate/math/VerifiedRate.lean). For nonmonotone $g$, use the whole packet exponent, **not** $1+(g_{i+1}-g_i)$ with truncated natural subtraction.

## 2. Independent direct proof: dyadic bands, short returns and sparse records

**Claim.** Fix $0<\beta<1$. Write $\mathcal J$ for the maximal constant runs in **the vertices** $1,\ldots,h$, $w_J=2^{-j(J)}$. There is $C_\beta<\infty$, independent of $g,h,K$, such that every feasible $K$ satisfies
$$
 W\ \le\ C_\beta K+C_\beta\sum_{J\in\mathcal J}
 \min\{|J|w_J,\ K^\beta w_J^{1-\beta}\}.
\tag{3}
$$
Setting $\beta=1/2$ and dropping the minimum gives the requested estimate. Neither the threshold for large scales nor this constant is uniform as $\beta\downarrow0$.

**Power separation.** For $1\le m$ and $0\le a\le m$ with $3^a<2^m$, there exist fixed $c>0$, $A>0$ such that
$$
1-3^a2^{-m}\ge c\,m^{-A}.
$$
For $a\ge1$ apply the [real multiplicative form of Matveev, displayed as Theorem 2 here](https://arxiv.org/pdf/1707.07519#page=4), to $(2,3)$, exponents $(-m,a)$, field degree one, height bounds $\log 2,\log 3$, exponent bound $m$. Unique factorization excludes zero. Thus one can take $A=1.4\cdot30^5\cdot2^{4.5}\log 2\log 3$, $c=\min(e^{-A},1/2)$. For $a=0$ use $1-2^{-m}\ge1/2$ directly. A mere integer gap would yield $2^{-m}$, not this polynomial bound. The source of the underlying result is [Matveev (2000)](https://doi.org/10.1070/IM2000v064n06ABEH000314); the explicit formula used here was checked from the linked application, not inferred from the DOI.

**Band.** Fix one run at level $j$. The unweighted mass $V_i=F_i/w_J=\theta_i u_i$ decreases weakly through its internal edges, losing exactly $\theta_i e_i/2$ per edge. The vertices where $M\le V_i<2M$, $M$ a dyadic power, form an interval, possibly empty. They have $M\le u_i<6M$; only $M\ge1/4$, $M\le K/w_J$ occur. Take $0<\gamma<\min(\beta,1/(A+1))$, $N=\lfloor M^\gamma\rfloor$. In a window of at most $N$ consecutive internal edges at this band, two equal multiplicities at distance $m>0$ would give
$$
 V_i-V_{i+m}=V_i(1-3^a2^{-m}),\qquad
 3^a=P_{i+m}/P_i .
$$
The left side is nonnegative, equality impossible by oddness. Hence the power gap applies, giving a loss at least $c M N^{-A}$, whereas edge losses give at most $N/2$. For all sufficiently large $M$ this is impossible since $M/N^{1+A}\to\infty$. The exclusion is **local**; it is not claimed for a whole arbitrarily long run.

**Distinct records.** Partition a window of $N$ internal edges into $q=\lfloor N/\ell\rfloor$ disjoint complete words of length $\ell=\lceil\log_2(6M+1)\rceil$, ignoring a remainder of fewer than $\ell$ edges. The factor word records $b_i$; the error word records $e_i$. Two identical records give
$$
 2^\ell(u_{\rm start}-u'_{\rm start})
   =\left(\prod b_i\right)(u_{\rm end}-u'_{\rm end}).
$$
Oddness of the product forces the end difference to be divisible by $2^\ell$. Both ends are below $2^\ell$, so they agree, contradicting short-return exclusion. Equality of **error** words alone would not justify this step. The factor words have at most $\ell+1$ possibilities: write $x=\{i\log_3 2\}$ and each prefix count of ternary steps as $\lfloor x+k\log_3 2\rfloor$, $1\le k\le\ell$. These change at at most $\ell$ thresholds on $[0,1)$, with right-continuous endpoint conventions. This is the mechanical-word complexity upper bound, proved directly.

**Sparse records.** Choose $0<\delta<1/2$ with $H_2(\delta)<\gamma$, where $H_2$ denotes binary entropy. The number of records of weight at most $\delta\ell$ is bounded by
$$
 (\ell+1)\sum_{r\le\delta\ell}{\ell\choose r}
 \le(\ell+1)2^{\ell H_2(\delta)}
 =O(\log M\,M^{H_2(\delta)})=o(q).
$$
The inequality follows by summing Bernoulli-$\delta$ word probabilities, each at least $2^{-\ell H_2(\delta)}$ on these weights. The factor count is polynomial in $\ell$, not an uncontrolled extra binary word. For sufficiently large $M$, at least $q/2$ words pay more than $\delta\ell$ errors each. Since $q\ell\ge N/2$ and $\theta_i>1/3$, the window loses at least $\delta N/24$ in $V$.

**Small scales and boundaries.** A nonempty band of $s$ vertices has $s-1$ internal edges. Packing full windows leaves at most $N$ **vertices** uncovered, including the end. At the finitely many smaller $M$, take a fixed positive $\ell_0$ with $2^{\ell_0}>6M$ for all of them. A complete $\ell_0$-edge word in such a band cannot have all errors zero: otherwise $2^{\ell_0}$ divides its positive end multiplicity. Thus every full small window loses at least $1/6$, with at most $\ell_0$ vertices left over. This handles singleton bands/runs and excludes any dependence of the cutoff on the schedule. In both regimes, for each nonempty band
$$
 s w_J\le C_\beta(\text{loss in } F\text{ on its internal edges})+C_\beta w_J M^\gamma.
$$
Band and run crossing edges need not be charged: they are disjoint from those internal losses and have nonnegative losses. Summing the geometric series up to $K/w_J$ gives residual $O_\beta(w_J(K/w_J)^\gamma)$ per run, at most $O_\beta(K^\beta w_J^{1-\beta})$. Independently its entire cost is $|J|w_J$. Use the cheaper residual bound on each run, retaining its nonnegative loss term. Now telescope by (1). This proves (3); the empty horizon has no runs.

**Shorter reduction using the released lemma.** [RCC16.chunk](https://github.com/effacermonexistence/rcc-lean/blob/v1.8.0/rate/lean/ScaleChoice.lean) already provides, for each positive current multiplicity $y$, an $n>0$ with $n=\mathrm{tiny}$ or $n^2\le y$, such that a complete flat segment of $n$ edges with that starting multiplicity and positive end obeys $n\le\mathrm{factorC}\sum e_i$. Use this starting at $a$ of a run $[a,b]$, repeating with start $i+n$ if $i+n\le b$. Full segments pay $n w_J\le6\,\mathrm{factorC}\,(F_i-F_{i+n})$. At the first failure $b-i+1\le n$, **not** $b-i\le n$ with a missing endpoint. Its cost is at most $\max(\mathrm{tiny},\sqrt3)\sqrt K\sqrt{w_J}$ by $y<3K/w_J$. This establishes the requested exponent and an explicit dependence on the released constants, with no new number theory. For nondecreasing $g$, each level occurs at most once, $\sum_J\sqrt{w_J}\le(1-2^{-1/2})^{-1}$, and $\sqrt K\le K$. Together with (1) this proves the **uniform**, all-horizons comparison, not just a convergence criterion.

## 3. What a sharper calendar criterion can mean

### 3.1 A genuinely smaller run functional

Write $B_\alpha(g)=\sum_J w_J^\alpha$. For every fixed $1/2<\alpha<1$, (3) gives $W\lesssim_\alpha K+K^{1-\alpha}B_\alpha$. Both powers improve simultaneously since $K\ge1$ and $w_J\le1$. For fixed $0<\alpha<1$, boundedness of $B_\alpha/(1+W)^\alpha$ over a family already suffices: setting $x=(1+W)/K$ gives $x\le c+c' x^\alpha$, forcing bounded $x$. In particular uniformly bounded
$$
 \sum_{\{i: g(i)> g(i+1)\}} 2^{-\alpha g(i+1)}
$$
suffices. Indeed $B_\alpha$ is comparable up to constants to the first run's weight raised to $\alpha$ plus the **positive variation** of $w^\alpha$ on $1,\ldots,h$. Every distinct adjacent level gives a change at least $(1-2^{-\alpha})$ times the larger of its two transformed weights; total variation is at most the first transformed weight plus twice positive variation. Use zero cost for the empty horizon. This one-sided variant is comparable, not strictly sharper by itself.

A stricter improvement than raising the exponent is to allow **smoothing**. Fix $0<\rho\le1$ and set
$$
 B_{\alpha,\rho}^{*}(g)=
 \min\left\{B_\alpha(q):q\ge g,\ q(0)=0,\ i+q(i)\text{ nondecreasing},\
 0\le q(i)\le\max g,\ W(q)\ge \rho W(g)\right\}.
$$
This is schedule-only, finite and no larger than $B_\alpha(g)$. For a minimizing $q$, every code feasible under $g$ is feasible under $q$ by transmitting the same stream earlier and padding after its end. Hence
$$
 W(g)\le (C_{1-\alpha}/\rho)(K+K^{1-\alpha}B_{\alpha,\rho}^{*}(g)).
\tag{4}
$$
The alternating calendar $g=0,1,0,1,\ldots$ has $B_\alpha(g)$ of order $h$, yet one positive-level constant majorant has $B_\alpha(q)\le1$ and retains at least half the weight. In general bounded drawdown $\max_{s\le i}g(s)-g(i)\le D$ permits the running maximum majorant with $\rho=2^{-D}$. Uniformity here is for a fixed common bound $D$, not for arbitrarily large individual $D$. A different useful instance is any sequence of disjoint flat blocks whose **retained** weighted length is a fixed fraction of the total and whose level penalties are bounded as above: apply the proof of (3) just to those blocks, allowing arbitrary behavior elsewhere.

Sufficient profile conditions are not claimed necessary. For example, $g=0,1,0,1,\ldots$ already rules out necessity of bounded raw $B_\alpha$, and Section 5 below rules out the tempting endpoint $\alpha=1$ even for finite variation of $w$.

### 3.2 Exact characterization and the problem with “largest”

For a given horizon put $c_i=e_i/r_i$ from (1). Equivalently compute from the schedule alone by $u_h=1$, $e_i=(-b_i u_{i+1})\bmod r_i$, $u_i=(b_i u_{i+1}+e_i)/r_i$. The following is an exact **arithmetic** characterization of good families:
$$
 \exists C<\infty\;\forall(g,h)\in\mathcal F:\ 1+W\le CK_h
\quad \Longleftrightarrow\quad
 \exists\delta>0\;\forall(g,h)\in\mathcal F:\quad
 1+\sum_{i<h:\ c_i\ge\delta}w_i\ \ge\ \delta(1+W).
\tag{5}
$$
Indeed $K_h\le1+\sum_{c_i\ge\delta}w_i+\delta(1+W)$, so take $\delta=1/(2C)$ in the forward implication. Conversely $K_h\ge1$ and $K_h\ge(\delta/3)\sum_{c_i\ge\delta}w_i$. This is a weighted positive-density criterion for **macroscopic** rounding, not just nonzero rounding. It has the same backward arithmetic burden as computing the optimum; it is not a closed smoothness test. For any fixed ascent cap $L$ the positive $c_i$ are at least $2^{-(L+1)}$, so nonzero rounding density is then equivalent.

For a **prescribed** $C$, (1) gives a largest class by imposing the exact corresponding inequality on the carry sum. If each family may choose its own constant, there is no largest or even inclusion-maximal uniformly good family. The bad prefixes in Section 5 have unbounded ratios. Any such finite prefix can be extended by $g(i+1)=g(i)+1$ thereafter, hence has a finite total bill and a finite individual comparison constant. Given any uniformly good family, a sufficiently bad extended example is absent and can be adjoined by increasing its constant. This argument works even for computable infinite calendars with $|\Delta g|\le1$; if a logarithmic upper bound is desired, replace the linear extension by a sufficiently high shifted log-square schedule with bounded slope. No theorem here purports to give the optimal *simple* schedule-only regularity test bypassing all arithmetic.

## 4. A sharp power threshold under bounded upward slope

**Proposition.** If $g(i+1)-g(i)\le L$ at every step, integer $L\ge1$, then, for every feasible $K$,
$$
 \sum_{i=1}^{h}w_i^{L+1}\ \le\ 40\cdot18^L K^{L+1}.
\tag{6}
$$
In particular a finite preamble on all horizons forces summability at power $L+1$. The threshold, and the order of the dependence on $K$ in (6), cannot in general be lowered. This proposition does **not** follow from testing whether the unpowered bill diverges, and does not need the power separation theorem. The converse is false: $g(i)=\lfloor\log_2(i+1)\rfloor$ obeys the ascent cap, has summable $(L+1)$-st powers and divergent unpowered bill, hence no finite preamble by the monotone theorem.

**Proof.** Use (2) and assign each $1\le i\le h$ to the first strictly later positive-loss step $t\le h$, or to $h$ if none. Take the set of distinct targets. Their $w_t$ sum is at most $9K+w_h\le10K$ for $h>0$. For $r=t-i>0$,
$$
 (P_{t-1}/P_i)U_{t-1}=2^{d_{t-1}-d_i}U_i .
$$
The odd factor $P_{t-1}/P_i$ divides $U_i$ and exceeds $2^{r-1}/3$. Since $U_i<3K/w_i$, this gives $w_i\le18K\,2^{-r}$; the inequality is immediate also for $r=0$. The cap on upward steps independently gives $w_i\le2^{Lr}w_t$. For a fixed target the distances $r$ are distinct. Put $X=18K$, $z=w_t$, $r_*=\log_2(X/z)/(L+1)$. Summing
$$
 \min(X2^{-r},z2^{Lr})^{L+1}
$$
over the integers below and above $r_*$ costs at most $4X^Lz$: each side is geometric with largest term bounded by the crossing value $X^Lz$ and ratio at most $1/2$ away from the crossing. Sum over targets. No independence, exchange of limits or positive lower cutoff on the $w_i$ was assumed.

**Finite sharpness in $K$.** Take $K=m=3^q$ large, $j=\lfloor\log_2 m\rfloor$. Choose $n=\lfloor m^{L+1}/(4D_L)\rfloor$ cuts after zero, with $\theta$ dropping between $D_L/m^{L+1}$ and $2D_L/m^{L+1}$ each time, where $D_L=2^{2L+3}$. This is possible with arbitrary minimum spacing by irrational rotation; every retained $\theta$ exceeds $1/2$. Between consecutive cuts $a<b$ put $g(i)=\min\{L(i-a),b-i\}$. Start the block with $m$ slots. For $0\le s\le j-2$, $P_{a+s}/P_a<3\cdot2^s\le m$ is a power of 3 dividing $m$; all these steps have zero forward loss. Until delivery reaches its final value $d_b=b$, subsequent losses total at most
$$
 \sum_{s\ge j-1}2^{-Ls}\le 2^{2L+1}m^{-L}.
$$
At saturation take the steps from the **last** pre-saturation index to the cut as one floor: after the first step they are pure integer divisions, and nested integer divisions combine. The mass gap $m(\theta_a-\theta_b)>D_L m^{-L}$ more than pays the earlier losses, so the cut again has at least $m$ slots. Induction gives feasibility and each cut contributes one to the left of (6). This proves the optimal order $K^{L+1}$ over the family. For $L=1$ the ratio $W/K_h$ is already unbounded here.

## 5. Counterexamples beyond the released irregular examples

The released [irregular-calendar note, §§1.1–1.2](https://github.com/effacermonexistence/rcc-lean/blob/v1.8.0/sustainable/ADVERSARY.md) uses one-slot cut resets at infinitely many $g=0$ endpoints and contrasts these with dyadic cuts. Section 4 shows that *bounded* upward slope and fixed $K$ rule out infinitely many such saturations. The construction below instead raises the floors, resets to **powers of three**, and uses divisibility to make the initial ascent free. It is important that the number of available slots per source prefix is not constrained to be one at the cuts.

### 5.1 A reusable block construction

Fix integer $L\ge1$. Select increasing integers $j_k\ge\max(10,k^2)$ and powers of three $m_k$ such that
$$
 1\le m_k 2^{-j_k}\le3/2.
$$
They exist arbitrarily late: $\log_3 2$ is irrational by unique factorization, and its rotation visits every open interval infinitely often; choose fractional parts sufficiently close to 1 and use the ceiling exponent. For completeness, pigeonholing the first $n+1$ multiples produces a positive integer step with nonzero displacement modulo one of absolute size below $1/n$; repeated steps travel around the circle in that direction forming a mesh of at most that size. This holds from any starting time. All the strict comparisons here can use integer arithmetic on powers of 2 and 3.

For level $k\ge1$, choose an integer count $N_k\ge1$ and an integer flat length $0\le\ell_k\le j_k/2$. Choose $N_k$ cut positions in increasing time order, one in each of the middle halves of equal subintervals of
$$
 I_k=(9/16+2^{-k-5},\ 9/16+3\cdot2^{-k-6}),
$$
traversed in **decreasing** order of mass. The variable required to lie in this interval at cut $a$ is
$$
 T_a=\theta_a\,m_k\,2^{-j_k}.
$$
Here $g(a)=j_k$ is prescribed. These tests are achievable arbitrarily late by the same rotation: $I_k/(m_k2^{-j_k})\subset(1/3,1)$. Enforce $a\ge2^{(L+2)j_k}$ and gaps between cuts greater than $4(j_k+j_{k'}+1)$ for the two successive level indices $k,k'$. The tests imply for the next cut $b$,
$$
 T_a-T_b\ge 2^{-k-7}/N_k.
\tag{7}
$$
Indeed the within-band separation is half a subinterval, and even the gap between $I_k$ and $I_{k+1}$ is $2^{-k-7}$. Include the initial cut $a=0$ with $j=\ell=0$, $m=1$, $T_0=1$.

Between successive cuts $(a,j)$ and $(b,j')$ use the starting level's flat length $\ell$ and put
$$
 H(i)=10+\lfloor 2\log_2(i+2)\rfloor,\qquad
 g(i)=\min\{j+L\max(0,i-a-\ell),\ H(i),\ j'+b-i\}.
\tag{8}
$$
Integer arithmetic suffices for $H$ via $\lfloor\log_2((i+2)^2)\rfloor$. Each term has increments in $[-1,L]$ (including the cap, since $((i+3)/(i+2))^2<2$ for $i\ge1$, and $H(1)-H(0)=1$). The endpoint and spacing conditions give the prescribed values, the initial plateau through $a+\ell$, $g\ge j$ on the block and $d_i$ nondecreasing. Thus $g\to\infty$, $g(i)=O(\log(i+2))$, and $d_i/i\to1$. The saturation part $d_i=b+j'$ is a terminal interval: compare the increasing quantities $i+j+L\max(0,i-a-\ell),i+H(i)$ with $b+j'$.

**Block verification.** Start with $m=m_k$ slots at $a>0$. For the first $j-2$ steps every partial odd factor product divides $m$, exactly as in Section 4, so no floor loss occurs. Let $v$ be the final index with $d_v<d_b$. Through $v$, (2) bounds the loss by
$$
 \sum_{s\ge j-1}2^{-j-L(s-\ell)}+
 \sum_{i>a}2^{-H(i)}
 \le 2^{L+2}2^{-(L+1)j+L\ell}.
\tag{9}
$$
For this, $s\ge j-1>\ell$, the geometric denominator is at least $1/2$, and the cap sum is at most $2^{-9}/(a+2)$ by comparison with $\int_{a+2}^\infty x^{-2}\,dx$. Before saturation, $2^{-g(i)}$ is at most the **sum**, not minimum, of the first two reciprocal weights in (8). For the initial block, the first source factor is 1; the remaining pre-saturation losses are at most $(2/3)(\sum_{i\ge2}2^{-Li}+\sum_{i\ge2}2^{-H(i)})<0.335$, smaller than $1-\sup I_1$.

If the bound in (9) is less than (7), then $G_v>T_b$. Exact compression gives
$$
 U_b=\left\lfloor 2^{d_b-d_v}U_v/(P_b/P_v)\right\rfloor
 \ \ge\ m_{k'},
$$
because the expression inside the floor is $G_v/(\theta_b2^{-j'})$. All steps after the first in this compression are pure divisions. Surplus slots can be ignored at the cut, allowing a restart with precisely the target multiplicity. This proves positivity at every finite horizon with $K=1$.

### 5.2 An actual computable selector on these examples (extra argument)

Merely setting the terminal slot of every block to zero would be wrong: the incoming slot computed for the next block need not equal zero. The following additional spacing condition, imposed **while choosing** each next cut, fixes that issue. This argument uses the alignment mechanism in [the released construction, §2](https://github.com/effacermonexistence/rcc-lean/blob/v1.8.0/sustainable/EFFECTIVE.md) but charges only those alignment losses that can actually occur.

For $a>0$ let $c=a+j-2$, where the forward slot count $U_c$ has **not** lost normalized mass by divisibility. For $a=0$ let $c=8$ and enforce $b$ sufficiently late that no saturation has happened through 8. Then $G_c>0.665$ by the initial-block estimate. Always insist $d_c<d_b$. Impose also
$$
 T=P_b/P_c\ \ge U_c,\qquad
 U_c/T<\tfrac14(2^{-k-7}/N_k)\quad(a>0),
$$
and $U_c/T<1/100$ for the initial block. These are attainable since $b$ can be arbitrarily late, $d_c$ is independent of $b$ once $b$ is sufficiently large, and the rotation tests admit arbitrarily late hits. Choose parameters so that (9) is less than **half** of (7). With $p_i=\theta_i w_i$, $v'=m_{k'}$ and $R_i=2^{d_b-d_i}$, this ensures
$$
 v'p_b+\sum_{\substack{c<i<b\\R_i>1}}p_i+U_c/T\ \le\ U_c p_c .
\tag{10}
$$
Indeed the sum through pre-saturation is bounded by exactly the geometric and cap sums in (9), **without** requiring the factor $2/3$ in (2). At the initial block this sum from $i>8$ is at most $2^{-8}+2^{-9}/10$, and $T_b<0.59$.

Inside the interval of $U_c R_c$ integer addresses, enumerate the $T$ suffixes from $c$ through $b$ in lexicographic order. Give each $v'$ consecutive cells, first aligning the cursor upwards to the grid $R_i$ at the first differing deadline $i$ from its predecessor, then bumping to the next $R_c$ row if the interval would straddle that row. The first interval starts at zero. Since $v'T\le U_c R_c$ and $T\ge U_c$, $v'\le R_c$. Every alignment is retained by later row bumps. In units of $p_b/T=P_c/2^{d_b}$ per cell, assignments cost $v'p_b$, alignments cost at most the restricted sum in (10) (at most $P_i/P_c$ transitions at each $i$, **zero** waste for $R_i=1$), and row bumps through a first attempted overflow cost at most $U_c v' p_b/T\le U_c/T$. At most $U_c$ such bumps are possible because a cursor inside the array rounds to at most its aligned end and each bump passes a distinct boundary. Inequality (10) excludes even that first overflow.

The incoming slot $s_c$ is the row and does not depend on the choice of terminal offset $s_b<v'$. The early segment from $a$ to $c$ uses backward Euclidean division of $x_i U_{i+1}+s_{i+1}$ by $r_i$, yielding parent slot $s_i$ and packet remainder. This is in range by the forward capacity inequalities. Thus **the entire block's incoming slot $s_a$ depends only on the block's source digits**, independently of $s_b$. Compute $s_b$ from the *next* block, then transmit the current block. At $a=0$ the incoming slot is forced. The decoder inverts the early divisions online and reads the aligned address prefixes thereafter: suffixes differing by deadline $i$ cannot occupy the same $R_i$ cell group. At the cut it recovers the full suffix and the offset, which is exactly the next block's incoming slot. All tables are finite, the cut searches terminate, and one additional block of lookahead suffices. This proves effective selection on the constructed calendars by hand, not on arbitrary feasible calendars. No moderate time or memory bound is suggested.

### 5.3 Two choices of parameters with different consequences

**(i) Sharp power.** Let $\ell_k=0$, $A_L=2L+12$, and choose favorable $j_k$ large enough that $N_k=2^{(L+1)j_k-3k-A_L}$ is a positive integer. Then (7) is at least $2^{2k+A_L-7}2^{-(L+1)j_k}$, more than twice (9). For every fixed $0<p<L+1$, the cuts alone contribute at least
$$
 N_k 2^{-p j_k}=2^{(L+1-p)j_k-3k-A_L}
$$
at level $k$, tending to infinity because $j_k\ge k^2$. This **one** computable schedule has $K=1$ indefinitely and divergent power sums for every such $p$, while (6) forces convergence at $p=L+1$. For $L=1$ this distinguishes $p=1$ from 2 even with no upward jump larger than one.

**(ii) The endpoint run penalty fails.** Take $L=1$, $\ell_k=\lfloor j_k/2\rfloor$, $N_k=\lceil 2^{j_k}/j_k\rceil$, $j_k\ge2^k$, increasing $j_k$ further as needed for (9) to be below half of (7). This is possible since the ratio of (9) to (7) is $O(2^k2^{-j_k/2}/j_k)$. Each of the $N_k$ initial plateaus has at least $j_k/2$ vertices, so the total $W$ diverges. Yet within a block, the minimum of the two nondecreasing terms of (8) is nondecreasing, then the terminal descent takes over. Each height $n\ge j_k$ has at most two runs in the block. Hence
$$
 B_1\le O(1)+2\sum_k N_k\sum_{n\ge j_k}2^{-n}
 \le O(1)+8\sum_k 1/j_k<\infty .
$$
Splitting a run at a cut can only enlarge this upper bound. In particular ordinary total variation of $2^{-g}$ is also finite. The same construction handles every fixed run multiplier $f(n)=O((1+n)^s)$, $0\le s<1$, at exponent 1: the resulting per-level bound is $O(j_k^{s-1})$, summable. More generally for any given nonnegative $f(n)=o(n)$ choose $j_k$ large enough that $f(n)\le2^{-k}n$ for every $n\ge j_k$; then the level charge is $O(2^{-k})$. This last choice need not be effective without sufficient data on $f$. Thus no such endpoint penalty can universally replace $B$ even if the power of $K$ in front of it is changed. The argument does not settle a multiplier of order $n$ or larger at the endpoint.

## 6. Check against the supplied Korean audit

I inspected §1 of **RCC-Independent-Audit.ko.md** after reconstructing Sections 1–4 and the counterexample idea above. The audit uses the **forward** rather than backward ledger. Its proof is sound, including the following details.

1. With $x_i=U_i$, $z_i=G_i$, $y_i=2^jG_i$, the forward residual $e_i=2x_i-b_ix_{i+1}$ is in $\{0,1,2\}$. At a return over $r$ flat steps expansion of $2x_i=b_ix_{i+1}+e_i$ gives exactly the audit's sum. Its upper bound is valid termwise: $P_{i+s}/P_i<3\cdot2^s$, $e_{i+s}\le2$. Its left side cannot vanish or be negative since $2^r\ne3^a$ and the right side is nonnegative. The return estimate and cutoff are thus uniform.
2. In the audit's orientation identical factor/error records imply that $3^a$ divides the **start** difference. Its choice $\ell=\lceil\log_2(24M)\rceil$ gives $3^a>2^\ell/3\ge8M$, exceeding the possible difference. My Section 2 uses the dual divisibility of the **end** difference by $2^\ell$ and binary errors. Both are legitimate.
3. The extra $+\varepsilon$ in the audit's entropy exponent accounts for two nonzero error symbols. In $R$ consecutive vertices there are $R-\ell$ starts of complete $\ell$-edge words. When both the sparse count and $\ell$ are at most $R/4$, at least $R/2$ start positions are dense, and each edge is charged at most $\ell$ times. Its density conclusion follows. The geometric series over bands is finite uniformly because of the strictly positive scale exponent. Bounded small scales follow from a uniform upper bound on zero-loss length, not an assumption that every short segment loses mass.
4. The audit counts runs on $0,\ldots,h$ instead of the possibly narrower $1,\ldots,h$. Its bill includes at most one additional unit and its run sum differs by at most one. Because $K\ge1$, both conventions imply the requested bound. Charging vertices rather than only internal edges is essential for singleton runs.
5. The audit's finite monotone tests do not test nonmonotone universality. The hand argument, not those tests, establishes that extension. The free parameter in its own spacing argument already permits the powers in (3); this refinement should not be advertised as an independent foundational discovery.

## 7. Reduction attempts and priority

The target is $\exists C\,\forall g\,\forall h$ for the stated **full** source, $g$ nondecreasing, integral, $g(0)=0$, with pathwise exact, every-deadline decoding, arbitrary anticipatory encoders and no distributional or effectiveness restriction. A result about one $g$, one limiting ratio, one computability class, or one terminal deadline does not supply that assertion.

| Prior route, inspected source | Reduction attempted | What is still missing |
|---|---|---|
| [Nairne, §§3–4, Theorems 5 and 8](https://arxiv.org/pdf/2204.03983#page=8) | The simultaneous branch-event operator is $x\mapsto\lceil p x/p'\rceil$. Applying these operators to $1$ in **reverse** order with $p=b_i,p'=r_i$ is precisely $u_0$. Pure binary steps are target-only events; a power-of-two denominator may be split into successive ceiling halves. | An operator identity is not a growth theorem. The critical irrational case of Theorem 8, p. 16, finds a later larger integer and iterates, with no uniform finite density; its regular event list is not every reversed irregular prefix. Even $h=2,g=0$ has $(1,2),(3,2)$: forward ceilings from 1 give 2, backward give 1. |
| [Balka–Keleti, Theorem 7.7](https://arxiv.org/pdf/2308.02639#page=16); [Gáspár, Theorem 1.4](https://arxiv.org/pdf/2608.16471#page=1) | Strongly separated binary and ternary Cantor sets with ratios $1/4,1/9$ have dimension $1/2$. In prefix metrics $4^{-n},9^{-m}$ the bounded-extra infinite decoder is Lipschitz on used addresses: an agreed length $n$ fixes at least $\lfloor(n-O(1))\log_3 2\rfloor$ ternary digits. Close its domain by continuity and retract all addresses by fixing an arbitrary valid continuation at the first missing child, preserving common prefixes. Conversely a Lipschitz onto map needs only $n+O(1)$ bits to determine $\lfloor n\log_3 2\rfloor$ ternary digits and any preimage serves an anticipatory sender. These metrics are bi-Lipschitz to the corresponding strongly separated realizations by the first different symbol. | The ratios are incommensurable, giving the constant-budget obstruction for $g=0$ already. Neither statement estimates finite distortion at every truncation or prescribes all nonstationary moduli. The passage from uniformly bounded finite budgets to a coherent infinite decoder can use compactness and makes no rate claim. |
| [Barmpalias–Lewis-Pye, Definitions 2.6–2.8 and Theorem 2.9](https://arxiv.org/pdf/1710.02092#page=12); [Shen, §§2 and 4](https://arxiv.org/pdf/2304.04852#page=5) | Give each nonroot source prefix a request of length $B+d_i$ for a $B$-bit preamble. In the regular regime lengths strictly increase. The total request weight is $2^{-B}\sum_i\theta_i w_i$. Nonempty allocations with nested extension and sibling disjointness give exactly timely finite choices by selecting a leaf code; used prefixes of a code give such sets. Taking $B=\lceil\log_2\max(1,\sum_i\theta_iw_i)\rceil$ gives the upper bound up to a factor 2. For repeated deadlines group equal-length requests by their last required refinement. | The layered theorem is sufficient, not a necessary mass bound for all trees. The binary identity code costs one slot at every depth but each level has weight one. Even the fixed ternary tree at $h=2,g=0$ uses one slot with total request weight $1/2+3/4>1$. Shen's compactness argument supplies no quantitative converse. |
| [Barmpalias–Lewis-Pye, Theorem 1.1](https://arxiv.org/pdf/1606.07910#page=3); [Barmpalias et al., matching lower Theorem 1.1](https://arxiv.org/pdf/1602.07113#page=2) | Substitute oracle use $\ell_i=i+g(i)+B$: the corresponding series is exactly $2^{-B}\sum2^{-g(i)}$. | Randomness of the representing oracle, a computable procedure, binary source and infinitary quantifiers are material. The divergence obstruction does not exclude every nonrandom, noncomputable, anticipatory controller, much less yield the finite prefactor. |
| [Lim–Ziegler, Theorem 24](https://arxiv.org/pdf/2002.04005#page=25) | Equip the source with prefix distance $2^{-i}$ for common prefix length $i$. Covering entropy at depth $i$ is $\lceil\log_2 P_i\rceil=i+O(1)$. A partial binary representation with prescribed modulus $B+d_i$ gives a timely decoder, and conversely on used codes. | The theorem supplies representations controlled by entropy at selected scales under linear or polynomial comparisons. $i+O(1)$, $i+\lceil\log_2(i+1)\rceil$ and $i+2\lceil\log_2(i+1)\rceil$ have the same linear order and very different costs. |
| [Shift embeddings, Lemma 4.5](https://arxiv.org/pdf/1201.0700#page=10) | The source's ternary-event indicator is a rotation coding with at most $n+1$ length-$n$ factors as proved above. Closing its translates and marking free output digits gives at least $P_n$ and at most $3(n+1)2^n$ words, so entropy is $\log 2$, exactly critical for a binary full shift. | Strict entropy slack is absent. Shift-equivariance and fixed anticipation are not the allowed general finite encoder. Factor complexity is an ingredient, not the resulting weighted estimate. |
| [Shayevitz–Meron–Feder–Zamir](https://arxiv.org/pdf/1012.4225#page=1) | Remove unary positions: ternary symbol $k$ is due at $n_k=\lceil k\log_2 3\rceil$. Thus the real constraint is $B+n_k+g(n_k)$ available bits there, while the sender may have all subsequent symbols. | Delay measured in source clocks with a sequential encoder and memoryless-source redundancy is a different constraint; even a strict decoding delay does not impose these prescribed deterministic bit counts for every input. |
| [Classical zero-error coloring framework, §1](https://arxiv.org/pdf/1308.4283#page=2) | For each fixed assignment of wire packets to whole words, connect two source words when there is a deadline at which packets agree and the due symbol differs. A valid preamble is precisely a proper coloring; minimize the chromatic number over packet assignments. | This is an exact reformulation, not an estimate of the optimization. One terminal confusability graph instead gives $K\ge\lceil P_h/2^{d_h}\rceil=1$, losing all intermediate conflicts. |
| [Two-logarithm separation](https://arxiv.org/pdf/1707.07519#page=4) | The numerical substitution is given in Section 2 and supplies the polynomial short-return exclusion. | It says nothing by itself about record multiplicity, entropy, boundary charges or a scheduled coding law. |

**A further failed reduction.** Even granting the entire *unweighted* linear conclusion $K_t(0)\asymp1+t$, truncation and prepaying the first $g(t)$ extra bits give only $K_h(g)\ge\max_{t\le h}2^{-g(t)}K_t(0)$. At $g(t)=\lceil\log_2(t+1)\rceil$ this is bounded, whereas $W\gtrsim\log h$. The missing operation is accumulation of loss across levels. The full **local** lemma of the unweighted proof is materially stronger than its global conclusion.

**Priority disposition.** The recurrence and upper bound are elementary or immediate consequences of known techniques (N0–N2, high confidence). The uniform lower estimate is a plausible N4 candidate relative to the sources examined (high confidence in the hand mathematics, limited confidence in priority). The $1/2$ run estimate is N2 relative to the released flat lemma plus the raw packet recurrence, not a second independent discovery; (3) is at most N3 on this evidence. The extra bounded-slope proposition and constructions in Sections 4–5 are **unformalized candidate extensions**, a nontrivial synthesis (N3) pending separate priority review. They do not establish a new general selector theorem. The literature search is bounded: direct theorem statements and selected proof passages were checked rather than all subsequent citations or unpublished work. Direct access to the Oxford thesis and the original journal DOI for Matveev failed in the browser; the cited Nairne paper and real-form statement were accessible. No priority claim relies on a negative search.

## 8. Reproducible finite challenges

The following standalone Python 3 script was run independently of the attachment's tests. The ceiling/floor threshold and (1) are exact integer assertions; displayed maxima are floating-point diagnostics, not universal estimates. The triangle check is a smaller empirical example, not the asymptotic spacing proof. No experiment here certifies the infinite construction.

```python
from fractions import Fraction as Q
def widths(h):
 P=[1]
 for i in range(1,h+1):
  p=P[-1]
  P.append(p*3 if p*3<=1<<i else p)
 return P
def check(H):
 P=widths(H)
 ns=[0]*3;mx=[0,0,0,0]; ex=[None]*4
 def run(g):
  h=len(g)-1
  if h==H:
   ns[0]+=1
   k=1; weighted=P[h]*2**(H+3-h-g[h]); W=0; B=0
   for i in range(h-1,-1,-1):
    r=1<<(g[i+1]+1-g[i]); b=P[i+1]//P[i]
    e=((-b*k)%r)
    w=8>>g[i+1]; W+=w
    B+=2**(-g[i+1]/2) if (i==0 or g[i]!=g[i+1]) else 0
    weighted+=P[i]*(1<<(H+3-i-g[i]))*e//r
    k=(b*k+e)//r
   assert weighted==k*(1<<(H+3))
   prev,now=k-1,k
   for i in range(h):
    r=1<<(g[i+1]+1-g[i]); b=P[i+1]//P[i]
    prev,now=r*prev//b,r*now//b
   assert prev==0 and now>0
   ratios=[(W+8)/(8*k),W/(8*(k+k**.5*B)),sum(4.**(-i) for i in g[1:])/k**2 if all(y<=x+1 for x,y in zip(g,g[1:])) else 0,(W+8)/(8*k) if sorted(g)==g else 0]
   ns[1]+=ratios[2]>0;ns[2]+=ratios[3]>0
   for i,v in enumerate(ratios):
    if v>mx[i]:mx[i]=v;ex[i]=(g,k,W)
   return
  for j in range(max(g[-1]-1,0),4):run(g+[j])
 run([0]);print(ns,mx,ex)
check(9)
def triangle(m,n):
 p=1; cuts=[0]; i=0; prev=Q(1,1);g=[0]
 for j in range(1,n+1):
  st=i
  while True:
   i+=1
   if 3*p<=1<<i:p*=3
   if i-st<24:continue
   t=Q(p,1<<i)
   if Q(4,m*m)<prev-t<Q(8,m*m): break
  cuts.append(i);prev=t
  g.extend(min(x-st,i-x) for x in range(st+1,i+1))
 P=widths(i); u=m; k=1
 for s in range(i):
  u=(u<<(1+g[s+1]-g[s]))//(P[s+1]//P[s]); assert u>0
  if s+1 in cuts:assert u>=m
 for s in range(i-1,-1,-1):
  r=1<<(g[s+1]+1-g[s]); k=(k*(P[s+1]//P[s])+r-1)//r
 print(m,n,cuts[:7],cuts[-1],u,k, sum(2.**(-x) for x in g[1:]))
triangle(27,48)
```

Observed counts: 29,524 calendars at horizon 9 (4,181 with bounded unit ascent; 220 monotone). Maxima in script order: 7.75, 2.1, 5.8125, 7.0. In the 48-cut run the first cuts were 0, 149, 298, 447, 596, 745, 810; the horizon was 3,540. The forward run started and ended with 27 slots. The exact least preamble was 9 and the bill excluding the initial unit was approximately 144.

