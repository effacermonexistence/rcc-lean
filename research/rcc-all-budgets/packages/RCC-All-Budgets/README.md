# Static cuts for exact adaptive read depth with any number of lies

**A closed classification for non-repeating binary decisions without mixed triple collisions**  
Ben Bae · Lua (AI collaborator) · Omar AGI · RCC research

[한국어](REPORT.ko.md) · [Prior-art and priority](REDUCTIONS.md) · [RSI application](RSI.md) · [Reader and lab](TOOL.md) · [Lean index](INDEX.md) · [Replay](VERIFY.md)

## Abstract

The reader must determine one bit, not the hidden world. It has a fixed inventory of tests and may use each coordinate once. An adversary may alter at most $b$ replies and visibly erase at most $h$ others. We give necessary and sufficient conditions for **every** read budget in a structured class. They use no decision-tree search. In every test, any response shared by worlds with opposite answers must be shared by exactly those two worlds. Within-answer coincidences of arbitrary size are allowed.

The worst-case optimum is a distance floor plus the maximum of explicit single-center charges and a zero-or-one two-sided surcharge. At positive extra depth one need not solve the two-sided problem. The rule is constructive: split every currently deadline-tight pair in a single query; any unused coordinate satisfying this requirement works from a certified history. We reduce two previous special cases to the general result and give a counterexample to extrapolation beyond the hypothesis. We also isolate a separate enforcement premise needed to carry such a reader through successive updates.

## 1. Problem and scope

Use a finite test inventory $S$, normal symbols $c_i(x)$ and target $v(x)\in\{0,1\}$ in a fixed world $x$. We write $x\perp y$ for opposite targets. Assume both targets occur; a constant target needs zero queries. A policy observes only past replies, not future damage locations. It returns the target with zero error for every admissible transcript. One ordinary substitution may be any symbol. The erasure marker is separate. Both count as reads. Budgets are totals over one decision. Repeated partitions on **different** physical coordinates are allowed; retrying one coordinate is not. The unit is a complete reply, not a bit, second, token or joule.

**Hypothesis H.** In any column, if $x\perp y$ agree then no third distinct world has their symbol. Equivalently every fiber is either monochromatic or a single opposite pair. This is the mixed-triple-zero class of the [previous study](https://github.com/effacermonexistence/rcc-lean/tree/50daaa504c4886213258b4baf5a3afcf666e6df9/research/rcc-inverse-design). Injectivity within each label implies H but is stronger. All conditions below are finite checks on a finite input. The Lean development allows arbitrary world types, using finite rival lists and arbitrary predicates for the two sides.

Write $D_{xy}$ for Hamming distance in whole records, $d=2b+h+1$ and $Q^*$ for the minimum worst-case number of reads, infinite if impossible.

**Distance test P:** $D_{xy}\ge d$ whenever $x\perp y$. Failure means $Q^*=\infty$ even with adaptive ordering. This static condition is [inherited](proof/Static.lean#L51). Reading every site works when P holds. It is not proposed as a new result.

## 2. Exact price of a deadline

### 2.1 A center versus a set of rivals

Fix $x$ and a set $T$ of $k+1$ distinct opposite-label rivals. Let:

- $M$: number of sites where $x$ differs from **every** rival in $T$.
- $A$: number of those $M$ sites where the rivals do not all give the same answer.
- $U=\max(0,A-h,M-b-h)$.

For $k\ge1$ define

$$f(x,T)=\left\lceil\frac{(b+1-U)_+}{k}\right\rceil,\qquad z_+=\max(z,0).$$

Let $F$ be the maximum over all such centers and sets, with empty maximum zero. In [the source](proof/Rivals.lean) the first rival is named $y$ and `T` denotes only the remaining tail, so Lean's `T.length` is $k$. For a singleton ($k=0$) use P instead of division.

### 2.2 The opening surcharge

For any two opposite subsets $L,R$, **each of size at least two**, keep the tests on which their two images are disjoint. On that restricted set let $J$ be the total, $V$ the number nonconstant on $L$, $W$ the number nonconstant on $R$, and $N$ the number nonconstant on both. Call this rectangle blocked if

$$J\le2b+h,\qquad V\le b+h,\qquad W\le b+h,\qquad N\le h.$$

Set $\delta=1$ if any such rectangle is blocked and zero otherwise. Its value need not be computed when $F>0$. Singleton sides have already been charged in §2.1.

### 2.3 Main theorem

For H and P, with both labels present,

$$\boxed{Q^*=2b+h+1+\max(F,\delta).}$$

Equivalently, after P, a budget $m=d+r$, $r\ge0$, suffices **iff**:

1. For every $x,T$ with $kr\le b$,

$$ A+kr>b+h\qquad\text{or}\qquad M+kr>2b+h.$$

2. If $r=0$, no two-sided rectangle is blocked.

For $k=0$, rule 1 itself recovers P. The surcharge lies between 0 and $b+1$, inclusive. [All budgets](proof/AllDepth.lean#L139) · [fee inversion](proof/Price.lean#L11) · [optimum](proof/Price.lean#L79) · [global law](proof/Price.lean#L90). The kernel statement uses the least upper bound `leastFee` of the pointwise charges, including the implication at zero, rather than a maximum over an explicitly materialized table. This is a static predicate. The maximum above is its finite-table reading.

For a constrained design, quantify over the admissible panels. [Depth.inverse](proof/Price.lean#L96) characterizes existence directly in terms of P, the caps and the charge envelope. It assumes H for the panels admitted into this search. The problem of optimizing arbitrary installation costs can remain combinatorial.

## 3. Why the formula is necessary

**Single center.** Suppose the two inequalities both fail for one $x,T$, $kr\le b$. Try to preserve $x$ against its rivals. Whenever possible reply as $x$ and at least one rival simultaneously. On an outside test where all rivals agree, imitate that answer while $x$ can absorb a lie. Erase other outside tests as long as possible, then tell the center's truth. The two failed inequalities ensure this does not spend too much.

In detail, let $p$ count replies matching the center, $o$ count the ones among those that match no rival, $H'$ denote unused erasures, and $\ell_z$ the mismatch count for world $z$. Keep

$$o+kr\le b,\quad A_{\rm rem}+o+kr\le H'+b,\quad
 M_{\rm rem}+o+kr+\ell_x\le H'+2b.$$

The total loss over all rivals is at most $kp+o$. For $p\le b+r+1$ this is strictly below $(k+1)(b+1)$, so some opponent is still live. But the residual two-world bound requires $p\le r+\ell_y\le r+b$ for every live rival $y$. The policy cannot stop while either label remains possible and cannot make the next guaranteed step indefinitely. This argument does not require H. [Induction](proof/TailLower.lean#L15) · [necessary cut](proof/TailLower.lean#L69).

**Two-sided.** At deadline $d$, every opposite pair initially needs separation. Suppose an adversary has kept all worlds in $L$ and $R$ viable, spending uniform losses within each side, and every cross pair remains tight. A winning policy must next separate the two sides. Such a test can be neutralized with a marked hole, a lie charged to $L$ if $R$ is constant, or a lie charged to $R$ if $L$ is constant. These are the only needed slots. The four inequalities in §2.2 are precisely the capacitated matching tests for this allocation. [Slot exchange](proof/Rectangle.lean#L50) proves a valid allocation remains after any separating choice. [Jam adversary](proof/BoundaryLower.lean#L7) then defeats the deadline, with no use of H.

## 4. Why the conditions suffice

After $t$ ordinary replies, a pair is **tight** if it is opposite, both worlds have losses at most $b$ and

$$ t=r+\ell_x+\ell_y.$$

Maintain $t\le r+\ell_x+\ell_y$ on every live opposite pair. The initial inequality holds. It is necessary at the prescribed deadline by the [residual ambiguity bound](proof/ReadGame.lean#L71). A query failing to split a tight pair allows a common reply and breaks the deadline. Conversely splitting all tight pairs keeps the inequality true because an ordinary reply then charges at least one endpoint. New live worlds cannot appear. Erasures leave $t$ unchanged.

If there are no tight pairs, choose any available site while a decision is pending. Otherwise the tight pairs form a rectangle: in each label they are exactly the live worlds of minimum loss on that side. Indeed, crossing any two tight pairs and applying the maintained inequality to the two cross-pairs forces equal side losses. [Crossing lemma](proof/BoundaryLower.lean#L54).

**One side is a singleton.** Fix that center. For any $k+1$ tight rivals let $L_T$ be their sum of losses. A center-matching ordinary reply must disagree with at least $k$ rivals by H. Thus $kt\le L_T+k\ell_x$. Substituting $t=r+\ell_x+\ell_y$ and equal rival losses gives $kr\le\ell_y\le b$. One of these strict inequalities is preserved for that set:

$$H'+b+kt<A_{\rm rem}+L_T+k\ell_x+kr,$$
$$H'+2b+kt<M_{\rm rem}+L_T+(k+1)\ell_x+kr.$$

A mixed outside test incurs one further unit even if the center is missed; for an arbitrary outside test one extra copy of the center loss gives the required charge. Marked omissions consume at most one witness. Substitution at tightness leaves at least one unused test splitting the entire star. [Charges](proof/Bank.lean#L9) · [persistence](proof/Bank.lean#L63) · [nonempty discriminator](proof/Bank.lean#L91). Even with infinitely many rivals a blocked finite inventory has a finite witness [by choosing a rival per unused site](proof/AllDepth.lean#L14).

**Both sides have at least two members.** If all the edges are tight after an ordinary reply, every edge had at least one endpoint matching that reply, or it would have violated the previous inequality. Hence one shore matched in its entirety. By H no vertex on the other shore could have matched too. So every edge was already tight before this step. Such a rectangle cannot first arise at positive slack, because no edge was initially tight. At zero slack an obstruction on the remaining coordinates could be extended backwards with a slot for the just-spent lie or erasure, contradicting initial non-blockage. [Backward transfer](proof/BoundaryUpper.lean#L34) · [selection](proof/AllDepth.lean#L81).

By the deadline there are at least $2b+1+r$ ordinary responses, impossible for a live opposite pair. This proves attainability. In fact [every permitted coordinate is winning](proof/Statistics.lean#L74) at a reachable certified active state, not just one lucky tie-break. This statement uses the maintained invariants; an arbitrary off-policy transcript need not satisfy them.

## 5. Compression and previous candidates

Under H the center-agreement sets of distinct rivals are disjoint. Thus

$$M=|S|-\sum_{y\in T}(|S|-D_{xy}).$$

For at least two rivals let $J_T$ count sites where all rivals agree. Such sites necessarily separate them from the center. Therefore $A=M-J_T$ and $U=(M-h-\min(b,J_T))_+$. [Agreement identity](proof/Histogram.lean#L67) · [compressed fee](proof/Statistics.lean#L47). The only additional group statistic beyond cross distances at positive slack is rival unanimity, not the full time history. This does not imply that pairwise distances always determine $J_T$.

**Injective within each label.** Here $J_T=0$. At each center sort agreement counts with opposite worlds in descending order, and use only the largest $k+1$ counts for each cardinality. This maximizes the surcharge. The zero-slack condition reduces to at least $h+1$ columns separating every opposite pair (also implied by the other tests in the single-world-side case). [Matching law](proof/MatchingDepth.lean#L13) · [all matching depths](proof/MatchingDepth.lean#L44). The extremal prefix selection after sorting is an elementary finite sum comparison; Lean quantifies over the equivalent subsets.

- At $r=b>0$, only $k=0,1$ can bind. The previous three-world disjunction is exactly this specialization. [Formal recovery](proof/MatchingDepth.lean#L65).
- At $b=1,r=0$ in the matching case one needs the global opening and the worst set of all rivals per center. This is exactly the previous opening count. At $r=1$ use the pair of rivals. At $r=2$ distance is sufficient. [Formal recovery](proof/MatchingDepth.lean#L58).
- For general $b$ these two earlier cases did not settle the intervening depths. See [prior-art reductions](REDUCTIONS.md). A fresh formalization is not a historical priority certificate.

## 6. A physical-layout model, not a hardware claim

In the inherited excitable ring, one *read* is one whole aligned circuit of firing bits from one site. Nonempty pulse trains move in one direction and have at least two nonfiring ticks after each firing. Sign determines the target. The table is fixed across reads. For a divisor basis, [RingPrice.law](proof/ResiduePrice.lean#L129) translates all rival-set cuts to keeping enough sites outside unions of doubled residue classes. The same center realizes the necessary rival shifts. The converse uses one basis modulus common to all rivals of that center.

Use $N=27$ cells, sites 0 through 11. Modulus three suffices; each class contains four sites. Cross distance is eight. The design is feasible iff $2b+h+1\le8$. For feasible budgets

$$Q^*=2b+h+1+\max\{\lfloor b/2\rfloor+1,\ (b+1-(4-h)_+)_+\}.$$

Three classes force $2r>b$; two leave at least four outsiders and require $4+r>b+h$ only when $r\le b$. [All integer budgets for this panel](proof/PriceThree.lean#L103). With one marked omission:

| Lies allowed | Base | Extra | Optimal reads |
|---:|---:|---:|---:|
| 0 | 2 | 1 | 3 |
| 1 | 4 | 1 | 5 |
| 2 | 6 | 2 | 8 |
| 3 | 8 | 2 | 10 |
| 4 or more | ≥10 | — | Impossible |

[Lean milestones](proof/PriceThree.lean#L130). The [lab](Lab.html) uses a six-world spacing-three subproblem relabeled as a decision gate. It is not an empirical RSI experiment. The full-ring result uses all legal trains.

## 7. Exact boundary

For nonconstant binary tables outside H the static lower bound survives. It need not be attainable: three tests of three individual exceptions against a background require all three reads even with no lies, whereas unguarded extrapolation predicts two. [Counterexample](proof/LimitsAll.lean#L57). For a distinct-site panel, [allTables](proof/LimitsAll.lean#L43) and [interval](proof/LimitsAll.lean#L27) give exact tests at every depth via the inherited complete-sheet decision problem, with a new lower endpoint. No claim of a static solution for arbitrary unrestricted tables. Constant labels cost zero. Overlapping action sets do not automatically inherit the binary formula.

[Versioned RSI use](RSI.md) distinguishes a correct target decision from safe execution. [Verify](VERIFY.md) separates machine proofs, direct game searches, and implementation tests.
