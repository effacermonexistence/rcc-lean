# RCC Theory Atlas · What can be inferred, and what can be switched?

**Ben Bae · Lua (AI collaborator) · Omar AGI**  
[한국어 보고서](REPORT.ko.md) · [Source map](SOURCES.md) · [Offline lab](Sandbox.html) · [Lean index](INDEX.md) · [Verification](DATA.md)

## Abstract

We extract testable propositions from the nine texts under [Theory](https://www.effacermonexistence.com/talek-1) and fifteen linked essays. There are two distinct problems. **Identification:** do equal observations imply equal answers? **Dynamics:** does a local stability condition survive changes of the update rule? One observation can determine an action without determining the world. Conversely, an entire infinite observation sequence can fail to identify even the sign of a coefficient. For one pair of positive two-layer updates we prove the sharp minimum residence time for a uniform bound over all switching schedules. We combine it with a previous interruption theorem and exhibit different feasibility frontiers with and without priority intervention.

These are exact results about the stated models, including counterexamples. The original texts do not uniquely determine those models. The units of residence, observation and exposure below are explicit choices. No physical or cognitive data were fitted.

## 1. What a reading permits

Write $p:X\to V$ for available evidence and $g:X\to Y$ for the target. A decoder exists on the image of p exactly when

$$
p(x)=p(y)\ \Longrightarrow\ g(x)=g(y).
$$

Necessity follows by applying the decoder; for sufficiency choose the common answer on each fiber. A total decoder may also need a default off the image. The [Boolean controller formulation](proof/Reading.lean#L12) uses nonempty X; this is an existence result, not an efficient algorithm. A collision of distinct states prevents *some* tasks, not every task. The [finite countermodel](proof/Reading.lean#L64) hides both an internal and an external bit, lacks a complete decoder and always answers, correctly, on a public bit. It does not imply immunity on the hidden task. Nor do these four proxies force seven behaviors to occur on every run.

The [OUFT reading](proof/Cosmos.lean#L23) orders records by deterministic decoding: the pair of readings is the least record retaining both, up to mutual decoding. It can still hide another bit. A derived feature of a view cannot help, whereas two different views can resolve a task [together](proof/Reading.lean#L44). The raw record must include all usable history: swapping two bits reveals the hidden one on a second sample [in this example](proof/Projection.lean#L70). Proper containment alone does not imply loss: prefix a fixed coordinate to a sequence and drop it to decode. This differs from a nonidentity idempotent projection, which identifies x with its image.

For [ISEI](proof/Mind.lean#L189), use the entire input-to-profile response function as g. If each cue has a representative state, behavioral restoration is possible exactly when states with the same cue agree after **every finite input word**, including the empty word. In [TDR](proof/Cosmos.lean#L115), at fixed environment, reward and perturbation, put $J=H\circ G$. Requiring both the direct update F and the composite $F\circ J$ to describe the same step for every state forces $J=\mathrm{id}$ if F is injective. Reading them as two different operations removes that requirement. A complete reset used as the only cue cannot preserve different future profiles [across restart](proof/Reading.lean#L94).

## 2. What the growth curve hides

[UCEQ](https://www.effacermonexistence.com/uceq-1) multiplies an envelope by a sine. For natural exponents, positive integer sample times and a rational positive exponential base below one, exponential decay dominates any fixed power [on the quarter-turn grid](proof/Motion.lean#L137). With exponent one and phase $\pi t/2$, both $t\sin(\pi t/2)$ and $t2^t\sin(\pi t/2)$ have arbitrarily late large excursions of both signs and exact zeros. The sign of the exponential coefficient does not alone determine plateau or positive divergence of the full signal.

[UCT](https://www.effacermonexistence.com/uceq-1-3) has a shifted sine and variable fields. For positive E, nonnegative B, the signal $E(1+B\sin\theta)$ is positive for **all** allowed phases containing both extrema exactly when $B<1$. All independently allowed successive phase pairs give strict increase exactly when $E(1+B)<E'(1-B')$. The [integer proofs](proof/Motion.lean#L174) use a positive common denominator and four phases. Even dropping modulation entirely, $t^2 p_t^t$ with $p_t=16$ on odd t and 2 otherwise tends to positive infinity while falling at every odd step from 3 onward [in this family](proof/Motion.lean#L225).

A separate ambiguity is **structural**, not noise. With unit amplitude and no modulation, for integer $t\ge2$,

$$
(\alpha,k)\longmapsto(\alpha+t b,\ k-b\log t)
\quad\text{preserves}\quad t^\alpha e^{kt}.
$$

This follows by cancelling $t^{tb}$; [Lean](proof/Ambiguity.lean#L20) checks the cross-products for natural b and exponents and rational exponential bases, read with nonzero denominators. The choices $(t,\log t)$ and $(3t,-\log t)$ both give $t^{2t}$. The infinite integer sequences coincide, so neither a [perfect classifier](proof/Ambiguity.lean#L64) nor a [full non-regressing repair](proof/Ambiguity.lean#L76) of the specified false-to-true rule exists. An independent reading of $\alpha(2)$ separates these two possibilities. This does not cover a family that already stipulates the sign. In the separate [harmonic inverse problem](proof/Fit.lean#L95), the sampled frequencies indexed by 1 and 5 alias; restricting to the two representatives 1 and 3 makes samples 1 and 3 sufficient for exact noiseless recovery under the specified amplitude and damping grid. Any single fixed sample is inadequate.

## 3. When two safe-looking versions do not compose

**Model choice.** For [DLCA-U §5](https://www.effacermonexistence.com/dlca-u) add synchronous discrete linear propagation of two nonnegative deviations. Write $L=m^{-1}\left(\begin{smallmatrix}a&u\\v&d\end{smallmatrix}\right)$ with nonnegative integer entries in the numerator and $a,d<m$. Then

$$
\exists w>0:\ Lw<w
\quad\Longleftrightarrow\quad
uv<(m-a)(m-d).
$$

[Proof](proof/Mind.lean#L24). Multiply the two strict inequalities for necessity. For sufficiency use $w=(m-d+u,m-a+v)$: both components of $m(w-Lw)$ equal the right-hand product minus the left-hand product. This gives a fixed positive ray at equality and a growing direction above it. Dividing by $m^2$ and substituting $u/m=\varepsilon b$, $v/m=\varepsilon e$, with positive b,e and nonnegative coupling, recovers the text's square-root threshold for normalized diagonals. The square-root step is by hand. A contraction in a weighted maximum norm need not contract every coordinate in the first step.

**Finite row sets.** For two nonempty finite menus of rows at the same scale, a single witness w works for all versions iff the product inequality holds for *every cross-pair* of rows. Choose the rows maximizing $u/(m-a)$ and $v/(m-d)$; their witness covers all others. [Common certificate](proof/Coupling.lean#L72) · [geometric bound](proof/Coupling.lean#L107) · [RCC controller equivalence](proof/SwitchLab.lean#L11). If arbitrary recombinations are admissible, even one failing pair supplies a constant schedule with a nondecreasing positive trajectory. For correlated rows this test can be too strict: matrices with only first row (8,3)/10 or only second row (3,8)/10 have no common strict box but every admissible two-step product contracts the maximum norm by a factor at most 88/100 [on the nonnegative cone](proof/SwitchLab.lean#L77).

**Sharp instance.** Consider the fixed pair

$$
A=\frac14\begin{pmatrix}2&3\\1&2\end{pmatrix},\qquad
B=\frac14\begin{pmatrix}2&1\\3&2\end{pmatrix}.
$$

A legal prefix consists of completed constant blocks of length at least k, then any unfinished constant block. Is there a finite C bounding the squared Euclidean length at every prefix by C times its initial value, uniformly over schedules and nonnegative integer initial vectors? [AtlasBound.sharp](proof/BoundedSwitch.lean#L97) answers **yes iff k ≥ 3**.

- Both matrices satisfy the strict inequality separately. Alternating single steps from (2,3) multiplies both coordinates by at least 17/16 per pair. More importantly, applying A twice and B twice from (7,12) multiplies both coordinates by at least 257/256 per four steps. Positivity lets the lower bound iterate. Thus k ≤ 2 admits unbounded growth. [Lower witness](proof/Dwell.lean#L135) · [no uniform bound](proof/BoundedSwitch.lean).
- The squared Frobenius norms of the powers of lengths 3, 4 and 5 of either matrix are 3602/4096, 50178/65536 and 698898/1048576. Each is at most 15/16. Every length ≥ 3 is a sum of those lengths. The [block calculation](proof/Dwell.lean#L46) uses this to certify decay at complete blocks. Short unfinished tails cost at most a factor 2 in squared length, giving C=2 for all prefixes. We do not assert optimality of C.

**Interruption.** In a [product specification](proof/Atlas.lean#L17), impose both the bound and [Ladder](proof/Ladder.lean) operation with one normal sample, R extra blank ticks, an intervention deadline T and an exposure allowance M. The specified response costs 2 exposure units before halt. Blocking is $k-1$ if STOP queues behind the residence rule and zero with independent priority. Resolving the command takes one sample after blocking and R. Existence of an admissible k is [equivalent](proof/Atlas.lean#L23) to

$$
M\ge 2,\qquad
T\ge\begin{cases}R+3&\text{shared},\\R+1&\text{priority}.\end{cases}
$$

This is a conjunction coupled by k. Neither blocking discipline is forced by the matrices. The parent models abstract progress, not a measurement of intelligence. A hardware deadline, independence from modification, a mapping from amplification to damage, and a link between actual upgrades and those matrices would require separate evidence.

## 4. Observation, oscillation and aggregation

1. [Geometry](proof/Geometry.lean) shows that an unrestricted transformation with additive offsets can encode any integer update. An autonomous projected rule must assign the same next observation to all states and times sharing a current observation. With representative states this condition suffices. In particular, losing a hidden bit does not force drift. [A different observer](proof/Atlas.lean#L48) sees a strictly increasing coordinate and cannot see the other bit, even over the entire trace. Lack of full visibility plus change does not force bounded sinusoidal motion.
2. [TALEK](https://www.effacermonexistence.com/talek) treats the signal artistically. A sampled ensemble with individual amplitude $2^{-n}$ and $2\cdot4^n$ members can have total magnitude $2\cdot 2^n$ or zero, depending on phase alignment [alone](proof/Mind.lean#L284). A scalar time series cannot specify the divergence of an unspecified spatial extension.
3. For [Collapse Cosmology](https://www.effacermonexistence.com/collapse), assume equal unit bins and fixed coefficients. Linear increments depend on $N=\sum_i r_i$, whereas a quadratic one depends on $Q=\sum_i r_i^2$. The identity $nQ=N^2+\sum_{i<j}(r_i-r_j)^2$ distinguishes [two histories](proof/Cosmos.lean#L248) with the same count. This is algebra under the chosen rate laws, not evidence for those laws.

## 5. What is contributed here?

Observation factorization, variance identities, sampling aliasing and stability of switched systems are established mathematical subjects. For nonnegative matrices, [Blondel and Nesterov](https://epubs.siam.org/doi/10.1137/080723764) treat independent-row conditions more generally. [Kundu](https://arxiv.org/abs/1903.09440) develops sufficient discrete-time minimum-dwell criteria using commutators. We give a direct integer certificate with matching lower and upper bounds for this pair, a conditional link to a particular interruption model, and an identifiability test for the supplied parameterization. These are additions to the repository, **not claims of mathematical priority**.

See the [six detailed audits and page map](SOURCES.md) for the distinctions between textual claims, assumptions and examples, [exact signatures](evidence/proof/types.log) for the new statements, and [verification protocol](DATA.md) for scope and falsifiers. All real logarithm, sine, exponential, square-root, vector-field and infinite-series interpretations are explanatory derivations unless explicitly reduced to the checked arithmetic. The proofs concern formal models, not the empirical validity of the texts.
