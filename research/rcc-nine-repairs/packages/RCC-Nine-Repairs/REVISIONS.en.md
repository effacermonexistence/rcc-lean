# Nine proposed amendments to Theory

**Reading and revision copy, not changes to the live site.** These are mathematical statements to place alongside the artistic texts. “Replace” scopes an inference, not a wholesale rewrite. Each link points to the relevant page or a checked proof. L numbers refer to [the reading protocol](VERIFY.md). The added regimes are choices for this study. The voices and interpretive aims of the original essays need not be read as theorems.

## 1 · [RCC](https://www.effacermonexistence.com/rcc) — §§3–4, 9, 14

**Replace the unconditional transition from hidden state to actual recurring errors.**

> A boundary constrains what can be guaranteed. If two possible worlds give the observer the same available information but require different answers, no rule on that information is correct in both cases. This does not force the observer to make a mistake on each trajectory. In open-ended prediction, recurrence depends on which conflicts persist and on when the available evidence resolves them.

**Formal repair.** For deterministic Boolean predictions with time visible, one rule makes only finitely many errors in every world iff there is a cutoff per world such that, after both cutoffs, equal views require equal answers. Negating this says *for every rule there is a world with arbitrarily late errors*. The world need not be the same for every rule. [Cutoff criterion](proof/HorizonR.lean#L13) · [recurrent failure](proof/HorizonR.lean#L34). For numbered worlds it suffices that each pair eventually stops conflicting. For arbitrary bit streams with only the strict past visible, pairwise eventual separation still allows a trajectory wrong at every step for any fixed rule. [Countable case](proof/HorizonR.lean#L69) · [diagonal](proof/HorizonR.lean#L123).

**Limit.** No proof that seven named behaviors always occur in every human, model or civilization. Treat these as separate hypotheses, not logical synonyms of a collision.

## 2 · [DLCA-U](https://www.effacermonexistence.com/dlca-u) — §§2–3, 5–6

**Retain the threshold; specify what it controls.**

> Consider two coupled nonnegative deviations. Inside a declared neighborhood suppose their updates are bounded above, coordinate by coordinate, by one nonnegative linear map. The threshold tests whether that comparison admits a strictly contracting weighted box. Growth outside the neighborhood is a separate question.

For rational $L=m^{-1}\left(\begin{smallmatrix}a&u\\v&d\end{smallmatrix}\right)$, $a,d<m$, existence of such a box and a common geometric estimate **for every** allowed sequence of updates in it is equivalent to $uv<(m-a)(m-d)$. The linear map itself is allowed, making the condition necessary for the whole class. With $u/m=\varepsilon b$, $v/m=\varepsilon e$, $b,e>0$, this gives the printed square-root boundary after normalizing the diagonal. [Nonlinear comparison](proof/WindowD.lean#L27). Two rules that agree inside a unit box can halve versus double deviations outside [counterexample](proof/WindowD.lean#L73).

**Limit.** The condition is not necessary for each single map below a loose bound. It does not prove an optimal cognitive coupling. For cross-domain comparisons exhibit an actual map intertwining the updates [transfer](proof/WindowD.lean#L91); that is not by itself a topological homology computation.

## 3 · [UCEQ](https://www.effacermonexistence.com/uceq-1) — §§1–2, 4–5

**Replace “one parameter determines the fate” with an envelope claim.**

> The envelope and the observed oscillation answer different questions. Exponential growth of the envelope need not produce a positive or even visible signal at the times sampled. When the exponential rate is zero, the envelope still carries the power term.

For $E(t)=At^\alpha e^{kt}$ and positive t, $E(t)E(4t)/E(2t)^2=e^{kt}$ with constant parameters. Lean checks the cleared products for positive integer times, integer nonnegative powers, positive amplitude and rational $e^k=p/q$. In the quarter-turn model an **additional** channel shifted by a quarter turn recovers E by summing absolute values. This absolute-sum formula is specific to the grid, not arbitrary phases. [Pair](proof/Carrier.lean#L17) · [contrast](proof/Carrier.lean#L57) · [opposite rates agreeing at 1 and 2](proof/Carrier.lean#L71). The unmodulated envelope with k=0 is constant precisely at α=0 in this family. The raw signal can vanish even with positive k.

**Limit.** A forced three-stage history, fractality, singularities and cross-substrate predictions do not follow from this factorization.

## 4 · [UCT](https://www.effacermonexistence.com/uceq-1-3) — §§1–2, 5

**Replace unconditional nonzero, information preservation and monotonicity.**

> With a positive envelope and nonnegative modulation, a modulation depth below one ensures strictly positive output for all phases. It does not ensure that the input can be reconstructed. A growing trend may fall between samples. To guarantee growth against independent phase choices, compare the upper band now to the lower band next.

In the model containing both extreme phases, robust strict increase in one step is equivalent to $E_t(1+B_t)<E_{t+1}(1-B_{t+1})$. Growth to positive infinity on **all** allowed phase paths is equivalent to escape of the lower band, not to monotonicity. [Original step condition](proof/Motion.lean#L193) · [limit](proof/Modulated.lean#L56) · [positive collision](proof/Modulated.lean#L92). With constant carrier parameters and independent positive multipliers in the common interval $[l/d,h/d]$, the three-sample contrast is always above one iff $q^n h^2<p^n l^2$; below one iff $p^n h^2<q^n l^2$. [Sharp tests](proof/Modulated.lean#L14).

**Limit.** The contrast does not identify unconstrained time-varying α and k. The [prior nonidentifiability result](https://github.com/effacermonexistence/rcc-lean/blob/3944432a6a984530d07928f164a381c1be5abfe6/research/rcc-theory-atlas/packages/RCC-Theory-Atlas/proof/Ambiguity.lean#L64) stands. A positive scalar is not a lossless history.

## 5 · [OUFT](https://www.effacermonexistence.com/ouft) — §§3–4, 6–7

**Separate carrying descriptions from aligning them.**

> Two accounts can be retained side by side without a common interpretation. To read them as one coherent description, every admissible route between frames must yield compatible translations. A single observation may align even when no alignment exists for all possible observations.

The joint record is least under deterministic recovery [earlier result](proof/Cosmos.lean#L23). With reversible chart paths, a reachable network and a fixed starting frame, one value extends consistently iff **every loop fixes that value**. All values extend iff every loop acts as the identity. A fixed extension is unique. [One value](proof/Frames.lean#L18) · [all values](proof/Frames.lean#L35). Each pair of the constraints x=y, y=z, z=not x is feasible, but the triple is not. A permutation fixing one value and swapping two others supplies a second counterexample.

**Limit.** These are rules for reversible translations, not an identification of quantum mechanics with gravitation or a theorem on experience.

## 6 · [TDR](https://www.effacermonexistence.com/tdr) — §§1–5

**Treat direct response and full-cycle response as separate operations.**

> A reset is a state transition, not a guarantee of renewed purpose. To speak of minimization, specify the feasible goals and the tension measure. To speak of recurrence, identify an observable renewal event and show why a run cannot avoid it forever.

In a deterministic total cycle f with a designated event set A, every start visits A arbitrarily late iff a natural-valued rank strictly decreases at each step starting outside A. Necessity uses time to the next visit, not a fitted physical energy. [Recurrence](proof/Renewal.lean#L60). The example $0\mapsto L$, $x>0\mapsto x-1$ returns from zero first at L+1. Across arbitrary initial states the waiting time need not be uniformly bounded [example](proof/Renewal.lean#L103). A feasible nonempty set and natural costs admit a minimizing selector [existence](proof/Renewal.lean#L19); this does not prove any supplied G minimizes. If the direct and composite equations must coincide at a single clock and F is injective in its first argument, the reset must be an identity [compatibility test](proof/Cosmos.lean#L115).

**Limit.** An event indicator is not a theory of motivation. Whether the five proposed layers are indispensable is open.

## 7 · [ISEI](https://www.effacermonexistence.com/isea) — §§3–7

**Separate an anchor, a recurring signal and a full behavioral identity.**

> An anchor can initialize a self-description. Restoring a previous pattern requires surviving distinctions sufficient to select it. Restoring the full behavior requires something stronger: the recovered pattern must determine the protected responses to every allowed input.

For a binary signature periodic from the first tick with period at most P, the minimum uniform observation length is max(1,2P−2) without corruption, and $(2e+s+1)P$ when at least one substitution or marked erasure is allowed (budgets e,s). [Exact length](proof/AtlasBridge.lean#L112). If the observation regime itself is hidden, compare **pairs** of regimes, including cross terms [common decoder](proof/Regime.lean#L91). For the representative shift machine, this is exactly the threshold for restoring future profiles. For general systems the profile condition is extra [bridge](proof/Reconstruction.lean#L65). Two systems can have the same idle rhythm forever yet respond differently to a challenge [counterexample](proof/Rhythm.lean#L112).

**Limit.** Neither subjective experience nor persistent personhood follows. Treat the five components of the public equation as distinguished features until an addition rule with appropriate units and a justified decoder is specified.

## 8 · [TALEK](https://www.effacermonexistence.com/talek) — §§1–3, 5–6

**Add entry times and phase balance.**

> A decaying individual signal need not make the collective signal decay when new contributors arrive. Headcount is insufficient. The alignment of new signals and the age of earlier signals both matter.

In a binary-phase sampled model with common carrier removed, net signed arrivals $a_n$ are integers and $S_0=a_0$, $S_{n+1}=S_n/2+a_{n+1}$. Uniform boundedness of S is equivalent to uniform boundedness of net arrivals. Decay to zero is equivalent to eventual exact balance of new arrivals. [Both directions](proof/Cohort.lean#L34). One new positive unit per tick gives an unbounded count but a magnitude below 2. Equal growing counts can yield zero or unbounded amplitude. This extends the earlier synchronous-age experiment rather than changing its definitions.

**Limit.** The converse for decay uses the integer lattice. For real-valued arrivals tending to zero, eventual exact zero is not necessary. Scalar samples do not specify a spatial field.

## 9 · [Collapse Cosmology](https://www.effacermonexistence.com/collapse) — §§2–10

**State the measurement resolution and spatial operation before comparing densities.**

> Under the proposed linear and quadratic rate laws, the same events can give the same linear total but different accumulated complexity at different temporal resolutions. Signed boundary flow is not the sum of local magnitudes.

With unit volume, splitting a unit interval with counts a,b into two halves changes the integral of squared density by $2(a^2+b^2)-(a+b)^2=(a-b)^2$. Under repeated dyadic splits these nonnegative increments add with the appropriate inverse time unit. [Multiscale identity](proof/Resolution.lean#L59) · [integer parity floor](proof/Resolution.lean#L68). In one spatial dimension, signed face differences telescope; absolute local differences can sum to 2m even when both endpoints are zero [example](proof/Resolution.lean#L113).

**Limit.** No empirical cosmic density, physical entropy law, observer-induced expansion, or cosmological acceleration was inferred. These are consistency tests for an interpretive model.
