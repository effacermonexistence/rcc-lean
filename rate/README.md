# The weighted deadline law · formalization guide

[New note](../paper/rate.pdf) · [한국어](KOREAN.md) · [Priority review](PRIOR.md) · [Noisy channels](CHANNELS.md) · [1,000-word problem](CUBE.md)

## The exact assertion

On the fixed product tree let Pₜ be the largest power of three not exceeding 2ᵗ. At step t its next fanout is Pₜ₊₁/Pₜ, either one or three. Let g be any nondecreasing sequence of natural numbers, g(0)=0. The next channel radix is 2^(1+g(t+1)−g(t)). This is a reliable channel with one base bit per deadline and g(t) extra bits received cumulatively. Decisions cannot be revised. All children remain admissible. The trusted sender may anticipate the full finite path.

Let Kₕ(g) be the smallest number of initial messages that admits a path-exact slot allocation to depth h. The new theorem states that for a **single** finite positive constant C, for **all** such g and **all** h including zero,

$$
K_h(g)\le 1+\sum_{t=1}^h2^{-g(t)}\le C K_h(g).
$$

This proves the uniform Θ law without an unspecified asymptotic cutoff. It does not identify the optimal C. K counts messages, not bits. At g=0 the statement is Kₕ≤1+h≤CKₕ. A finite common initial allowance for all finite horizons exists iff the infinite real series converges. A single infinite coherent decoder follows separately by finite branching and compactness as explained in [the earlier supplement](../stream/README.md). No effectiveness assumption or per-world error allowance is hidden in the statement.

The [separate Nairne supplement](../nairne/README.md) also establishes the unweighted order. [Why prepaying the extra bits is insufficient](PRIOR.md) explains the distinction at the critical logarithmic schedule.

## The two verification paths

**Full analytic proof: Lean 4.37.1 with pinned Mathlib and Matveev.** [Final declarations](math/VerifiedRate.lean) · [Compiler transcript](evidence/analytic.txt) · [Receipt](evidence/analytic.json) · [Dependency inputs](upstream.json) · [Rebuild](BUILD.md).

* `powerSpacing` supplies the only external quantitative input to the elementary proof. It applies [the pinned theorem](https://github.com/jcobosmeta/lean-matveev-theorem/blob/75e0bc940574298e3fdd1cf77934328d544fe1ee/Matveev/StatementCheck.lean#L164) to exponents −n and a, with 3ᵃ<2ⁿ. [Numeric](math/Numeric.lean) converts the logarithmic bound into the dyadic gap. It has an explicit source parameter until that parameter is discharged in VerifiedRate.
* `verifiedRate` is the integer inequality with denominators cleared. `realRate` is the real sum above. [Series](math/Series.lean) proves the conversion and the infinite-series criterion via bounded partial sums. `verifiedLinear` is the no-overhead specialization for the old `RCC14.Deadline.cost`. `exactThreshold` and `infiniteBudget` express the threshold with integer and real sums. The final declarations do not require the logarithm bound as a hypothesis.
* The external theorem is credited to its source, not counted as an RCC theorem. We do not pool duplicate declarations across Lean versions. The correctness claim is kernel checking relative to the specified library and standard axioms, not verification of deployment premises or historical priority.

**Portable component checks: Lean 4.19.0.** [Index](INDEX.md) · [Graph](evidence/graph.json) · [Recorded types](classification.json) · [Build transcript](evidence/verification.txt) · [Controls](controls.json). The root verifier has no Mathlib or model dependency. It proves the elementary implication **conditional on Gap**, not by itself the closed analytic theorem. Run the separate procedure in [BUILD.md](BUILD.md) to rebuild the full chain. This separation preserves all prior historical toolchain and control requirements.

## Why the proof is uniform

1. [Phases](lean/Phases.lean). Use the original integer width recurrence; no real logarithm is needed to define the tree. Scale pₜ=Pₜ/2ᵗ by 2ᴴ at a finite horizon. The normalized weights lie in (1/3,1]. The length-l factor strings have at most l+1 possibilities: order their initial scaled weights, compare each partial jump count, and use the sum of partial counts as a rank. This replaces the earlier informal rotation-phase argument.
2. [Parameters](lean/Parameters.lean). Given the power-gap exponent A, take F=A+11, D=2F+2, p=2D. Choose s with 2^(Fs)≤u<2^(F(s+1)) where u is the **current** multiplicity. In the large case take l=Ds and J=2(l+1)4ˢ. The proof verifies the weighted string inequality using (p+1)ᴰ≤2pᴰ and p^floor(s/p)≤2ˢ, hence the sparse counting requirement, with no asymptotic shortcut.
3. [Chunks](lean/Chunks.lean). In a full flat interval of Jl steps, integer telescoping controls the endpoints. [ClockGap](../stream/lean/ClockGap.lean) forces distinct multiplicities using the separation bound. [Pressure](../stream/lean/Pressure.lean) prevents duplicate factor/error keys and counts their weight. The measured quantity is the sum of rounding residues, not a count of model errors.
4. [ScaleChoice](lean/ScaleChoice.lean). Select the chunk at the current multiplicity. Its squared length is at most u in the large case. At bounded u a fixed chunk length suffices: if no residue occurs, comparison with the all-zero chain forces a positive endpoint to be zero. Thus every full flat chunk pays a uniform fraction of its length in residues. This adaptive argument replaces the dyadic-shell summation in the hand proof.
5. [Schedule](lean/Schedule.lean). The minimal backward allocation uses a ceiling at each step. `least` equates its cost with the minimum feasible allocation in the formal recurrence. The height weighted by 2^(g(H)−g(t)) never increases. The upper estimate charges at most one term per step. The disjoint-child interpretation for general finite trees is separately proved in [TreeSlots](../stream/lean/TreeSlots.lean).
6. [Credit](lean/Credit.lean) and [Threshold](lean/Threshold.lean). A jump could arrive just before every profitable chunk. To avoid assuming a long flat interval, reserve an integer budget at level j proportional to 2^(g(H)−j)·2^floor(j/2), with multiplier 4 at even j and 6 at odd j. The reserve drop pays any interrupted chunk because the multiplicity is ≤3K·2ʲ. A final incomplete chunk spends the remaining reserve. The proof covers consecutive jumps, large jumps and horizon zero. `shift` corrects the indexing between steps starting at zero and summands starting at one.
7. [Conclusions](lean/Conclusions.lean). Package the rate, uniform boundedness equivalence and linear case. The analytic target imports exactly these proof bodies, with the module compatibility transformation described in [BUILD.md](BUILD.md).

## What this does not settle

The original framework concerns internal opacity, external blindness, local frames and pressure to decide. Those premises do not specify this channel. The new theorem neither forces infinitely many failures on every trajectory nor implies a universal RSI slowdown. It does not establish any property of a particular deployed AI. No new frontier experiment is included. Independent human review and historical priority remain open. The general noisy formula and cube bound have their own, narrower proof status.
