# Nine boundary repairs: when can an observer recover a rhythm?

**Ben Bae · Lua (AI collaborator) · Omar AGI**  
[한국어 보고서](REPORT.ko.md) · [Nine proposed amendments](REVISIONS.en.md) · [Offline example](Lab.html) · [Scope and prior art](SCOPE.md) · [Lean index](INDEX.md) · [Replay](VERIFY.md)

## Abstract

We inspect nine essays in the [Theory collection](https://www.effacermonexistence.com/talek-1), distinguish mathematical claims from interpretation and replace overstrong implications with conditional statements. The central worked example asks when a single decoder can recover a periodic binary signature whose observation regime is unknown. Each regime specifies an upper period bound, a substitution budget and a marked-erasure budget. We prove an exact condition involving every **ordered pair** of regimes. The largest of the separate known-regime windows need not suffice, even up to any constant factor. We transfer the criterion to a specified behavioral machine, not to subjective experience. The remaining audits address eventual correctness, local stability, oscillatory envelopes, reversible frames, renewal, delayed cohorts and density under refinement.

## 1. A boundary for open-ended inference

Let $p_t(x)$ contain every admissible observation at tick t in world x. A rule must return a bit, and the target is $g_t(x)$. Include history in p if it is available. The rule has no other input than t and its view. No probabilities, computation budget or knowledge of x are assumed. The following are equivalent:

1. One rule makes only finitely many errors in each world, with no uniform deadline required.
2. There is a function $N:X\to\mathbb N$ such that for every pair x,y and every $t\ge\max(N(x),N(y))$, equal views imply equal targets.

*Proof.* Assign each world its eventual correctness time. Conversely, on the observed cell predict true iff a world past its cutoff in that cell requires true. The cutoff condition makes this rule correct on all worlds past their respective cutoffs. [Lean](proof/HorizonR.lean#L13). Failure of the condition is equivalent to every rule having **some** world on which errors occur arbitrarily late [negation](proof/HorizonR.lean#L34).

On worlds numbered by natural numbers this reduces to eventual harmlessness of each pair separately: give world j the maximum of its pairwise cutoffs against worlds 0 through j. For all Boolean streams observed via their strict past it fails. Two fixed distinct streams eventually separate, but for any fixed predictor we may recursively set the next bit to its opposite. Every prediction then misses on that stream. A constant rule still has a perfect run [countermodel](proof/HorizonR.lean#L130). This is not an assertion that a single stream defeats every rule or that all seven RCC signatures must appear.

## 2. Model: recovering a signature rather than its description

A signature x is an infinite binary sequence with **some** positive period at most P, starting at tick zero. A record consists of n aligned positions. A substitution changes a value. An erasure leaves a visibly empty position; no positions shift. Budgets are upper bounds. The decoder targets x itself, not the generating period, error pattern or regime. Identical sequences with different period descriptions count once.

Regime i has parameters $P_i\ge1,e_i\ge0,s_i\ge0$. The decoder knows the family but not the active i. Write $L(P)=\max(1,2P-2)$.

**Theorem.** One deterministic decoder works for all admitted regimes and records of length n iff for all ordered pairs i,j, including i=j,

$$
n\ \ge\ \max\{L(P_i),\;P_i[1+e_i+e_j+\min(s_i,s_j)]\}.
$$

The quantifier form also works for unbounded families. [unannouncedIff](proof/Regime.lean#L91) · [definition of price](proof/Regime.lean). Lean uses natural subtraction in plainLength, with P=1 handled separately. This is an existence theorem; the decoder uses classical choice. It is not a claim about sampling a natural brain or a measured language model.

### 2.1 When two histories share a record

Two strings with substitution budgets e and f can explain a common record with at most s marked erasures iff their Hamming distance on the window is at most e+f+s. Each disagreement must be covered by an error on one side or a shared erasure. Conversely spend erasures first, then allocate remaining disagreements to the two substitution budgets. The [constructive induction](proof/RepairCode.lean#L45) builds the common tape one tick at a time. For regimes i,j only the smaller erasure budget is available, because the erased positions are part of the single observed record. Equal-length observables suffice even though Lean extends the tapes beyond n [locality](proof/AtlasBridge.lean#L84).

### 2.2 Exact periodic distance bound

For p≤q and two distinct streams with those periods, every prefix of length kq for integer k≥2 contains at least k disagreements. Periods need not be minimal. This re-proves a periodic-string bound from [Amir et al.](https://drops.dagstuhl.de/storage/00lipics/lipics-vol173-esa2020/LIPIcs.ESA.2020.5/LIPIcs.ESA.2020.5.pdf#page=7).

*Two blocks.* A length-p period and its rotation cannot disagree in just one position: follow successive shifts from that position until the rotation returns. If the first stream also has period q then one disagreement repeats in both blocks. Otherwise at least two disagreements occur between the two length-q blocks of the first stream. If either agrees fully with the second stream, the other must pay for both. If neither agrees they each cost at least one. [Rotation](proof/Separation.lean#L99) · [two blocks](proof/Separation.lean#L133).

*Three blocks.* If there were at most two disagreements, the first and last block would be clean by the two-block bound applied twice. The first stream would have period 2q, since p≤q. Its disagreement indicator with its own shift by q then has both periods p and q. It is nonzero, and neither p=q nor 2p=q is possible. One mismatch gives three distinct positions modulo q by adding 0,p,2p, so the middle block has at least three. [Three-block argument](proof/ThreeBlocks.lean#L24). Every k≥2 decomposes into twos and threes [induction](proof/ThreeBlocks.lean#L77).

*Clean case.* Agreement for p+q−gcd(p,q) positions implies equality by the classical [Fine–Wilf](proof/Rhythm.lean#L68) argument. Lean reduces the larger period by the smaller one and extends the shorter periodic prefix. For p,q≤P the uniform bound is L(P). For P≥2, compare a period-P pulse and a period-(P−1) pulse, first set at position P−2 in both. Their first mismatch is at zero-based position 2P−3 [tightness](proof/AtlasBridge.lean#L17). Constants establish P=1.

### 2.3 Derivation of the family theorem

For one pair let $a=e_i+e_j+\min(s_i,s_j)$. If a=0 use the clean bound for the larger period cap. Otherwise the two orders ensure at least a+1 blocks of the larger actual period, hence more disagreements than a common record permits. This proves uniqueness. For every realizable finite record select its unique compatible stream; off the image choose a default. [Sufficiency](proof/Regime.lean#L66).

Conversely each family contains the clean cases within every regime. For the ordered cross term take a pulse at the end of each length-$P_i$ block from i, and the zero stream from j. Before $P_i(a+1)$ ticks, there are at most a mismatches. The two observations can collide by §2.1, proving necessity [witness](proof/Regime.lean#L46). This reduction is elementary once the periodic distance estimate is available. See [priority assessment](SCOPE.md).

### 2.4 Unbounded cost of an unannounced regime

Take A with period cap P, no errors or erasures, and B with period cap 1, e substitutions and no erasures. The separate minima are L(P) and 2e+1. Without the regime label the minimum is

$$
\max\{L(P),2e+1,(e+1)P\}.
$$

For P=5,e=1 this is 10 rather than 8. The nine-position tape **000010000** is a clean periodic observation or a corrupted constant [witness](proof/Action.lean#L65). Taking e=P gives a quadratic cross term against linear known-case length. [No constant factor](proof/Reconstruction.lean#L8) formalizes the separation.

This does not rule out eventual individual learning. With some finite period cap and finite cumulative corruption, choose the **least** positive k explaining the current prefix under the common triple (k,k,k). It is bounded by the true maximum budget. The candidate and the true world both fit that larger class, so beyond its exact window the candidate must be correct. [Eventual theorem](proof/Reconstruction.lean#L39). No true parameter is given to the decoder. There is still [no single finite horizon](proof/AtlasBridge.lean#L123) for all periods.

### 2.5 From a record to an action

In the worked machine, the state is the entire remaining bit stream. Each ordinary tick shifts the state by one. Profile A or B reports the current bit; their scalar sums are equal. Agreement after every finite input word is exactly equality of the streams, even though the scalar score never distinguishes them. Therefore the family theorem transfers *both ways* to behavioral restoration [operational](proof/Action.lean#L52). In a general system it transfers as a sufficient condition only if equal signatures determine every protected continuation [actionBridge](proof/Reconstruction.lean#L65). Two machines with identical infinite idle rhythm and different challenge responses [refute the shortcut](proof/Rhythm.lean#L112).

## 3. The other seven repairs

[Proposed amendments](REVISIONS.en.md) contain the full nine-way claim comparison with the original pages. For quick navigation:

- **DLCA-U:** nonlinear time-varying maps beneath a locally valid positive matrix bound admit a common contracting box iff the cross-coupling product is below the diagonal slack product [proof](proof/WindowD.lean#L27). The class includes the comparison map itself. This is not necessity for an individual nonlinear map.
- **UCEQ:** the carrier product at n and 4n relative to its square at 2n removes amplitude and fixed power [proof](proof/Carrier.lean#L57). Raw oscillations need not show growth. The extra channel is a new measurement.
- **UCT:** an independent multiplier interval gives sharp conditions for the carrier contrast. For variable envelopes, every phase path escapes precisely when the lower band does [proof](proof/Modulated.lean#L56). Strict increase is a different test.
- **OUFT:** keeping two records is not coherent alignment. Reversible frame paths admit a consistent labeling for one root value iff every return path fixes it [proof](proof/Frames.lean#L18).
- **TDR:** recurrent events from every start in deterministic total dynamics are equivalent to a natural rank decreasing on silent steps [proof](proof/Renewal.lean#L60). Minimization needs independent feasibility and cost.
- **TALEK:** with half-life one, demodulated integer inflows are bounded iff the sum is bounded. The sum vanishes asymptotically iff inflows are eventually exactly balanced [proof](proof/Cohort.lean#L54).
- **Collapse Cosmology:** linear counts are unchanged under splitting. The quadratic integral acquires a nonnegative scale-weighted squared-contrast term per split [proof](proof/Resolution.lean#L59). Spatial signed cancellation is not absence of local activity.

## Conclusion

A shared observation can fail to determine a desired answer because the observation regime is unknown, not merely because the observation is short. Distinguish a given trajectory, a uniform guarantee and the extra information needed to select between regimes. The formal study checks implications under defined assumptions. It does not convert a behavioral definition into evidence of subjective continuity, or interpretive cosmology into a measured law.
