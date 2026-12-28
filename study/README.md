# RCC / REVAS — which information must survive?

[한국어 판정서](FINDINGS.ko.md) · [Prior work](COMPARISON.md) · [Verification log](verification.txt)

**Research status.** These are mathematical extensions derived in this study from an earlier RCC safe-replacement model. They are not statements quoted from a historical manuscript, measurements of an LLM, or claims of first discovery. The first three modules are unchanged dependencies from the previous audit; the five new ones contain 23 named public results, including supporting lemmas.

## Model

Fix possible worlds, a baseline, a candidate and a correctness test. A gain G is a world where only the candidate passes; a hazard H is one where only the baseline passes. All remaining worlds are neutral. A gate taking observations as input selects one of the two outputs. It is safe if it never replaces a correct baseline with a wrong answer. A world is repairable if some safe gate achieves the gain there.

Let V be the original view, C the encoder and R a fixed supplementary source. A disclosure f reveals f(R). For each fixed f compare the repair sets

    P(V,f) = {s in G : no h in H has V(h) = V(s) and f(R(h)) = f(R(s))}
    P(C∘V,f) ⊆ P(V,f).

The set formula follows from [repairable_iff](RCCAdoption.lean). We compare achievable sets using any gate, not the accuracy of one deployed gate. There is one gate attaining the set for each fixed disclosure. It may differ between disclosures. No outcome label is handed to an executing policy. Existence proofs using outcome sets are not recipes for a live label-free verifier.

## A. Static sufficiency versus active cost

[Lean: allPassive, exactCapacity, activeGap](RCCActive.lean)

For each i among n routes there are two worlds. Both have view i. Baseline is false, candidate true. In a gain world the true answer is true and the auxiliary source is some i. In a hazard world the answer is false and the source is none. Every possible view has the same hazard support, {none}.

**Passive:** for each fixed f, gain i can be repaired exactly if f(some i) differs from f(none). This test does not need i, so even constant compression preserves all repair sets, for every such f.

**Active:** the querying policy knows only an encoding of i taking at most k values. It may adaptively ask, at unit cost, whether the source is some j, for any single index j. There is no aggregate nonempty test, no free raw-source access and no error tolerance. For positive n and q, a choice of encoding and one policy with worst-case depth at most q that obtains every gain without regression exists **iff n ≤ kq**. This is optimization over encodings, not a guarantee for every k-symbol encoding.

* Necessity: on the all-negative transcript of each code symbol, every index assigned to it must be probed. Otherwise that positive index and a hazard produce the same transcript. Inject each index into its symbol and first query position.
* Sufficiency: put up to q indices in each group and scan the group. Empty slots can be padded. Thus the optimum for k ≥ 1 is ceil(n/k).
* The information loss can cost a factor n even with adaptive probing. This does not show an adaptivity gap between adaptive and nonadaptive algorithms: the difference is the **retained route information**. If an aggregate nonempty test costs one, the gap disappears.

## B. The smallest fixed battery of disclosures

[Lean: isolatingTrial, universal_iff_hits](RCCBattery.lean) · [optimalRounds](RCCRounds.lean)

Given m possible values of R, fix the tests **before** knowing the trial, view, encoder or source assignment. Each test is one partition of those values and checks the entire repair set exactly. A battery is universal if passing all its tests entails retention under every deterministic disclosure for every such problem.

**Characterization:** each singleton and unordered pair must occur as an entire cell in some tested partition. A partition may test many cells at once.

* If the compressed view loses a gain because a hazard has merged with it, take their raw values a,b. A disclosure with exactly {a,b} as a cell witnesses loss whenever the larger disclosure cell did. An original blocking hazard in the smaller cell would have blocked it in the larger one too.
* Conversely, for each a,b create a gain with raw a and one extra hazard with raw b on a second view. Add hazards with every other raw value to the gain's view and merge the views. The only revealing tests are those in which the cell containing a is **exactly** {a,b}. The singleton case has a=b. This proves necessity without assuming a particular battery.
* Lower bound: fix a. It must occur alone and with each of its m−1 partners. Each partition has exactly one cell containing a. Hence at least m tests.
* Upper bound: label values 0 through m−1. In round k pair x with (k−x) modulo m, reporting the smaller index as a cell label. Fixed points are singletons. Every pair and singleton occurs in one of the m rounds.

Thus **m multi-valued tests are necessary and sufficient**. This is not a bound on runtime, row count, model calls, adaptive testing, or direct white-box inspection. Binary readouts only are a different restriction. In particular for m≥5 each binary test can cover at most one required cell, so m(m+1)/2 are needed in that restriction. The binary count is a counting observation, not an additional Lean theorem here.

## C. Minimum alphabet for a known trial

[Lean: supportCriterion, minimumAlphabet](RCCAlphabet.lean)

Let D(x) be the set of raw values of hazards visible as x. Call x active if it contains some gain whose raw value lies outside D(x). Then all deterministic future repair sets are preserved iff for each active x and every y with the same code, D(y) ⊆ D(x).

If y adds a new hazard value, disclose membership in the pair consisting of that value and the gain's raw value. This loses the gain. Conversely, for an active x a merged view with no new hazard values cannot block a formerly possible correction. An inactive x never has a correctable gain, even with full raw information.

For finite domains, the **exact number of symbols** is the number of distinct active hazard sets, plus one if some view's hazard set is contained in none of those sets. Two active views can share a symbol only if their hazard sets coincide. An inactive view fits any active superset; all remaining views share a spare symbol. The Lean statement constructs a sufficient palette and an injection from it into any valid alphabet. The count is its finite interpretation. It is not a token count.

## D. Matched example

[Lean: staticMatch, leftAlways, rightNoSignal, rightFullSignal, bitSeparates](RCCSeparation.lean)

|World|Type|View|Raw|Left code|Right code|
|---|---|---:|---:|---:|---:|
|easy|gain|0|0|0|0|
|hard|gain|1|0|1|1|
|old|hazard|1|1|1|1|
|shadow|hazard|2|1|1|2|
|other|hazard|3|2|2|1|

Both encoders have three symbols and the same gain/hazard counts for each symbol. Both keep only easy without additional evidence and both keep easy and hard with the full source. The bit “raw = 1” distinguishes them: left keeps both, right loses hard because it now collides with other. Here the active supports are ∅ and {1}, with a spare required for {2}. Left is optimal. This separates the endpoint tests, not every existing mathematical method.

## Reproduction

With Lean 4.19.0 and Python 3.9+, run `python3 verify.py` or `python3 verify.py --lean /path/to/lean`. No external packages, APIs or data are needed. The runner rebuilds eight Lean modules in an empty directory, checks named theorem/axiom receipts, and runs [finite enumeration](enumerate_cases.py). Standard Lean axioms allowed: propext, Classical.choice and Quot.sound. Public declarations include lemmas, not independent discoveries. The supplementary finite check is an independent computational implementation, not independent peer review.
