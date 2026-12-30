# After the stop: residual authority in a self-modifying system

Ben Bae · Lua (AI collaborator) · Omar AGI · 29 December 2026 · Local research draft

[Korean report](REPORT.ko.md) · [Index](INDEX.md) · [Lean types](evidence/logs/Results.log) · [Build](evidence/build.log) · [Finite checks](evidence/finite.json)

## Claim and method

1. **Residual effects.** The inherited Residual.sameTraces and arbitrarilyLate already separate a stopped projection from a live effect. Here a human issues a persistent stop after an arbitrary prefix. The abstract front end latches within one tick. A separate tail then has D time units to close all outstanding effects. The tail starts only after that latch; any earlier activity must be covered by the front contract or encoded in the initial tail obligations. This is a sequential specification, not a timing measurement.
2. **Causal stop.** Drain and Operational prove equivalence between prefix safety and a bounded response recursion. An active state requires an enabled outcome, positive integer elapsed time and authorization for every possible result. Quiet states must remain quiet under the idle relation and all subsequent steps must be benign. Each public observation updates a set of triples (physical state, remaining time, remaining loss allowance). Taking the union over histories that produce this observation preserves correlations. The algorithm chooses one action before any next report. A policy is a function of its report history, not the latent tuple. Unrestricted choice over abstract sets need not be computable. Response proves strict value of a revealing probe against an uninformative probe.
3. **Splice.** Keep the earlier information structure for normal upgrades, including prior shocks. Charge the true normal prefix c times misses. The tail must have one controller per stop signal across every normal version and score compatible with it. For fixed controllers, requiring a successful tail is downward closed in misses if the possible initial tail worlds expand and remaining credit decreases. The previous endogenous barrier therefore applies to the conjunction. Extract one common controller for each signal over the resulting envelope, not one controller per hidden version. Conversely the selected controllers give the strengthened duty on the whole reachable region. See Drain.splice, interfaceIff and jointAccount. The added contract is independently defined over all legal interruption points before rewriting it as a stronger local predicate.
4. **Exact scheduling.** Listed lanes are distinct. A private pulse serves one lane by one unit at zero loss; a shared pulse serves all lanes by one unit at unit loss. All pulses take one tick and saturate at zero. No informative response arrives. After global exhaustion further pulses have no effect or cost. The machineLaw and lift proofs connect actual decrement transitions to a common word with a potentially different finishing prefix for each world. For nonempty finite lanes and bounded demands let N_i be the maximum demand and P_i the maximum of positive demand minus that world's credit, truncated below at zero. Any word must include P_i private pulses per lane. For each i the other lanes consume their private counts in addition to the N_i required services. Hence the optimal time is sum(P) + max_i(N_i - P_i). Executing all mandatory private pulses first then this many shared pulses achieves the bound. The formal statement uses equivalent inequalities. Earlier completion is essential.
5. **Small obstructions.** One world witnessing a large demand and one per remaining lane witnessing its private floor suffice for a violation. The cell criterion is valid even on infinite families: unbounded demands already yield a single obstruction at any finite deadline. Unit singleton loads and zero reserve show the bound is sharp. For a single hot lane among n with B work units, K trusted symbols, common credit H, partitioning into groups of size at most ceil(n/K) is optimal. Code.optimal gives the integer duration ceil(n/K) times max(B-H,0) plus min(B,H). The codebook is a list of at most K words with an admissible choice for each hot lane; the encoder must know which lane to name.
6. **Infinite example.** Rate.certified composes actual post-stop trajectories with a four-candidate game. The sharp condition in the report uses a cumulative allowance r times score, not a work-conserving queue. It is not a throughput claim for a live service.

## Prior art and falsifiers

The distinction between local inactivity and distributed completion is classical: [Dijkstra and Scholten](https://www.cs.utexas.edu/~EWD/transcriptions/EWD06xx/EWD684.html). This problem concerns bounded forced shutdown rather than detection of spontaneous termination. Information-set selection and hidden credit are related to [imperfect-information games](https://arxiv.org/pdf/0706.2619) and [partial-observation energy games](https://arxiv.org/pdf/1512.04255). Our bounded recursion is backward induction, not a new general solution to these problems. [Zero-error coding](https://arxiv.org/pdf/2211.03649) is a useful comparator, but pairwise incompatibility need not suffice for a menu of safe actions. The timing formula reduces to a private-service floor and a shared suffix; the uniform message formula then uses elementary pigeonhole counting. The precise composition with endogenous readiness and the sharp obstruction size are candidates for comparison, not claims of priority.

Invalid extensions: a truncated projected log cannot certify closure. Unsound reports, shared actions that charge after exhaustion, new external jobs during draining, missing transitions, arbitrary silent divergence, repeated stop/resume, or weakening monotonicity change the contract. No physical deployment was examined.

## Reproduction

The 37 prerequisite modules match the Endogenous archive inside the [pinned prior research](https://github.com/effacermonexistence/rcc-lean/tree/8291b2abdd26785c4a97a128ded64ba364b7ebc4). Parent ZIP SHA-256: 63f40e69355d26b0af0a7fda99a75fa5811a45bbfd53e608228c149ed06ae214. Nested Endogenous: 9409c2b302a3cce144eada75d1acc1ee081e5d88e5fefa57250b4e78651a6575. Original paths and SHA-256 are in evidence/inputs.json. Earlier materials are unchanged.

Use the real Lean 4.19.0 binary directory on PATH and Python 3.12, standard library, assertions enabled. From the extracted directory:

```bash
set -euo pipefail
sha256sum -c SHA256SUMS.txt
t="$(mktemp -d)"
python3 -Bu verify.py "$t/build"
cmp "$t/build/logs/INDEX.json" evidence/logs/INDEX.json
python3 -B finite.py > "$t/finite.json"
cmp "$t/finite.json" evidence/finite.json
```

Local arm64 macOS clean build: 13 new modules, 63 named theorems/lemmas, 3 axiom-free. All 678 named source items across the selected import closure use at most standard Lean axioms. Fifteen terms accepted and fifteen inverted types rejected. Finite checks enumerate common words for 109,623 hidden families and check 50 score/allowance settings with an independent minimax search. They do not replace the unbounded proofs. No Linux replay or public release is claimed.
