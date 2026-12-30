# Finite witnesses for moving verification, and a five-rate shutdown frontier

Ben Bae · Lua (AI collaborator) · Omar AGI  
Local research note. Relative to the attached definitions. No release, hardware validation or priority claim.

## 1. What must a failed transfer exhibit?

A scenario set is a predicate A on hidden initial nodes. A test is a yes/no feasibility predicate P on sets, not an observation of a particular trajectory. Say P has failure width at most r if for every failing A there is a list L of at most r members of A such that **every** scenario set containing L fails. This latter quantifier includes subsets of A that contain L and supersets outside A. Repetitions cannot help. For downward closed P this is the size of the largest minimal infeasibility certificate if finite. It is not a bound on how many tests identify that certificate.

**Theorem A (Lean [Dialogue.exactWidth](proof/LiveSharp.lean), [fixedWidth](proof/Length.lean)).** Use [BridgeLive.Channel](base/BridgeLive.lean) with one address, a singleton local reading, two selectable transmitted bits, either binary reply and two old report labels. The link may change a physical node, including budgets; it may be adversarial. A choice must be permitted and nonblocking at every possible node. The query policy sees only replies. At a leaf require a common old label y such that every remaining node meets [Enough](base/Universal.lean) for y. Exactly k queries and at most k queries have different **sharp worst-case** failure widths:

| k | exactly k | at most k |
|--:|--:|--:|
| 0 | 2 | 2 |
| 1 | 4 | 6 |
| 2 | 8 | 14 |
| 3 | 16 | 30 |
| k | 2^(k+1) | 2(2^(k+1)−1) |

By the imported [movingTransfer](base/BridgeLive.lean#L28), the second column of results (optional stopping) applies to preservation across **all** allowed downstream machines, even with the original ∀machine ∃dialogue quantifier. For fixed length the Lean statement is for the cover game; we do not silently attribute the exact-length variant to the imported theorem. [flexible](proof/Length.lean) proves fixed success implies optional transfer. Having more strategies can make feasibility easier and the certification of **infeasibility** harder. Not every instance attains either bound.

**Proof.** For a fixed action, failure is witnessed by one unsafe or blocked node, or by one bad reply. In the latter case lift each successor in that reply's certificate to a predecessor that can cause it. The same reply remains possible from every set containing those predecessors. The certificate need not grow with observation count. A choice between actions requires defeating each action, so concatenate certificates. The terminal test needs at most one witness against each of two old labels. Hence r₀=2; the recurrences for the upper bounds are 2r and 2+2r. [BinaryCore](proof/BinaryCore.lean) and [Optional](proof/Optional.lean) prove these steps.

For equality let the state be (j,b), j a natural index, b a hidden Boolean. All nodes initially have k+1 ticks and zero damage. A query spends one tick, returns the same false bit, and maps j to floor(j/2) if its low bit equals the transmitted bit, otherwise to the absorbing 0. The lane b is unchanged. At least one tick must remain. Each old label y has one-tick, zero-harm nodes for every state except j=1 and b≠y. Thus no zero-clock shortcut occurs. A length t word selects exactly one positive initial j in [2^t,2^(t+1)) to reach 1: its lower t bits read least significant first are that word. Only the opposite pair at this index defeats both possible labels. Fixed length k needs every pair in that last layer; optional length needs all layers 0 through k. Every omitted member frees a successful word. The two interval lemmas, injection into a list of numeric labels, and exact bound are machine-checked. No information is learned from replies in the extremizer. It is the **physical state transition** that makes different words matter.

**Control cases.** With the same singleton reading and a genuinely frozen link, arbitrary depth collapses to the original two-label cover test ([static](proof/Length.lean)). With k=1, both labels at j=2 and j=3 and none at 1, stopping immediately works but every one-query word fails. Padding a short protocol is not generally safe. These statements do not bound general channels with unrestricted choices of addresses or nonconstant local maps.

## 2. Information that can drift during service

One of two lanes requires work B. A private pulse services one selected lane at no harm. A common pulse services both at harm one. A word succeeds if some prefix clears the true lane without exceeding H; later actions in that world are irrelevant, as in [Drain.Code.useful](base/Codebook.lean). No continuing issuance or restart is modeled during this terminal drain.

Consider two private Boolean registers of fixed XOR z (the lane). Either orientation is initially possible. Between consecutive reads the pair may complement jointly; h bounds the number of changes in a world. There is one truthful local value per read. The selected address and arbitrary unary Boolean encoding can depend on the public transcript. No timestamp side channel, post-read lane switch, missing delivery or simultaneous snapshot. The prefix clock cᵢ is nondecreasing and gives the number of replies available **before** physical pulse i, 0≤i<N. It is common to the report class. Reads need not consume a service slot. A protocol can stop early. Its first ℓ replies cannot use later reads. We count reads, not Shannon bits of mutual information.

**Theorem B ([DriftBits.thresholdIff](proof/Drift.lean)).** For switch budgets a,b in opposite lanes the optimal worst-case number of reads to identify the lane is a+b+2. For any protocol the adversary can keep the first a+b+1 replies equal (or the entire shorter path). The first raw value is free; given a common last raw read, the next two predictions either agree, or making a single value fit both spends one switch from one of the two reserves. Identical raw values imply identical encoded replies. Conversely, alternate the two addresses and send the raw bits. In a+b+1 adjacent differences, lane zero produces at most a changes and lane one at least a+1. Equivalently the adjacent XORs repeat the target except at joint flips. Zero switches recovers the static two-bit price in [LocalControl.xorCost](base/Local.lean); this is not the unrestricted moving-wire problem.

**Theorem C ([CommonDeadline.pairIff](proof/Pair.lean)).** For exogenous signals with perfect recall, arbitrary nonnegative demands Bₓ, a common deadline N, and a common harm cap H, a causal controller exists iff Bₓ≤N for every history and

    Bₓ + Bᵧ + [i+1−H]₊ ≤ 2N

whenever opposite lanes have the same information before slot i. Here [u]₊=max(0,u). Necessity counts the shared action prefix: at most H slots can effectively serve both. The formal argument also handles early completion. Sufficiency by induction: spend a shared pulse when affordable; otherwise, inside each observation cell serve a lane with a possible demand equal to the entire remaining time. Opposite urgent lanes would violate the pair test. If no one is urgent either private action works. Perfect recall preserves every needed cut. The two-lane restriction matters: three mutually exclusive lanes of unit work, two blind private pulses and no harm allowance satisfy every pair but not the triple.

**Theorem D ([Coupled.exact](proof/Coupled.lean)).** For any family of hidden profiles (zₓ,hₓ,Bₓ), the necessary and sufficient conditions are the individual tests and this same pair test whenever

    zₓ ≠ zᵧ  and  cᵢ ≤ hₓ+hᵧ+1.

Necessity uses a possibly different colliding transcript pair for each opposed pair and any proposed protocol. For sufficiency **one alternating protocol handles all pairs simultaneously**. Apply C to worlds enlarged by their feasible transcripts. The controller need not know actual switch expenditure, budget or load. Treating each pair as if a separately chosen protocol were executable would not prove this result. Classical existence on arbitrary sets is not an efficient online implementation.

**Corollary ([Correlation.easy, hard](proof/Separation.lean)).** In either lane the possible demands are m and 2m; switch caps are 0 and m. Set H=0 and cᵢ=i+2. If the larger demand has the smaller cap, the minimum N is 2m. If the larger demand has the larger cap, it is 3m. In the first instance B+h=2m; in the second B+h≤3m, and the two heavy scenarios can collide for 2m slots. The per-lane multisets are identical separately; their **pairing** is not. This is a worst-case result, not a statement about stochastic correlations. It can be realized by single-epoch histories with unit conversion and zero extra work.

## 3. Normal operation and the five rates

On normal epoch t, new demand is Iₜ = αgₜ + fₜ. Here g counts issued improvement units, α is a specified work charge per unit, f is other added work (including charged fault migrations), r is repair capacity applied **after** the interruptible peak. Hidden histories can include distinct interruption times tₓ, with one public shutdown interface. Outstanding work at that time is given by

    P₀ = I₀,    Pₜ₊₁ = [Pₜ−rₜ]₊ + Iₜ₊₁,    Bₓ = P(tₓ)+extraₓ.
    Lₓ(s) = extraₓ + Σ(s≤j≤tₓ) Iⱼ − Σ(s≤j<tₓ) rⱼ.

**Theorem E ([FiveRates.frontier](proof/UnifiedRates.lean)).** In D replace Bₓ by Lₓ(s) for every s≤tₓ, and Bᵧ by Lᵧ(u) independently for every u≤tᵧ. This is exact. The maximum of each workload window is the peak; negative individual windows are not incorrectly truncated before addition. Lean uses addition on both sides. For fixed profiles, positive α, a nonempty family and feasibility at zero, uniform q has a largest safe integer ([maximum](proof/UnifiedRates.lean)); the finite checker obtains it as the minimum of the integer upper bounds from the individual and paired cuts. If there is no feasible q=0 it reports no rate, not zero. A fixed profile means the clock, drift, budget, faults and repairs do not change as q is varied.

**Theorem F ([Rates.steadyMax](proof/Thresholds.lean)).** With constant g=q, f and r, known interruption epoch, uniform volume across lanes, fixed caps a,b, v reads at the beginning of every emergency round and μ>0 pulses per round for D rounds:

    N = μD
    w = N if v=0, otherwise μ min(D, floor((a+b+1)/v))
    C = N − ceil([w−H]₊/2)
    feasible iff αq + f ≤ min(r,C).

For α>0 and f≤min(r,C), q_max=floor((min(r,C)−f)/α). If f>min(r,C), even no improvement is insufficient. The double bottleneck is normal drain and emergency clearance; the latter loses one effective slot per rounded-up pair of uncovered ambiguous pulses. This is one joint bound under a particular resource contract, not a conversion from intelligence into work. The proof uses [exactCapacity](proof/Pulses.lean) and the existing [flat](base/RateJoint.lean) identity, not an assumption that the controller postpones all service until decoding.

Example: a=b=1, v=1, μ=2, D=5, H=1, α=2, f=1, r=10. Then N=10,w=6,C=7 and q_max=3. At v=2, w=2,C=9 and q_max=4. [Burst.different](proof/Controller.lean) refutes use of averages without the stationary assumption: with f=1,r=2,α=1, enough immediate information and N=2, steady one passes while 2,0 repeated fails at the first peak. Their gains agree over every two consecutive epochs.

## 4. Endogenous changes and repairs

**[Feedback.reversal](proof/Separation.lean).** Initial work B≥3, one harm unit, a blind first pulse and B remaining pulses; the clock gives two fresh reports per later slot. A private first pulse preserves zero drift. A common first pulse leaves both demands B−1, but switches may now cost up to f in either world. Common-first is feasible iff 2(B−1)+min(B,f)≤2B, hence fails exactly when f≥3. The private-first branch always works. Same read clock, different reliability. This refutes exporting common-first exchange to action-dependent sensing, not [the fixed-tree theorem](base/Revelation.lean).

**[Rates.repairIff and rescue](proof/Thresholds.lean).** Select one of two preparation contracts. Check the inherited guard at every indexed phase: initial fault pressure plus created and moved ≤ repaired plus tolerance; elapsed and harm within budget. Charge terminal added work, elapsed time and harm before evaluating the resulting sensing and service regime. Relative rescue means the new route passes while the old eligible route fails; no economic objective is assumed. In the example B=4,D=6,H=0 the blind capacity is 3. Paying two rounds to restore immediate identification gives 4, but violating transient tolerance or spending three rounds defeats the repair. The example imports only the phase guard from Prep: legacy symbols/finalLoad fields are not used. A credible physical model must supply valid cumulative ledgers and their consistency; this test cannot infer them.

**[Adaptive.test and optimal](proof/Controller.lean).** For n compulsory public binary decisions, allow arbitrary nonempty or blocked hidden transitions and arbitrary public replies. Each step checks safety and nonblocking, and universally quantifies over successors. At the terminal boundary a single communication and pulse policy must work across the pooled child histories. Under the global eligibility condition, a response-contingent strategy exists iff the recursive action/reply test terminates in E's window conditions. The one-step lift from A and a sharp instance yield the exact worst-case failure width 2^(n+1) for this model as well. State must carry all physical effects and charges. Variable numbers of available service slots inside a single terminal cell are not part of this theorem. [DesignCuts.obstruction and sharp](proof/Menu.lean) give the analogous 2k bound for a nonempty pool and k public modes: one bad opposite pair per mode is sufficient and sometimes necessary.

**[DesignCuts.forever](proof/Menu.lean).** With a public state, action-dependent histories and a supplied successor relation, indefinite nonblocking operation with a shutdown option at each reachable decision is equivalent to a controlled invariant with E's checks at each chosen setup. This uses [Renewal](base/Renewal.lean). The transition law must supply feasible histories, guard and costs, including what is reachable between versions. It proves no growth, chip isolation, honest sensing or shutdown command delivery by itself. Increasing verification throughput shifts C but cannot compensate for r or μD below issued work. If resources scale with the demanded pace, no uniform ceiling follows (e.g. choose r=μ=αq+f>0,D=1,v≥a+b+2 separately for each q). That is a family of contracts, not a constructed self-improving machine.
