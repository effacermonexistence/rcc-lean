# RCC • Testing a replacement with limited clock reads

Ben Bae · Lua (AI collaborator) · Omar AGI | local research extension

**Main result (matched quantifiers).** With independent resets and a nonempty list of budgets, the exact universal threshold for detecting every bad replacement with a common deterministic suite switches from the **sum** to the **peak** when an exact reference is replaced by uncertainty over the old budgets. Both classes require the same maximum time n+1 to occur. See `Window.Common.matched` and `witness`.

**Strongest controlled comparison.** `Window.Coupled.controlled` in [SameInstance.lean](lean/SameInstance.lean) fixes even the binary sensor, target family, maximum reference time, test class, and criterion. Only the set of reference rows changes. For n>0 put U=n+1. Write x=qU+r, 0≤r<U. Read false at r=0, otherwise XOR the predicates q+r=U and r=1. Test the n replacements (U(i+2),0), i=0…n−1. All are genuine failures of Good for both old pools (fixedBad and genuine).

* Old pool {(U,0)}: the reference word is all zeros except for its final one. Each target flips exactly one noninitial bit, in position i+1 (zero-based); hence sum ≥ n is exact.
* Add exactly the rows (u,1) for 2≤u<U. The last target reads zero throughout the window. For each u=2…U a surviving numerical pair (u,U) is consistent with this target unless offset u−1 is read (the case u=U is the diagonal). So a single trial must include all n offsets: peak ≥ n. Conversely the full probe works. For other targets the affordable second witness is forced to be U; any agreeing pair is broken at the earlier of u−1 and the flipped bit. Higher harm on the added rows is deliberate; giving all of them zero can let a shorter row match an earlier flipped prefix.
* `five` checks the concrete gap. The last finite check separately enumerates masks and three-slot restart allocations for n=1…7 (2,590 comparisons across the two pools). This uses the proved combinatorial criterion; it does not enumerate arbitrary devices.

**Example.** Even when one deterministic experiment can refute any *particular* bad replacement, there need not be one short deterministic experiment that catches *all* of them. For the binary clock family below, at most m deterministic tests with reference depth ≤ k+1 suffice **iff n ≤ mk**. One branching test of depth two suffices for n>0 under universal outcome semantics. This does not say that running one randomly chosen path is sufficient.

## Definitions and proof map

The 85 pinned parent modules are in `base/` (source hashes in `evidence/inputs.json`). See Meter, DepthGap and Witnesses. In every transaction the device reads f(remaining time); the policy uses the output history. A live step needs a possible outcome; **every** outcome must be authorized, debit positive integer time and nonnegative harm within budget, and continue safely. A quiet state must be locked. Rest depends on the physical state, not the budgets. Only the **reference** execution is subject to the additional bound on transaction count. The replacement is compared for safety, not required to reproduce the same transcript or depth.

* `Window.exact` / `threshold`. Fix the physical state, old budget pool C and proposed pair (t,h). Ask if the same policy, whenever safe and short on all old rows, stays safe at the new pair for every device. A time-zero old row forces rest. Otherwise transfer fails at reference depth ≤ k+1 exactly when there is a list of at most k extra offsets which, together with zero, breaks every eligible pair. Eligible: some (u,a),(v,b) in C with 0<u≤min(t,v) and b≤h. Break at j if j<u and the three readings f(u−j), f(v−j), f(t−j) are not identical. **Witnesses may change with the sample list.** This admits split time and harm witnesses, not a requirement for either single row to dominate.
* Proof: shift remaining sample offsets through each legal debit and use induction on depth. Conversely compile the sorted sample gaps into a device that filters compatible rows, advances if affordable, otherwise finishes with the remaining minima. At an empty compatible slice no outcome is available. See Windows, Probe, Quantifier, Sampling. `Window.Last.leastDepth` specializes this to f(x)=[x=1]: for t>0 without forced rest or a direct (t,b≤h) witness, count distinct eligible u≥2, since offset u−1 is then necessary and sufficient for that u.
* `Window.Report.criterion`: for each new report there must exist **one** old report covering all its nodes, with a forced-rest exception per physical state. `deterministicEnough` concerns a *given* failing report system, not a single uniform test for a class.
* `Window.transcript` / `compiled`. For a single positive reference time u, a deterministic passing path exposes at most k extra offsets before u. A replacement with both budgets at least as large and the same readings at those offsets and zero inherits the passing policy. Conversely one deterministic test can enforce agreement with any chosen finite mask. Thus for these replacements testing reduces to hitting their mismatch sets. General pools are governed by the preceding pair criterion, not this single-reference shortcut.
* `Window.Fan.one` / `minimum` / `exactCost`. Put U=n+1, f(x)=[x mod U=0 or ⌊x/U⌋+x mod U=U]. Compare (U,0) with (U(i+2),0), 0≤i<n. All start alike. For 0<d<U the reference reads false; candidate i differs precisely at d=i+1. A deterministic passing trial can expose at most k such coordinates. Collect the masks; covering n singleton sets requires mk≥n. Conversely batch consecutive coordinates k at a time and compile. For n>0, k=0 no finite deterministic suite works. At depth two the branching device permits every first debit d=1,…,n. Each candidate breaks one allowed branch. The quantifier over outcomes, not free information from nondeterminism, accounts for this separation.

## Main extension: exact uniform depth and when resets matter

For arbitrary sensors and pools with at most r distinct reference times, at a fixed proposed time t, let

    B(t,r) = t ∸ 1                 if r ≥ t
             min(r, t ∸ 2)        otherwise

where ∸ is truncated subtraction. `Window.Cap.worstCase` (ClockTight) proves **k ≥ B(t,r)** iff depth k+1 transfer coincides with the unbounded residual-budget criterion `Meter.Good` for *all* such instances. `Cap.full` and `Cap.every` connect this criterion to actual tests: a full list of offsets recovers the witnesses for `Meter.Clock.fromPair`, hence safety for any reference-safe policy by `Meter.transfer`; unconditional transfer implies bounded transfer immediately. This is a bound on the depth needed to find a counterexample if one exists, not the total number of different experiments to enumerate.

Upper bound (Saturation and Sharp): a mismatch at offset j for either timer of a witness pair can be moved to the earliest mismatch of that timer, still before the smaller deadline. One position per distinct timer suffices, regardless of how many harm values or pairs occur. The timer equal to t cannot mismatch itself and can be deleted from the list. When it is absent, each eligible first timer is strictly below t, hence offsets through t−2 suffice. These two cases save the extra position when r=t−1.

Lower bound (ClockTight): set b=B(t,r), read only the last tick. Use times 2 through b+1, harm zero except at t, where harm one prevents a direct match to the target (t,0). For 0<t≤r include (t+1,0) as an affordable second witness. Each of the b first timers requires its own preceding offset, and these suffice. `extremal` uses **at most** r timers. Example: at t=101 the worst additional reads for r=99,100,101 are 99,99,100.

`Window.Portfolio.exactSum` and `coalesce`: for a single positive reference budget pair, arbitrary target set (even infinite), arbitrary sensor, and any **nonempty** list of deterministic tests with individual extra budgets kᵢ, joint rejection of all targets is feasible iff one test with Σ kᵢ extra reads suffices. Use the union of transcripts for necessity. For sufficiency split the list, compile each piece, and retain only candidates admitting some safe policy for every test. The initial reading is free in each. A compiled test rules out insufficient numerical budgets directly.

This fails for a pool. In `Window.Reset.noPooling` old times are 2,…,n+1 (zero harm); the target is (n+2,0). For the last-tick sensor **every** test with fewer than n extra reads transfers; with n there is a countertest. Thus no number of separate too-short passing trials can refute this target by an individual failure. This excludes carrying state between trials or using a different joint acceptance rule. The separation is about independent resets, not about what one could learn by integrating raw transcripts in another model.

## Exact restart criteria (Thresholds, Streams)

Take a **nonempty** schedule of deterministic test budgets kᵢ, measured after the initial reading. Let n+1 bound the old positive time budgets. Two distinct questions have exact answers:

1. `Schedule.total` fixes a single old row with time n+1. For every sensor, harm and set of nontransferring replacements, a common suite exists rejecting them all iff **Σ kᵢ ≥ n**. Use every offset for sufficiency, the binary pulse construction for necessity. Nontransfer is failure of Good. Rejection here excludes *all* policies on the replacement for some test.
2. `Schedule.peak` allows a pool of at most r distinct old times ≤ n+1. Even granting a separately tailored experiment per nontransferring target, one scheduled slot always contains a witness iff **max kᵢ ≥ min(r,n)**. Each witness violates same-policy transfer. Upper: use saturation at r or the positive debit bound n+1. Lower: apply Reset at min(r,n). Empty pools are allowed. This does not claim simultaneous rejection of every target by one fixed experiment.
3. `Schedule.aggregate` and `peaks` quantify over all finite sizes with a size-dependent finite prefix. The first property needs unbounded partial sums; the second needs unbounded individual budgets. `dominates` and `separation` prove the implication and strictly separate them with kᵢ=1 forever. These are capacity statements, not one preselected infinite list of actual test designs. A reset does not preserve intermediate state across trials.

## Closing the quantifier gap (CommonSuite, MatchedClock)

The two Schedule questions above differ in what must be uniform. We therefore re-prove the separation using **one** predicate `Common.standard ks domain`. Fix a nonempty list of extra-read budgets. For every clock (arbitrary signal type), old pool in the specified domain and family of targets individually failing Good, there must exist one common sequence of deterministic tests. Each test has one policy working for all old rows within its depth. Every target must be rejected by some test even if it is allowed a fresh policy for each test. Test design may depend on the instance, not on which target is actually presented. Intermediate states cannot migrate between tests. Outcomes of different tests are combined by disjunction of rejections.

| Old report semantics | Necessary and sufficient condition | Lean |
|---|---|---|
| Single budget (n+1,h), arbitrary h | Σ kᵢ ≥ n | Common.totalLaw |
| Nonempty pool, positive times, maximum exactly n+1 | max kᵢ ≥ n | Common.anchoredPeak |
| Also permitting empty pools and times 0, maximum allowed n+1 | max kᵢ ≥ n | Common.peakLaw |

**Upper bound for a pool.** `Common.probe` uses all offsets 0…n. On every old row it passes in at most n+1 transactions. Successful passage under any replacement policy recovers witnesses agreeing throughout the shorter time, yielding Good. One such slot suffices, filling other slots with harmless passing probes. **Lower bound.** `Common.escape` converts rejection by a suite into at least one failure of same-policy transfer. For n>0 the reset family has precisely the required maximum, no expired rows and no variation in harm. Its first failure requires n extra observations in one trial. At n=0 a nonempty schedule already has enough capacity.

`Common.matched` characterizes the gap exactly: sum ≥ n **and** each slot < n. `Common.streams` and `witness` lift the comparison to unbounded size. The standard quantifies over all sensors; the same worst-case thresholds need not hold for each fixed sensor or a particular pool. The existence of a test is not a turnkey algorithm for selecting it with unknown device semantics.

## What must survive a restart? A different, explicitly stateful model

Now combine **trusted offset evidence**, rather than OR-ing whole-test verdicts. Assume replayable, stable sensor readings for the same underlying instance, trustworthy elapsed-position labels, an exact deterministic monitor and arbitrary order/repetition. A mask always includes the initial observation. No inference from untrusted logs or changing worlds is licensed.

* `Cross.complete`: on the blackout target of the coupled family, the joint mask excludes every witness pair iff every position 1…n occurs. This is a statement about `blocks` for this instance. `Cross.lower` constructs an injection from n-bit vectors into the state of **any** exact deterministic streaming monitor: encode a subset, then suffix it with every position except i to recover bit i. `Cross.upper` gives the matching n-bit monitor. Thus 2^n states (n bits, not 2^n bits). No such lower bound is asserted under a fixed no-repeat schedule, random error tolerance, or access to a separate full log.
* `Residue.iffSame`: for arbitrary f,C,t,h, index the possible noninitial offsets by 1…t (the final dummy offset is inert). Keep an obligation for each still compatible pair; its edge is the set of future offsets that defeat it. The residual is the upward closure of these edges. Equality of residuals is equivalent to equality of all future pass/fail answers: a suffix leaves an obligation iff the suffix complement contains one surviving edge. Conversely every subset has a complementary finite suffix. `enough` constructs a monitor on reachable residuals and `necessary` embeds these states in any exact monitor. The general construction uses classical representatives; it is an existence result, not an efficient implementation. This monitor computes `blocks`; apply the separate zero-row exception before interpreting a block as a counterexample.
* This is the right-language / Myhill–Nerode reduction, not a new automata minimization theorem. Compare [Paulson, §§3, 5](https://arxiv.org/pdf/1505.01662). The specific correspondence to eligible clock pairs and the controlled threshold family are the things to check. `memory.py` separately checks minimal surviving edges against suffix signatures, including empty families and empty edges.

## Reduction and limitations

Once the offset reduction is proved, the covering calculation is elementary. Related questions: [state identification](https://arxiv.org/abs/1907.11034), [teaching dimension](https://arxiv.org/abs/1512.02181) and [partial-observation energy games](https://arxiv.org/abs/1512.04255). These are comparison points, not priority claims. The proof obligation here is realization of offset tests and necessity for arbitrary admissible devices in this model. No priority claim, empirical performance estimate, or unconditional RSI control theorem. Abstract devices need not be computable. Branch enumeration, elapsed time, reading cost, real supervision, and observation integrity are not priced by counting tests.

## Reproduce

With standalone Lean 4.19.0 on PATH, Python 3.10+ and no network required, from this directory:

```sh
shasum -a 256 -c SHA256SUMS.txt
python3 -B verify.py "$(mktemp -d)/build"
python3 -B finite.py
python3 -B memory.py
```

The first Python command compiles parent and extension modules, checks explicit names and axiom dependencies, then challenges twenty-five true typed witnesses with their negations (type-check controls, not independent proofs of negations). See evidence/logs/INDEX.json, Closure.log, CheckedStatements.log, Reject.log and evidence/build.log. The finite check compares direct recursive debit search with subset enumeration on all 16 binary read maps over positive times 1…4, 256 pools over times 1…4 and harms 0…1, eight targets and depths 1…4. It separately checks the fan sensor for n=1…100. This is not exhaustive testing over arbitrary Lean devices.
Additional checks: finite.py compares maximal rejected sets under split vs merged masks, checks the first 12 reset examples, and searches binary sensors over 5 ticks and ternary per-timer states (absent, harm 0, harm 1). The last search uses only the recursive debit algorithm, computing first separation over depths 1…6 before comparing the maximum to B. The abstract proofs, rather than the small models, establish the unrestricted quantifiers.
