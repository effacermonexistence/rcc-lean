# Fault envelopes through recursive modification

Ben Bae · Lua (AI collaborator) · Omar AGI. Formal mathematics only. [Korean report](REPORT.ko.md) · [Theorem map](INDEX.md) · [All named declarations](evidence/logs/INDEX.json).

**Question.** Can bounded fault exposure be derived from a rule for fault creation, migration and repair rather than assumed as a global constant? For the discrete model below, yes. The disturbance relation and the effects of recovery are specified assumptions. No chip, operating system or running service is being certified.

### The model and exact certificate

A state encodes the score and version, including persistent effects on future update rights. A controller chooses an action from its declared observation; every allowed disturbance follows. The coordinates of a hidden nonnegative load vector are not given to that controller. At a transition, inherited load is routed, new burden is added, the transient exposure is tested, and repair is subtracted with truncation at zero. Earlier unused recovery capacity does not carry forward. All choices of disturbance are allowed at each reachable state. The equations are not valid for arbitrary burden-dependent selection of the transition.

A route has a pullback on masks: total load of a mask after routing equals that of its pullback before routing, for **every** possible vector. This admits merging, permutation, retirement and no copying. Let H(s,A) bound total outstanding load in mask A. For each chosen action, possible successor t, pulse with new load b, repair r and pullback R, and masks B contained in A, the required inequality is

    H(s,R(B)) + b(B) <= H(t,A) + r(B).

Use H(s,R(A)) + b(A) for the pre-repair test. Together with initialization, steady duties and a common closed action per observation, these inequalities are necessary and sufficient. The inequality for one step is sharp by choosing precisely the positive residual coordinates inside A. The least profile for a fixed policy on reachable states consists of actual per-mask maxima. They need not be attained on the same history. The whole-state bound in Game is an upper consequence of the safety test, not a bound on all reachable loads assumed in advance.

[ClosureLaw](lean/ClosureLaw.lean) derives a specialized equivalence with the previous execution contract plus a handoff checkpoint. The human command and actuation channels use two count decisions; the actuator and trial verifier may see different load masks. The trial error allowance is the sum of accumulated prediction misses and the outstanding burden in the trial mask. The underlying truth labels, actual definition of off, majority operation, transition model and latch behavior still have to be justified. The model tests transient and installed checkpoints, not unmodeled continuous time. Strictly bounded irreversible damage and infinite score growth retain their earlier meanings.

### Memory and limitations

For any two nonempty bounded sets of possible vectors, dominance on all subset-sum threshold tests is equivalent to dominance after every common finite sequence of allowed pulses followed by a total-load test. The converse requires just one selective repair. For a universe of n named sites and total load at most n(n+1), every fixed-width exact summary for **all** these sets needs at least 2^n − 1 bits. Construct a separate point for each nonempty subset S, with value 2n+1−|S| on S and zero elsewhere. Its S-sum is uniquely maximal among the points. Include zero and an arbitrary selection of the other points. A single complement repair plus a total test reads each inclusion bit. [Bits](lean/Bits.lean) proves the counting lower bound, not a matching bit-optimal encoder. It is neither a necessary message width per update nor an unconditional lower bound on a specific implementation's memory.

[Refute](lean/Refute.lean) separates independent marginal bounds from simultaneous load, exhibits a merger and gives a copying counterexample. The exactness claim fails for unrestricted duplication. In [Repair](lean/Repair.lean), a two-class alternating example includes both transient exposure and recurring service, connects the quantitative thresholds to the previous trial game and proves explicit one-unit failures.

### Independent comparisons

- The single-coordinate recurrence is of reflected workload type. Compare [Le Boudec & Thiran, Network Calculus, backlog bound](https://leboudec.github.io/netcal/latex/netCalBook.pdf) and [Castro & Liskov, proactive recovery](https://www.usenix.org/conference/osdi-2000/proactive-recovery-byzantine-fault-tolerant-system). A service promise still needs an external justification.
- Per-mask upper limits are linear templates, not a new invariant principle. See [Gawlitza and Monniaux](https://arxiv.org/pdf/1209.0643). The relevant extra claim here is the exact transformer for this particular restricted pulse family and its converse by selective repair. The 0/1 support-function family is not assumed to be submodular.
- Selection over observations is a safety-game problem; compare [Chatterjee et al.](https://arxiv.org/pdf/0706.2619) and [partial-observation energy games](https://arxiv.org/pdf/1512.04255). This work gives an existence criterion for a fixed observation interface, not a general decision algorithm on arbitrary graphs.
- The summary lower bound is a distinguishability argument. Compare [zero-error function computation](https://arxiv.org/pdf/2402.01549). It remains open here whether this exact polynomial-load family or an equivalent result is already published. No historical novelty claim.

### Reproduce

Use actual Lean 4.19.0 bin on PATH and Python 3.12, assertions on, no packages. From this directory:

```sh
set -eu
sha256sum -c SHA256SUMS.txt
work=$(mktemp -d)
python3 -Bu verify.py "$work/build"
cmp "$work/build/logs/INDEX.json" evidence/logs/INDEX.json
python3 -B finite.py > "$work/finite.json"
cmp "$work/finite.json" evidence/finite.json
```

[Build receipt](evidence/build.log) · [Statements](evidence/logs/Results.log) · [Axiom dependencies](evidence/logs/Closure.log) · [10 deliberate type errors](evidence/logs/Reject.log) · [Auxiliary finite checks](evidence/finite.json).

The 80 required dependencies were verified against the build sources of [Cross-Authority](https://github.com/effacermonexistence/rcc-lean/tree/8291b2abdd26785c4a97a128ded64ba364b7ebc4), original archive SHA-256 63f40e69355d26b0af0a7fda99a75fa5811a45bbfd53e608228c149ed06ae214. The [manifest](evidence/inputs.json) maps upstream archive/member names to the staged source hashes. Inherited collision handling: the Lua Stack and Adaptive modules use EventStack and BoundaryAdaptive, with the corresponding imports as in the previous integrated build. No previous file is edited. An initial index request incorrectly named a sibling module outside this dependency closure; the corrected verifier audits the whole imported closure and was run from a fresh directory.

Finite checks enumerate 73,584 two-site profile transitions; 27,648 bounded alternating designs with bursts, capacities, and slopes; and all inclusion codes through n=4. They are not measurements of physical hardware.
