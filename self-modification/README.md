# Verification Limits of Recursive Self-Improvement

[English paper, 8 pages](../paper/rsi.pdf) · [LaTeX](../paper/rsi.tex) · [한국어](../REPORT.ko.md) · [Lean sources](../independent-proofs/) · [Prior-art comparisons](../prior-art/README.md)

**Can improvement run ahead of verification? Yes for some resource models, no as a universal law.** Even an arbitrarily capable successor cannot obtain different deterministic verdicts from identical complete inputs. If observation distinguishes the worlds, computation or timely transmission can still be limiting. Keep three ledgers: evidence available at the deadline, work needed to use it, and accepted work delivered.

## 1. Contract and quantifiers

An initial system S₀ proposes patches; installation of an accepted patch yields S₁ and so on. Generation n counts proposals when rejections are possible; the adopted subsequence counts installations. An arrival queue can model independent proposals, speculative descendants with a valid common reference, or concurrent branches, not a strictly sequential process in which one cannot propose until the previous patch has passed. If invalidation forces rework, include it in arrivals. For an adaptive policy, condition on the history and the particular proposal before defining its fibre.

* Capability C(n,w) may be a set of tasks passed subject to resource caps. Inclusion is an order; strict expansion is improvement. A scalar score is optional and losing an earlier capability is not monotonicity. State the evaluation population, time horizon, tolerances and non-negotiable invariants J. A safe successor satisfies J on the actual world; a universally safe one satisfies J everywhere admitted. A monotone chain preserves the preorder at every installation. Strictness infinitely often, unboundedness, and the ability to verify all proposed changes are different properties.
* I(n,w) includes internal state accessible to the checker, full admissible tool transcript, deadline and proposal identity. E(n,w) includes extra acquired data with availability time and scope. Verification targets a fixed decision a(w), not confidence. A sound approval implies the required predicate. Completeness approves all true cases. Recursive certification means a checked base and per-installation preservation obligations including future checker integrity, not circular self-endorsement.
* V(n) in S1 is a **trusted message** cost; V(R,H,k) counts partition queries and is not V(n). T and K in S3–S5 use explicit units. Raw channel bits, proof length, proof search, proof checking, human minutes, and test invocations are not interchangeable.

## 2. Which resources suffice?

| Question | Result | Status |
|---|---|---|
| Exact verdict from I | Every fibre has one answer. On mixed binary fibres the sound action is hold. | Lean `Certification` |
| Minimum extra full-state alphabet | Largest number of distinct verdicts in a fibre. For a restricted encoder use the characteristic graph; a loop is fatal. | Lean feasibility equivalences; cardinal/log and graph readings by hand |
| Distributional error | For each view keep the L most probable labels; sum omitted mass. Worst-case with shared coins: max over fibres of max(0,1−L/r). | Hand, trusted sender, r labels present in that fibre |
| One query per protected task | Exact worst case m. With two-sided error ε≤1/2 the optimal worst expected number is (1−2ε)m. | Deterministic transcript bound and scan in Lean; randomized coupling by hand |
| Cumulative work | Stable backlog iff interval excess is uniformly bounded. | Lean `Service.stable` |
| Irrevocable evidence | Exact binary slot recurrence, finite obstruction, variable-radix path criterion. | Lean `Slots`, `Deadline`, `Band`. Infinite path encoding and asymptotic corollaries by hand |

**Information vs computation.** In a finite explicit table the fibre test is decidable; for an unrestricted infinite domain it is a statement about existence of a function. A single bit can be decisive but arbitrarily costly to compute. A provider with the same blind view cannot honestly send the answer bit on two conflicting worlds. Any number of deterministic internal agents, or fresh coins independent of hidden truth given the view, cannot do better than the corresponding decision bound. Simulation can make an implicit consequence tractable. A simulation that interacts with a real environment and gets distinct feedback changes the input. Statistical independence from a proposer is not necessary; an independent fair coin is useless, whereas a correlated sensor that resolves every clash suffices. A sufficient exact witness is not automatically authentic.

**Untrusted messages.** For relation Check(x,m), let the same allowable messages be available to every world with view x. If some safe world needs an accepting message while an unsafe twin can present it too, existential completeness and soundness against all messages are inconsistent. A checked proof helps when the specification entails the property from available premises; grounded attestations change which messages a twin can supply. For probabilistic review with independent conditional miss probability at most e<1 on each genuinely bad update, r checks give miss ≤e^r by multiplication (also sufficient: an upper bound e conditional on all earlier misses). Identical failures need not improve at all. To budget total error δ over an unbounded run one sufficient allocation is δ/((n+1)(n+2)) per proposal, by telescoping and the union bound. Uniform positive per-step risk alone gives no such guarantee. A policy that **knows** the current proposal is already universally safe requires no decision evidence; the cost of establishing that premise is a separate obligation.

## 3. Regimes and boundaries

| Regime | Witness | Change that breaks the conclusion |
|---|---|---|
| A: improvement possible | Add a solver for one new task without removing any earlier one. | Finite saturated capability set. |
| B: verifiably safe | Checked extension of a finite lookup table, old entries preserved, new result checked against the task. | Specification excludes a real safety constraint. |
| C: actually safe, no universal check | Hidden bit controls a side effect; bit 0 happens to hold but bit 1 is an identical-input unsafe twin. | Prove that bit 1 is inadmissible. |
| D: additional evidence required | Reveal that bit through a reliable source. In the worst case one bit is necessary and sufficient. | Fabricable reports do not split the fibre. |
| E: checkable but too slow | One toggle per tick, n+1 independent obligations, one read per tick. | Parallel resources, a different query or a sound aggregate certificate. |
| F: indefinitely verified | At stage n add task n with a checked proof by construction. Assume unbounded fresh tasks and time; growth in task count need not expand private observation. | Stop supplying resources or valid extensions. |
| G: no infinite strict sequence | Bounded natural rank, or a mandatory deadline sequence violating S6 with fixed advice and no other information. | Remove the cap, weaken the success criterion or change the channel. |

**Indefinite adoption.** An unbounded queue is not a proof of finitely many completions. For serial generation with no speculation one waits, so elapsed time is the sum of generation and verification times, not an arrival instability. For parallel work the minimum constant integer service per tick guaranteeing backlog ≤B (including B=0) is the nonnegative ceiling of the supremum over nonempty windows of (arrivals−B)/window length, by S5. For unit review jobs this gives a throughput requirement; with variable jobs it is a work bound. For constant job size w and arrival rate λ, p workers at speed s sustain at most ps/w jobs per time unit. A rate strictly above this causes diverging backlog, equality can fail with growing bursts. For indivisible jobs, precedence, setup, interrupt cost or deadlines, a work bound alone need not be sufficient. A proposal can be withheld, throttled, or rejected even when the minimum physical resources are not available.

**When does the time threshold exist?** A permanent crossing exists exactly when the set of exceptions v≤i is finite; a temporary one only requires some positive excess. Bounded ratios require a uniform multiplicative upper bound outside a finite prefix (finite individual costs, i>0). Unbounded with no convergence requires arbitrarily high peaks plus infinitely many returns below some fixed multiple. The examples in §3 also work by changing certified task counts while holding capability fixed, or adding easy tasks while holding work fixed. Actual estimates need both resource denominators; no general speed law follows from the existence of hidden state.

## 4. Prospective protocol, not empirical validation

Freeze a task-relative order, intervention, safety conditions, information boundary and fidelity of the external reference. Hold the proposal fixed in each paired comparison. Log when each observation becomes usable, not just when a notification appears. Blind the proposer to the independent evaluation and distinguish rejected, held, unverified and verified updates. Report regressions, missed gains, per-view conflicts, probe counts, compute, waiting time and completions separately.

| Pipeline | Paired intervention and predicted diagnostic |
|---|---|
| Automated research and architecture search | Compare a fixed search interface with one extra independent measurement. More attempts without a coverage change need not resolve conflicting verdicts. |
| AI-generated training data and eval suites | Compare self-scores to sealed labels on matching inputs and measure disagreements conditional on the visible view. Test for leakage and common labeling errors. |
| Autonomous coding and self-modifying agents | Recheck a proof against a fixed kernel and exact source revision. Change an uninspected requirement in a synthetic shadow case to test dependence on point queries. |
| Successor model and recursive optimization | Freeze earlier tasks. Record set inclusion, violations of J, and whether a stronger successor only changes task scores or also changes the available evidence. |
| AI-assisted alignment, multi-agent verification | Compare adjudicators sharing all inputs to a panel receiving an additional authenticated signal. Measure conditional joint misses; do not infer independence from different names. |
| Human oversight and independent evaluation | Derive interval excess from timestamps and actual review minutes. Test whether capacity at the observed burst scale meets B. Track invalidations and rework. |
| Streamed certificates | Preserve marginal history counts while varying branching and deadline placement. Compare end-only decoding with prefix decisions and vary initial advice. |

**Operational stop rule.** A verified conflicting pair forces withholding for a zero-error internal decision, not just more sampling. Request a signal separating that pair, then check every other unresolved pair. No observed pair in a finite sample certifies nothing outside its coverage. Require a reviewed trusted base, bounded false approvals, enough capacity and a decidable acceptance contract before making a stronger claim. Tests are proposed here; no external model was run.

## 5. Residual questions

Can the logarithmic gap in slot counts in §6 be closed? What changes with bounded anticipation, randomized error, side information, unequal histories, or branch-dependent deadlines? Which deployment invariants admit short, cheaply checked evidence? How should one estimate the latent admissible class without leaking the audit itself? Which empirical processes actually instantiate this channel? See [originality status](../prior-art/ORIGINALITY.md).
