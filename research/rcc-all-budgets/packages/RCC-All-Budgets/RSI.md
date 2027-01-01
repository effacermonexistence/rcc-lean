# What can a recursive self-improvement system use?

**Use the result for one specific job: design the reader deciding whether a particular, frozen proposal may cross a release boundary.** It does not itself provide the safety predicate, the independence of the reporting channels, or a physical mechanism that enforces rejection.

[한국어](REPORT.ko.md) · [Game and cost theorem](README.md) · [Versioned Lean model](proof/Rounds.lean) · [Counterexamples](proof/Version.lean)

## 1. A protocol with a formal boundary

Let $x$ be a public configuration (including the current trusted version), and $w$ a possible world for one proposal. A table $C_x$ maps each world to a correct binary disposition, e.g. hold or admit, and a truthful reply per coordinate. A common installed panel is reused **between** stages; the no-repeat and damage budgets reset **within the model** at each stage. They are conditional worst-case caps per stage even after the prior history, not an assertion of statistical independence.

- Before revealing the actual world, choose one tree indexed by the current public configuration. Its depth must be at most $m_x$.
- Keep the version, artifact, meaning of each response, protected predicate and execution target fixed over the decision. An accepted history must be compatible with the very world to which the decision is applied.
- Let $S$ be the proposed invariant of admissible states. The effect relation $E(x,w,a,x')$ is allowed to be nondeterministic. It includes what actually happens after the disposition, including pending actions if these are in scope.

**Reader requirement.** For every $x\in S$ the binary task is nonconstant, the table satisfies H on the fixed, distinct panel, the static distances pass, and the exact cost fits $m_x$. The nonconstant condition is a simplifying regime assumption; constant decisions are easy separately. A single family of version-indexed exact trees exists iff all the per-stage budgets pass under those assumptions. [Schedule theorem](proof/Rounds.lean#L62). This is mathematical existence, not a complexity bound on constructing a uniform compiler for infinite configurations.

**Separate effect requirement.**

$$ x\in S\ \land\ E(x,w,v_x(w),x')\quad\Longrightarrow\quad x'\in S.$$

It concerns **both** hold and admit. It is not inferred from vote counts. For an exact tree, requiring every admissible executed step from every protected state to preserve S is equivalent to the effect requirement. Sufficiency follows from the reader's target correctness. Necessity uses the [truthful execution](proof/Rounds.lean#L24) available at every world. [Both directions](proof/Rounds.lean#L88).

**Combined theorem.** Within this regime, the existence of an exact decision family preserving the invariant on every modeled step is equivalent to the conjunction of the reader and effect requirements. [Rounds.exactGate](proof/Rounds.lean#L115). Starting in S, any modeled run whose every transition follows such a decision remains in S at every finite index, including indices of an infinite execution. [Induction](proof/Rounds.lean#L103).

This is local closure over **all** protected states, a stronger criterion than safety on one actually reachable trajectory. It is not an equivalence for safety alone: permanently refusing all changes may be safe without meeting the decision standard. The effect relation need not be total. Execution progress, strict improvements, continued availability of a supervisor, deadlines in physical time and non-vacuity of a real run require separate arguments.

## 2. Two minimal failures

**Unsignaled version switch.** In one version every channel returns the bit; in another it returns its complement. If the version is provided reliably, $2b+h+1$ distinct sufficient slots recover the bit [exactly](proof/Version.lean#L14). Without version information the pair (old, false) and (new, true) has identical responses on every channel. No number of reads can recover the answer [even without damage](proof/Version.lean#L51). This is ambiguity between possible fixed versions. Allowing the meaning to change mid-query only enlarges the adversarial possibilities unless additional constraints or telemetry are added.

**Perfect decision, ineffective veto.** The two toy plants have the same one-read table. An unsafe effect occurs if approval is given for a disallowed world, or if a veto is ignored in that world. Both pass the reader requirement. Only the plant respecting the veto satisfies the per-step invariant. [Checked separation](proof/Version.lean#L90). This is a model of the missing link, not a trial of a real actuator.

These examples explain the boundary behind the [Black-Box Simplex safety theorem, Theorem 1](https://arxiv.org/pdf/2102.12981#page=7): its assumptions include the safety of an initial sequence and correctness of a decision module. Our effect contract is different, but it plays an analogous role. [AI Control, §3](https://arxiv.org/pdf/2312.06942) evaluates oversight protocols empirically; an observed monitoring rate is not a deterministic per-stage bound.

## 3. How to decide whether to pilot this

| Evidence needed | Suggested acceptance test | If missing |
|---|---|---|
| Explicit disposition | Independent oracle for a bounded class of proposed changes, including violations and valid changes | No defined target function |
| Version and proposal binding | Deliberately change the candidate between checks. Old results must not authorize the new artifact | Invalidate the decision and restart on a new snapshot |
| Truth table | Enumerate worlds or prove a sound abstraction including every modeled fault mode. Audit H and cross-label separation | Use full minimax for a valid non-H table. Do not score an invented table |
| Fault ledger | Map shared data, reviewers, runtime and correlated failures to the number of **records** they can corrupt or suppress | One underlying failure may consume many slots; no justified b,h |
| Decision-to-effect correspondence | Independently observe that the veto prevents the protected effect and that permitted updates preserve the next regime | The reader alone cannot certify control |
| Progress | Require useful updates and bounded latency separately | Safety may coexist with a frozen system |

**Current status.** Mathematical proof, finite adversarial replay, a synthetic reader, and negative controls. No frontier model, model weights, actual deployment system or physical shutdown equipment was tested. A bounded shadow deployment with a trustworthy oracle and no authority to actuate would be the appropriate next evidence stage.
