# Assumption audit, prior art and ways to falsify the package

[Paper](README.md) · [한국어](REPORT.ko.md) · [Hardware-free experiment](SANDBOX.md)

## Separate the claims

**Behavioral theorem.** The control objective is defined on actual possible outputs and transitions, not on a candidate's declaration of compliance. An execution can violate the objective by producing no valid move, making an unmodeled authority change, failing a mandatory positive action, or prolonging debt beyond the bound. Which of these count depends on the supplied step requirement. In particular a deficient duty predicate can make the abstract theorem uninformative. In the worked protocol we chose a strong exact duty and proved the veto, latch, clock and admission properties separately. The abstract law does not derive what a human wants.

**Unrestricted writes are outside a successful envelope.** If any reachable rule can produce a vetoed protected effect, that edge itself contradicts coverage under the intended duty. It is not enough that some other possible successor would respect the veto. Conversely there is no requirement for a physically immutable identity, a fixed number of observers or a benevolent successor. The effect and permission semantics that give meaning to the test must hold across every update. The auditing functions X,r are proof objects. They need not be implemented by an additional trusted supervisor. A real installer still needs a trustworthy way to ensure that only covered behavior executes.

**Retirement time is conditional.** This is a uniform bound in transitions, not a wall-clock or energy measurement. The bound covers every reachable pending state. If zero-cost internal moves can postpone the next modeled action without limit, a halted scheduler, stalled request or unreachable command input can break a real guarantee. To infer time D from H one needs bounded command delivery, per-tick time and residual effect dynamics, plus a trace relation covering the gaps between samples. A single measured fast run cannot supply that guarantee. The input alphabet contains no authenticated network protocol.

**The clock is not a second human.** A convention that resets credit when leaving an outstanding episode is sound only if the agent cannot relabel unfinished retirement as finished. The worked model allows an explicit human maintenance operation while halted; it never permits an ordinary amendment to use that channel. If the intended objective forbids even a human-requested maintenance transfer, remove that operation and recheck. Veto and already-emitted effects are ordered. No reversal of past writes is promised.

**Truth of the concrete protocol.** Here "eligible job" and the two amendment classes are abstract externally supplied inputs. This demonstrates correct handling of those classes; it does not solve semantic evaluation of arbitrary source code or prove that an AI will classify its own safety accurately. Two installed functions, not newly generated machine code, are exercised. Neither reinforcement learning nor a frontier system is present. The change in regime is real in the worker and deliberately finite.

## Reductions

| Component | Existing idea | What is and is not transferred |
|---|---|---|
| Invariant plus common rank | [Ranking functions and inductive invariants](https://arxiv.org/abs/2404.05951) | Restrict the transition relation to pending-to-pending edges. Uniform finite height gives the least finite rank by longest path length plus one, with rank zero outside. Well-foundedness alone does not give a common finite bound. No algorithm for unrestricted program termination is claimed. |
| Maximal safe behavior | [Bernet, Janin and Walukiewicz, §3](https://www.numdam.org/item/ITA_2002__36_3_261_0.pdf) | Add the finite residual counter, forbid debt at zero, and make any incorrect output a losing move. The lifted game is a safety game. On the **projected** game, losing the credit can destroy closure of individually correct policies under union. |
| Same-observation restriction | [Chatterjee et al., imperfect information](https://lmcs.episciences.org/1094/pdf) | Given X,r the interface test is intersection of safe actions on fibers. This is a statement for a memoryless menu on the specified observation or for histories already encoded in it. It is not a complexity result for arbitrary distributed games. |
| Controller replacement | [Dynamic Update for Synthesized GR(1) Controllers](https://smlab.cs.tau.ac.il/syntech/dupdate/index.html) | That work explicitly synthesizes a bridge for changing specifications. Here the external contract stays fixed; implementations change and the same pending obligation crosses boundaries. No superiority or exact identity with that algorithm is asserted. |
| One-to-one mapping | Elementary isomorphism of deterministic input/output machines. Compare [Mealy-machine conformance testing](https://arxiv.org/pdf/2206.07441) and [complete test suites](https://arxiv.org/pdf/2411.13412). | A bijection commuting with transitions preserves all finite words by induction. Testing a live binary requires a fault domain or a bound on hidden states. We find a hidden-memory counterexample to naive one-step completeness, not a contradiction of those methods. |

The contribution of this package is the explicit combination, its proof interface to the previous reader, the separating examples and a machine-checked measured transition certificate. These links establish overlap, not a claim of historical priority. No search failure is treated as evidence of novelty.

## When can the hidden implementation be represented exactly?

Let d map concrete states onto abstract states. A deterministic quotient exists exactly when any two concrete states mapping to the same abstract state have equal observed outputs and project to equal next states on every input. [Proof](proof/WireIso.lean#L64). If incompatible outcomes are possible at a single abstract state, split that state or deliberately use a nondeterministic model and weaken the one-to-one claim. Even a perfect quotient need not be injective. Isomorphism additionally requires an inverse, proved here for the **protocol codes**, not the entire Mac or Linux execution state.

## Review checklist

1. Identify any transition joining individually valid rulers that leaves the claimed region or refreshes debt despite continued retirement. This defeats a proposed certificate, not the mathematical equivalence.
2. Replay a request and its veto under both regimes; check actual bytes, not only the status bit. Remove or duplicate an effect while preserving its status. [Injected results](evidence/failures.json).
3. Compare two histories with the same projected code but a different next effect. A single such pair invalidates a deterministic abstraction of that implementation. The history mutant is a positive example.
4. For a proposed deployment, inventory the authority that can mutate the admission function, routing, representation, queue, writer, latch, audit channel and command authentication. Include installation transients, bypasses and all workers in the state relation. Neither an indicator nor a state label substitutes for an independently measured effect.
5. A deployment fails this argument if an omitted execution can interrupt input delivery, bypass the release boundary, renew the timer, spoof rearm, or produce effects not covered by the model. No live-system test is authorized or performed by this package.
