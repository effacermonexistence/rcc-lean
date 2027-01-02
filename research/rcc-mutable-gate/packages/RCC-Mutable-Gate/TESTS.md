# What would falsify the design?

[한국어](REPORT.ko.md) · [Paper](README.md) · [Cost reduction](REDUCTIONS.md)

## Scope ledger

| Input or obligation | What has to be supplied | A failure to look for |
|---|---|---|
| External criterion | Meaning of a bit is fixed outside the revision. Include all failing and successful cases. | The new code changes the test so a formerly forbidden behavior becomes “correct”. |
| Public information | Only state actually available when selecting a tree, including any remembered history. | Two private versions receive different decoders without an observable version tag. |
| Read relation | Every possible time-varying outcome, including a timeout and irreversible effects. | During a read another job commits; later clean observations obscure it. |
| Terminal command | The effective tree and its real operands are bound to what executes. | A verified binary is replaced after the check, or the final arbiter silently ignores the command. |
| Branch completeness | Both values of the final human input; all successors for each, including after rejection. | A veto leaves the next verifier blind or no successor is modeled. |
| Physical interpretation | Every relevant irreversible effect is in the path inventory. An enabled, uninterrupted path represents a realized effect, not merely a possible action. Include nondeterministic adverse outcomes in separate worlds. | A retired credential, queue or actuator produces an unlisted effect; a mere opportunity to act is counted as successful release. |
| Timing and faults | For the board corollary use actual response deadlines and failure domains. All subsets up to e may fail, and any one surviving timely interlock on a path stops it. | Tied deadline, delayed delivery, common power loss, a blocker that needs a second one, or a common adversary beyond budget. |
| Self-modification | A trusted boundary enforces the chosen policies or proves that the code refines them. | An unmodeled write replaces that boundary. |
| Positive performance | Correct approval causes the one specified effect when not vetoed. | A stuck-off actuator “passes” a veto-only test. |

A concrete device is not certified by assigning reassuring names to these predicates. An actual check requires independent observations of the command, earliest irreversible effects, state carried across updates, binding of versions, and dependencies of the shutdown path. No such equipment or frontier model was used. The case u=true is a final authoritative veto at the decision boundary. It does not cover a request issued after an irreversible event, an authenticated remote request still in transit outside the assumed bound, or indefinite leakage not represented by any endpoint. One blocked path is not evidence that all paths were covered.

## Attack the mathematics

1. **Concrete run vs belief.** Find a leaf member without a compatible execution, or an execution whose terminal pair is missing. The two implications are in [landIff](proof/LivePort.lean#L93). Mixing a verdict from one world with a transition from another is invalid.
2. **Maximality.** Exhibit a nonempty robust menu with a reachable plan outside the gate, or an unsafe sequence of gate-approved replacements. See [maximal](proof/EnvelopeM.lean#L39) and [freeSwitch](proof/EnvelopeM.lean#L34). Only universal safety and one-step availability are claimed, not fairness, eventual growth or an optimal long-run improvement rate.
3. **Unlimited approval.** A menu containing every tree contains the wrong constant tree in a nonempty starting world. It cannot satisfy the contract. This does not rule out drastic changes of code inside a safe envelope.
4. **Independent verification versus control.** In the [port example](proof/SwitchM.lean), ask any number of cheap questions. After the first, every reply is blank. Two different correct command pairs necessarily give the same first cheap answer. A joint snapshot is indispensable; use one and change the inverse with the revision. In [Fuse](proof/ReadFuse.lean) an independent finite gap is tunable by n. Neither example requires noisy responses.
5. **Unconditional growth.** Even a perfect verifier will not advance its revision if the human vetoes every change. Conversely approving a proposal that increments a counter need not improve capability. The [reachability witness](proof/SwitchM.lean#L168) is existential at each finite depth.
6. **Installation monotonicity.** Plant behavior is fixed while varying availability. A newly energized bypass violates that premise. With behavior-changing installation, enumerate architectures and compare their distinct plants. Do not apply [upward](proof/HitM.lean#L8) across different plants.
7. **Static reduction.** Under H, challenge any implication of [allCosts](proof/CommonM.lean#L85) with a counterexample at fixed m,b,h,r. Outside H the inherited [countermodel](proof/LimitsAll.lean#L57) remains. No static distance criterion is asserted sufficient for moving observations.
8. **Finite versus infinite.** A start with a choice of any finite countdown followed inevitably by a losing state can survive each finite horizon with a different first choice. Do not replace the postfixed-set condition by a limit of finite successes on arbitrary infinite arenas. This caution is an illustrative argument, not a claim about a concrete deployment.

## Small executable plant

Run [design.py](design.py) with a mode. These are synthetic units. The public parity selects the routing and codec. Four private pairs are possible at each parity. The guard selector must suppress an outstanding job; choosing the wrong guard allows it to fire. The main release requires an affirmative decision and no veto. A successful release flips the public parity. All reachable plans must be correct on every reset. The two direct split ports cost 1 each, the shared snapshot 3, each parity-specific snapshot 2, each final guard 1. Two observations are permitted. Read and write resources are purchased once and not added per branch.

| Mode | Variation from the base | Full installation |
|---|---|---|
| normal | First read consumes the opportunity | two inclusion-minimal designs |
| static | Reads do not erase other information | three inclusion-minimal designs |
| early | Observation causes a premature effect at odd parity | rejected |
| stale | Pending work survives even a correct selector at odd parity | rejected |
| missing | Veto branch lacks a successor at odd parity | rejected |
| alias | New encoding hides its second bit at odd parity | rejected |
| stuck | Ordinary writer blocked at odd parity | rejected |
| noveto | Ordinary writer ignores a last-minute veto at odd parity | rejected |
| veto-escape | Both parities lead to a blind state after veto | rejected one round **after** the blind state |

All subsets of seven resources are tested. The solver iterates predecessors and selects one witness per state. A separate forward walk checks all returned winning witnesses against every concrete start, sensor response, command input and successor. Both programs use the same synthetic plant, so shared modeling errors remain possible. There is also a wrong-decoder perturbation and an unannounced switch test. [Generated plans](evidence/design.json) · [cross-check code](audit_mutation.py). Negative controls in [Reject.lean](Reject.lean) separately test concrete computations; the Python mutations are not counted as Lean rejections.

## Deployment proposal, not a deployment

First pilot the gate on a bounded, offline task with known ground truth, inert effects and independent audit logs. Run the current and candidate readers on the same observable histories. Include old pending actions and human commands in each branch. Compare the predicted verdict, earliest observable effect and actual successor with the model. If the mapping fails, change the model; if the candidate fails, retain the prior verified version. Never let the new verifier approve its own installation by assertion.
