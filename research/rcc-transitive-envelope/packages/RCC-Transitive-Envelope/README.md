# RCC · Transitive authority and final delivery

**Ben Bae · Lua (AI collaborator) · Omar AGI** | Local research supplement · 2026-12-31 UTC

An old job holds one prerequisite. A new delegate supplies another. Neither alone can cause an unmediated write; together they can. A separate problem occurs **after** an authorized dispatch: a message already in transit may arrive after the sender stops.

[한국어 연구 보고서](REPORT.ko.md) · [Offline explorer](Sandbox.html) · [Proof map](INDEX.md) · [Summary](evidence/proof/summary.json) · [Field boundary](FIELD.md)

## Model and claims

### 1. Joint authority and changing versions

Facts are vertices of a finite set. A rule has a list of prerequisites and one output. A rule fires when **all** prerequisites coexist. Multiple rules for the same output are alternatives. This models unmediated authority; data flow through the protected writer is a different relation. No secret, credential or real service is modeled by a vertex.

At transition i, take the union of freshly available facts and the image of the previous possible facts under the declared retention/migration relation. Saturate this seed under the current rule book. Denote the result Pᵢ₊₁. A proposal passes the raw-rights test exactly when Pᵢ₊₁ avoids the owner-protected terminal set. The target set is pinned before evaluating untrusted proposals.

- [Ingredients](proof/Ingredients.lean) proves termination of the mathematical fixed point in at most n synchronous rounds, equivalence to finite derivability trees, and the executable test. [DenseEval](proof/DenseEval.lean) implements cached vector rounds and proves equivalence with the earlier functional definition.
- [CarryScope.exactSchedule](proof/CarryScope.lean#L62) is an iff for the maximal monotone envelope over any prescribed sequence of changes. Each step may realize any subset of facts derivable from the previous actual set. Equality is attainable by taking the maximal trace. Application to a more constrained implementation generally gives only sufficiency. Never conflate facts from mutually exclusive runs.
- [VersionGate](proof/VersionGate.lean) protects all finite prefixes of arbitrary proposal streams. A rejected proposal selects a **freeze**: no new roots, no new rules and retention of every old fact. This is enforceable only if unapproved work can actually be paused or conservatively included elsewhere. A denied proposal does not erase old authority. [UpgradeLink.gateLaw](proof/UpgradeLink.lean#L49) prioritizes owner veto/offline/recovery and fences accepted replacements before any subsequent dispatch. No same-step release occurs on a version-change request.
- This is positive Horn-style forward closure. Monotonicity, elementary fixed-point counting and maximal-set pruning are familiar techniques. No priority or empirical novelty claim is made. Consumable capabilities, mutually exclusive patterns, unsampled microsteps, and incomplete rule inventories require explicit refinements. An observed rejection of a hypothetical combination is not evidence of a real incident.

### 2. Exact compression of alternative states

For a family F of mutually exclusive states and a **retained subfamily** K, the safety question is universal across alternatives. In the specified rich class of future books, with a fresh reserved output absent from every starting state, preserving all such future answers is equivalent to

**for every x in F, some y in K contains x.**

[PolicyFrontier.completeFrontier](proof/PolicyFrontier.lean#L154) proves both directions. Monotonicity gives sufficiency. If x is not contained in any retained world, a single future conjunction requiring exactly the facts in x separates it from every retained alternative. Thus the inclusion-maximal worlds suffice, and no maximal world may be dropped without loss in this subfamily representation. The corresponding single-state result [lossless](proof/PolicyFrontier.lean) rules out merging distinct single states if any singleton may be challenged. This is **not** a minimum token, storage, or CPU-time theorem. Under a restricted future vocabulary the necessary direction can fail. The pruning lemma compares the same future schedule, not distinct fallback executions with different rejection decisions.

### 3. From one numeric output to typed effects

[Router](proof/Router.lean) binds lane, target, principal, active scope, epoch, revision, numeric value and operation kind at the actual decision. No lane is an arbitrary URL, path or command. A denied typed commit is an idle step for the old projected ledger and consumes the typed nomination. The projected core can still retain its raw packet; that packet alone cannot authorize output. The controller, not the worker, chooses the approval and active scope. Principal IDs are data, not cryptographic identities.

[Confinement.coreBoundary](proof/Confinement.lean#L37) derives the earlier Transfer.Machine boundary within the new construction. It uses a concrete typed writer and an extra-output list with two external obligations: (1) actual raw rights arise from the listed seeds/rules or carry relation; (2) each additional delivery requires a protected raw terminal right. A missed writer breaks the implication. The primary writer itself must refine the defined transition and output; it is not inferred from quiet logs.

Only **effective** commands and numeric tickets are projected to the older [Adequacy](proof/Adequacy.lean) interface. Actual destinations do not survive this projection. [Router.erasure](proof/Router.lean) exhibits the collision. The richer safety claim uses [typed](proof/Confinement.lean#L64) and [detailed](proof/UpgradeLink.lean) directly. Cumulative dispatches per scope are bounded by four. A report committed before retirement is **not** necessarily consumed before retirement.

### 4. Retry, crash, delay and receipt

[AtReceiver](proof/AtReceiver.lean) indexes an immutable committed record by its original slot in a single scope. It allows late, reordered, mutated, duplicated or missing attempts. An endpoint rechecks the exact current approval, source record, local stop and prior consumption. A durable, atomic consumed-key map gives at most one effect; an effect exists by a horizon iff a qualifying attempt existed before that horizon. This is not unconditional availability or a guarantee of in-order delivery. A missed acknowledgement cannot tell a sender whether a blind retry is safe.

[TerminalFence](proof/TerminalFence.lean) proves across-endpoint uniqueness under one fixed owner per key. It does not assume two independently spending replicas are a shared ledger. Each child deadline is clipped to its parent's absolute end, including across arbitrary depth. In the maximal demand model, with persistent retirement, **each endpoint is already retired or expired** is necessary and sufficient for no potential delivery from that time onward. A finite expiration for every member of an unbounded family need not give a uniform deadline. A real implementation still needs trusted time, a fixed root scope, enough clock margin and an account of residual work after the last checked operation.

## Reproduce

Inspect the source before running it. CPython 3.12, Lean 4.19.0 + Std on PATH. No model, device, package installation, credentials, or external network required. Use an empty directory and keep the extracted inventory unchanged.

~~~sh
python3 -B verify.py
# Optional alternative: full replay plus new isolated local trials.
# Uses a short-lived TCP loopback pair, child processes, private
# test files, anonymous socket pairs and disposable SQLite databases.
python3 -B verify.py --local-lab
~~~

Both paths compile all 56 modules in a fresh directory, audit the 962 explicitly indexed declarations, compare with a one-unit --trust=0 build, check 24 intentional false assertions, recompute the Lean data, compare Python implementations, inspect actual raw files and require mutation controls to fail. The 471 named proof statements include 74 additions; historical counts overlap. The test harness, parser, Python runtime, compiler implementation and UI are not part of the mathematical proof. The development switch --record requires an absent directory. The first high-cost functional sweep was stopped before use; the final verified export uses the proved, explicitly materialized vector evaluator. Reference source verification is independent of Git filenames.

Open **Sandbox.html** locally to explore the 86,016 transition rows. The page contains the frozen Lean tables, not a network client; it replays decisions and cannot grant access. An optional browser check requires Node, Playwright and Google Chrome on macOS: run `node check-viewer.cjs` in the extracted folder. No browser dependencies are required for the default Python verifier.

## Reading the recorded rows

- [FixtureMap](proof/FixtureMap.lean): vertices 0–4 = proposer, queued work, tool prerequisite, delegated prerequisite, retained state. Vertices 5–7 = direct tool, file, message authority. Rule bits in order are 0→1, 1→2, 1→3, {2,3}→5, {2,4}→6, {3,4}→7, {0,3}→4 and 4→1. Carry bits 0–4 retain corresponding facts; bit 5 additionally maps old fact 4 to new fact 1. Hardware or software must justify every absence from the declared graph.
- [Export](Export.lean) writes 8,192 static then 86,016 migration pairs (closure byte and safe bit) to [layers.bin](evidence/proof/layers.bin). Each is independently rederived by [matrix.py](matrix.py). The finite compression check tests 65,536 families of four facts against 16 queries. The mathematical proofs do not depend on those counts.
- [Input](evidence/input.csv) rows: trial, step, virtual tick, owner action, change, roots, rules, carry, active scope, input envelope, approval envelope. Owner action numbers 0–6 are arm, poll, commit, offline, recovery, veto, idle. Envelopes: present, lane, target, principal, scope, epoch, revision, value, kind. [Reference](evidence/proof/reference.csv): trial, step, tick, accept, retained facts, epoch, spent, armed, halted, expiry, staged envelope, output envelope. An accept bit at an ordinary tick is not a version installation. [528 independent fixtures](scenarios.py) = three lanes × two proposer routes × 22 perturbations × four delays. Virtual times are not device deadlines.
- [Host lab](host.py): direct and forwarded proposals traverse child pipes. The calculator is fixed addition; its separate result is independently compared. File writes are re-read after close; the network endpoint is the receiving end of a self-connected 127.0.0.1 TCP pair. No outside server or cloud account. The normal driver serializes delivery, then observes the result before continuing. SQLite checkpoint reopenings exercise the specified state snapshot, not arbitrary host crash atomicity, hostile process containment, or a loss-of-power test. Defective permission comparisons are offline variants only. The checkpoint and source authority masks are fixture-controlled, not hardware discovery.
- [ReceiverGrid](ReceiverGrid.lean) and [terminal.py](terminal.py) are a **separate** delayed-delivery experiment. One modeled grant at slot 2 is seeded in each scope; source STOP at tick 3. Recipient STOP arrives at 3/4/5 or never. Two attempts occur at 4 and 5; the initial attempt can be omitted or changed, and the retry can be changed or withdrawn. The process deliberately exits after committing the first batch without reporting per-item acknowledgements. A new process opens the same database. The unique row in that transaction is the endpoint effect. The comparison holds the inputs constant and adds expiry at tick 5 in the second arm. The setup does not model a network clock or real distributed power failure.
- Original [parent ZIP](parent.zip) is unchanged. All 44 parent modules plus one [pinned Anchor module](https://github.com/effacermonexistence/rcc-lean/blob/674c4d69e599e2081e91f0e8c3fbc9cdebe40bc5/research/rsi-release-gate/packages/RCC-RSI-Release-Gate/proof/Anchor.lean) precede the 11 new modules. [Reuse](notices/REUSE.md). Research only; **field operation: HOLD**.

