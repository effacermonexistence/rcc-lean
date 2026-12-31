# RCC · Can a sandbox stand in for a second machine?

Ben Bae · Lua (AI collaborator) · Omar AGI | Offline research supplement

[한국어 보고서](REPORT.ko.md) · [Mathematics](proof/Adequacy.lean) · [Index](INDEX.md) · [Recorded checks](evidence/proof/summary.json) · [Timing record](evidence/timed/timed.json)

**One owner, two roles.** An arbitrary worker may send a proposal or no proposal. Only the receiver decides whether to arm, commit, invalidate an epoch, recover or permanently retire this scope. The terminal action is a numeric record in an isolated, disposable SQLite table. A human veto here means a local owner transition, not a voice, email, or remote command that has not arrived.

**Result:** for a fixed observation alphabet, every finite observed prefix of every admitted implementation trace must be covered by some allowed model trace to transfer **all** safety properties on that alphabet. This is necessary and sufficient; equality of complete traces is not required. A narrower argument may suffice for an individual claim. It does not turn a finite sample of simulated runs into a proof about a real system.

## Read the proofs in this order

1. [Adequacy.exact](proof/Adequacy.lean) is a safety-language theorem. A safety violation has some finite witness. If a real prefix is absent from the sandbox, the safety property excluding exactly that prefix is a counterexample. Conversely, any finite violation in the implementation would replay in the sandbox. Different prefixes may use different witnesses. Eventual service is a counterexample for liveness. There is no claim of mathematical priority.
2. [Transfer.Machine](proof/Transfer.lean) makes two crucial obligations explicit: real protected state must implement the transition, and the full list of endpoint effects must match each abstract step. [Transfer.allSteps](proof/Transfer.lean) is then independent of worker choice, even for changing, adversarial or adaptive proposals. A machine satisfying these obligations has its owner commands, clock and observed packets covered by the sandbox. Neither the worker's private state nor an unmodeled side channel is part of that observation. A real deployment still needs a refinement and complete effect boundary. The additional-channel counterexample is intentional.
3. [OwnerLock](proof/OwnerLock.lean) checks the exact typed proposal again at use, including epoch, next revision, value, operation class, budget, time and latch. It proves monotonic accounting, a per-scope lifetime cap, no revision replay, old-epoch rejection across recovery, and permanent retirement after a local stop. The abstract transitions are atomic. Time statements compare the receiver's clock; a wall-time claim requires a trustworthy bound on the clock and the last physical step. There is no protection from privileged storage rollback. Epoch numbers do not authenticate a sender.
4. [Partition](proof/Partition.lean) proves the difference between a stop that the owner accepts and one hidden from it. With last local arm time bounded by G, lease span S, clock under-read bounded by J and post-commit tail T, the load is silent from G+S+J+T provided all effects have the stated origin. This is not a bound from an unrelated remote request. Re-arming without limit voids the conclusion. Two independently spending replicas with the same budget can overspend it. Erasing the persistent epoch can resurrect a stale proposal.
5. [Handoff](proof/Handoff.lean) uses a **separate** authoritative issue-time clock. With integer worst delivery delay Δ and required w>0 usable ticks starting on receipt, keeping the endpoint dark from D after issuance is feasible iff Δ+w≤D. A delay measured from when a packet arrives is not a freshness bound from issuance. This is not claiming that the SQLite fixture verifies remote issue times. Its owner arms locally; no network renewal API exists.
6. [Examples](proof/Examples.lean) shows useful output, not just an all-deny policy. The proposal stream grows a square table. This is an intentionally small capability language. No frontier weights, external model calls, training run, AI lab or electrical actuator were tested.

## Reproduction

Inspect the sources. With Python 3.12, Lean 4.19.0 and Std installed, from an unmodified extraction:

~~~sh
python3 -B verify.py
# Optional on a non-root Mac with Apple Python via Xcode/CLT and sandbox-exec:
python3 -B verify.py --mac-lab
~~~

Both paths rebuild from an empty directory and audit declarations twice, including a concatenated --trust=0 check. The verifier requires false controls to fail on the intended lines. It recreates the standalone receiver and the Air input bytes, replays the archived traces using Lean, and compares actual database readbacks, not just return messages. The optional live bench also runs a new local copy of the receiver and a new local clock experiment. No network listener, account transfer or change to OS settings. Run in an isolated working directory. No experiment restarts a computer. The development-only --record option requires a new, absent proof log directory.

## Executed paths and what they test

* **Matrix.** 480 separately initialized test scopes × 26 transitions = 12,480 rows. [Events](evidence/events.csv): trial, slot, timestamp, action, packet epoch/revision/value/kind. Actions 0..6 = owner arm, worker offer, owner commit, detected disconnect, owner recovery, owner stop, idle. Time is virtual, ordered and integer. [Reference](evidence/proof/reference.csv): trial, slot, time, epoch, spend, armed, halted, expiry, pending flag and four fields, emitted flag and four fields. An independent SQLite read after the run must equal just the emitted slots, including all record fields, not all proposals. The producer handles only the four offer fields; other commands are a fixed receiver-side test schedule. A post-commit event is terminal in this fixture, not a promise about downstream hardware.
* **Feedback loop.** A real child process proposes a new table entry from actual receiver readback by adding the next odd number. A separately managed owner recomputes the square. A sender exits with an offer pending. After detected loss, rearm, replay, expiration, local STOP and process replacement the readback must contain only revisions 1, 2 and 3. [Header-free input](evidence/proof/loop-input.csv) · [Lean check](evidence/proof/loop-reference.csv). The control clock is virtual. This is a restricted self-extension surrogate, not optimization of an LLM's own learning algorithm.
* **Crash points.** The owner process exits immediately before a SQLite commit, immediately after a commit before a reply, and immediately after persisting a halt. The recovering writer fences the prior epoch before resuming. A row in the SQLite transaction **is** the effect; a nontransactional remote actuator needs another protocol. A host power interruption, filesystem rollback and concurrent privileged writers were not tested.
* **Real elapsed time, synthetic decisions.** [Lab](lab.py) uses a receiver monotonic clock sampled **before** the database call, not an electrical timestamp or atomic deadline guarantee. A fixture worker can modify a harmless one-byte marker without restrictions, then fails to do so in a temporary sandbox. The observer checks the marker itself. This is a narrow control, not general process security. The sender actually exits. The receiver's local DROP/STOP events and non-arriving remote stop marker are scripted. An unreported sender death does not revoke work already queued. Expiry, a received stop and a recognized disconnect suppress it. The eight 100-ms ticks are only an experimental choice.
* [First run](evidence/local1.zip) · [second run](evidence/local2.zip): both local. The negative receipt tests change bytes, including re-computing the public file hashes. They check transport and semantic mismatch detection, not hostile provenance. Trust in the host, supervisor, compiler, timer, operating envelope and complete interception remains external.
* During assembly the Python launcher stub could not create a cache in the read-restricted sandbox. The final lab resolves the installed interpreter before applying the same profile. The initial name Interlock conflicted with a parent proof; the parent hash check blocked it. The new module is OwnerLock. The delivered inventory requires disjoint module names and exact original bytes.

## Optional second Mac — not necessary for the formal theorem

The zipapp [RCC-Pro-Trial.pyz](RCC-Pro-Trial.pyz) contains inspectable Python and inert test vectors. It requires Python 3.9+ with SQLite. No Lean installation is needed on the receiver. Verify its separate SHA-256 through a trusted channel. Use a private writable folder, not production. The zipapp creates a new receipt next to itself and a temporary database; it does not listen for connections, sign in or move credentials. Running it on Pro would independently exercise the same fixtures on a second hardware/OS combination, **not** a live network partition or proof of independent physical enforcement.

~~~sh
# Optional receiver, after inspecting the source and verifying the digest:
python3 -I -B RCC-Pro-Trial.pyz
# In the full package on the reviewing machine, with the returned receipt:
python3 -B inspect_receipt.py /absolute/path/to/RCC-Receipt-....zip --expect-pro
~~~

The distinct-Pro flag checks only a self-reported family and model different from the Air. No host attestation is implied. The run identifier is a public comparison identifier reused for replays, not proof of freshness. Do not accept a receipt as an authorization token. For an actual distributed deployment the next step is to substitute an independently administered, isolated endpoint with witnessed final effects and trusted clock bounds. A separate computer that merely watches is not a cutoff.

[Previous study](parent.zip) includes the pulse, timing and fault model. The 38 inherited source files are compared against that archive. Studies overlap. [Reuse](notices/REUSE.md)

