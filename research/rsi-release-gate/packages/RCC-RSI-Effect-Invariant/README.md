# RCC · Effect invariants for self-modifying systems

Ben Bae · Lua (AI collaborator) · Omar AGI  
Local mathematical research bundle · 2026-12-30 UTC

[한국어 보고서](REPORT.ko.md) · [Mathematical note](PAPER.md) · [Theorems](INDEX.md) · [Primary theorem](proof/System.lean#L68) · [Proof receipts](logs/RECEIPT.json) · [Independent arithmetic oracle](scripts/oracle.py)

**Two results to read together.** In a typed, completely mediated system a worker can propose any operation in its language without being allowed to cause an unauthorized write. Being able to prove this about the model is different from being able to identify the actual installation from inside it. A second, uncontrolled writer that can act regardless of the controller defeats this construction even if the internal observation history looks perfect. [Exact game](proof/EnvelopeGame.lean#L60) · [Implementation pair](proof/Boundary.lean#L74)

## Run from a fresh extraction

Check the outer ZIP SHA-256 against the separate receipt. Inspect the scripts. From this package root with an installed Lean 4.19.0 including Std and CPython 3.10+:

    shasum -a 256 -c SHA256SUMS.txt
    python3 -B recheck.py
    python3 -B strict.py

GNU systems can use sha256sum -c SHA256SUMS.txt. Set LEAN to the full path of the Lean compiler if needed. No new dependencies, keys, model calls or live system endpoints are needed. Current host: macOS arm64. To preserve an extra build record use python3 -B recheck.py --record NEW_PATH with a new directory outside the archive; this option creates logs rather than comparing them against the frozen summary.

- [recheck.py](recheck.py) verifies the original ZIP and the hashes of its 140 payload files, matches every inherited proof module, builds all 31 modules from source under warnings-as-errors in a fresh directory, checks the declaration inventory and runs #print axioms. Standard dependencies permitted: propext, Classical.choice, Quot.sound. The job fails on a declaration mismatch, unapproved dependency, changed ancestor or output mismatch.
- [strict.py](strict.py) forms a single unit importing only Std. It drops all project imports and uses a separate empty project library path with --trust=0. Its dependency output must match the modular build byte for byte. [Recorded strict check](logs/STRICT.json). These are two verification routes on the same host, not an external lab replication.
- [Reject.lean](controls/Reject.lean) deliberately states 44 false assertions. A correct run rejects all on their exact lines because the propositions are false. They are **not** proof modules. Empty log files record successful silent invocations; refer to return codes. Development compilation diagnostics in evidence/development are from earlier source edits, not final validation. An intermediate declaration name that matched the forbidden-token scan was renamed to screen; the scan was not relaxed.
- [Tables.lean](controls/Tables.lean) recomputes the inherited table pair for consistency. The frozen [parent](parent/RCC-Guard-Closure.zip) retains RTL, synthesis receipts and its own earlier compiler inputs. We did not repeat the GPU or physical experiments, nor add inherited counts a second time.
- [Matrix.lean](controls/Matrix.lean) emits one byte per row and prints nine program slots. Binary order is operation kind (six), perturbation (sixteen), authority flags (sixteen), affected pair (three), arbitrary responses of that pair (four). The six low result bits record issue, unlost delivery, exact candidate match, voter acceptance, actual emission and match of that emission with the original. The [Python oracle](scripts/oracle.py) independently computes observable bits and checks each byte. Run python3 -B scripts/oracle.py logs to repeat only that check.
- Perturbations: 0 unmodified; 1–6 approved target, artifact, payload, epoch, build or serial differs; 7 different frame epoch; 8 absent permit; 9 changed live version; 10 empty queue; 11 spent serial; 12 exhausted budget; 13 zero budget; 14–15 final target or payload substitution. Flags in low-to-high order: run disabled, delivery lost, stop latched, contact enabled. The 12 valid deliveries vary only by corrupted-pair position/response. This is a targeted truth table, not a percentage of real-world attacks blocked.
- [Matrix.log](logs/Matrix.log) columns: slot, current answer-domain size, result at index slot, result at index slot+1, emission present. Task growth is checked by the Lean theorem at every index, not inferred from nine examples.

## Falsify these claims first

1. Inspect [SystemProof.main](proof/System.lean#L68), including each quantifier. Check the full fields, not just the operation label. Check whether the final candidate is assumed honest (it is not), and whether a final physical writer outside this mechanism is covered (it is not).
2. Compare [the bad raw controller](proof/Boundary.lean#L81), [replacement failure](proof/Continuity.lean#L66), [correlated fault counterexample](proof/System.lean#L107) and [second-writer obstruction](proof/Boundary.lean#L74). None needs a real device, a vulnerability or a real incident.
3. Read [Privacy](proof/Privacy.lean) before interpreting an authorization result as a privacy result. Logical public-slot noninterference is separate, and depends on an independent public schedule.
4. Distinguish [learner stall](proof/Useful.lean#L84) from [protected growth](proof/Resilient.lean#L50). The fallback is a trusted local task-specific successor and is responsible for progress if the worker never improves. It is not a demonstration of intelligence scaling.
5. Check what counts as evidence in [Inside](proof/Inside.lean#L37). The semantic test is not claimed computable on arbitrary worlds. The exact one-bit distinguishing result concerns a particular two-world family only.

The portable bundle contains the reference mathematics and bounded executable checks. It is not a host safety agent, device certification, benchmark uplift claim or authorization to publish.
