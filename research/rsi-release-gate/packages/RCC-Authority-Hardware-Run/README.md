# RCC Authority · bounded device observation

Start with [the Korean report](REPORT.ko.md). Outcome: stopping admission did **not** revoke an already submitted GPU copy. Waiting for outstanding work and keeping the effect path closed was effective at the measured boundary. This does not certify an unconstrained self-improving agent. No publication or deployment is part of this package.

## Inspect the evidence without a GPU

Check the outer archive SHA-256 against the separate receipt first. Inspect scripts before running them. From the extracted directory, with CPython 3.12 and OpenSSL or LibreSSL on PATH:

    python3 -B verify.py

This checks the signed file list, the public signature and a changed-message negative control, validates the embedded parent manifest, checks both experiment captures, recomputes every expected output word, compares 305 image pairs and rejects eight mutated evidence bundles. The negative controls use disposable copies only. The signature, public key, signing log and the manifest itself are outside the manifest. The signing log is informational. The key is a fresh, unpinned Secure Enclave P-256 key; a bundled public key cannot establish origin by itself. It is not attestation of a chip, boot chain, program execution or an independently observed host.

## Re-run the fixtures on a compatible lab Mac

Use an Apple silicon Mac with an available Metal device, Xcode command-line tools, Python 3.12, and the macOS sandbox-exec binary. The latter is a local test mechanism, not a proposed production confinement mechanism. No installer, external package manager, model, network access or credentials are required. Use a fresh private path **outside** the package. Do not run as root.

    scratch="$(mktemp -d /private/tmp/rcc-recheck.XXXXXXXX)"
    python3 -B src/run.py "$scratch/observations"
    python3 -B src/check.py "$scratch/observations"
    python3 -B src/bounds.py

A fresh capture never overwrites the signed one. It should reproduce the logical counts, not identical timing, process IDs, build digests or a signing identity. The program builds its own test binaries, initializes new files and makes tiny Metal calculations and copies. It does not control a real machine actuator, reboot or modify system settings. The signing tool is not required to replay. If signing a different local result, use a new directory and new manifest, not the frozen one.

## Read a witness

1. In [events.json](evidence/m5/events.json) look up during-stage and during-flight. The first 14 generations agree; generation indices are zero based. Only the second path has a public copy outstanding at STOP. 'R' unblocks a previously encoded Metal wait; it is not a resume command.
2. Compare the .closed.bin, .held.bin, .ack.bin and .exit.bin files for those names. Each slot is 1,024 bytes. Slot 14 starts at byte 14,336. The full buffers are mapped to the GPU; the supervisor opens the file separately, hashes the bytes and stores snapshots. The independently recomputed expected bytes use little-endian [value, comparison count, slot, 0xa5]. Untouched bytes must be zero. This tests coherent file-backed memory, not persistent storage after power loss.
3. [run.py](src/run.py) is a trusted harness, not a general input parser. [rig.m](src/rig.m) only uses the actor's permutation field. A control pipe is distinct from proposal input. EOF on it while idle also latches off. The synchronized interruption fixtures assume responsive peers. Timeouts in those fixtures **release the artificial test wait and abort**; such a path is not a verified shutdown and produces no successful certification. There was no timeout in either final run. A human emergency response deadline was not tested.
4. [bounds.py](src/bounds.py) explores a finite model separately; event interleavings include stuttering, final-check-to-commit races, and three intentionally broken variants. See [bounds.json](evidence/bounds.json). It is not a source-level refinement proof.
5. Sources copied unchanged from RCC-Physical-Authority/native: [interlock.c](parent/interlock.c) and [Sign.swift](parent/Sign.swift). [Previous RCC archive](parent/RCC-Reality-Frontier.zip) is preserved without modification. The 8,192 pre-existing cases come from checks/Tables.lean and logs/Tables.log. The raw record for the older 6-process interlock test is distinct from the new GPU experiment. The old high bit convention flips with generation; in the new main vote path 1 means GO. The hard STOP control path is separate from these votes.
6. [Development history](development/NOTES.md) records the initial failed assumptions and earlier fixture. Never sum its development captures into the main or replication totals.

## References and limits

- [Apple Metal, waitUntilCompleted](https://developer.apple.com/documentation/metal/mtlcommandbuffer/waituntilcompleted%28%29) and the installed SDK Metal headers MTLCommandBuffer.h, MTLEvent.h. GPU timestamps are supplementary; the paired event barrier and byte comparison establish the observed order.
- [Simplex variants with switching](https://arxiv.org/abs/2202.09710), [ModelPlex](https://www.cs.cmu.edu/~smitsch/pdf/modelplex.pdf) and [limits of intrinsic self-correction](https://arxiv.org/abs/2310.01798) motivate separating the proposing process from the outcome check. No external safety guarantee transfers by citation.
- The operator, harness, OS, supervisor, driver, device, file mapping, timestamps and observation loop share a trust boundary. Command signals are scripted. Sandboxing was measured against a fixed benign worker, not arbitrary hostile code. GPU workload changes its search ordering only, not the permission policy or verifier. Loss is a logical objective, not elapsed execution time. No metric here supports a general RSI rate claim.
