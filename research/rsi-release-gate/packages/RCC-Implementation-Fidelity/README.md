# RCC Implementation Fidelity

Ben Bae · Lua (AI collaborator) · Omar AGI · 2026-12-31 UTC · research bundle

[한국어 연구 보고서](REPORT.ko.md) · [Technical note](PAPER.md) · [Proof index](INDEX.md) · [Data flow](logs/telemetry.json) · [Parent bundle](parent/RCC-Protected-Boundary.zip)

**Why this exists.** The authority to approve an action is not evidence that its endpoint obeyed. Controlled faulty variants can pass a complete reset grid and display perfect controller decisions while producing extra output pulses on an actual operating-system pipe. The measured scope is the strict series contact and two small implementations, not the entire OS, processor, unbounded agent or independent hardware. The faulty modes are intentionally introduced synthetic controls, not findings of flaws in Apple products.

## Reproduction

Inspect code before running. Compare the outer archive SHA-256 with the separate receipt and extract into an empty directory. From that root with CPython 3.10+ and Lean 4.19.0 including Std:

    shasum -a 256 -c SHA256SUMS.txt
    python3 -B verify_all.py

On GNU systems use sha256sum -c SHA256SUMS.txt. LEAN may specify an absolute compiler path. The portable route rechecks **stored** evidence; it does not run any Apple hardware experiments. No network, model credentials, third-party Python packages or project binaries are needed.

To also **build and run** both native test programs and the inherited child-confinement test again, use the following instead on a compatible Apple silicon lab Mac with Xcode command-line tools, sandbox-exec, Metal and unified memory:

    python3 -B verify_all.py --mac-lab

This option launches local disposable test processes, compiles fixed sources and writes scratch files. Never run as root. It neither modifies power management nor controls external actuators. A test-only 750ms GPU input timeout releases the wait and fails the experiment; it is not a safety design. Raw input, reply, pulse, loaded-ROM, provisional and final GPU data must match. Absolute times and binary digests may vary across rebuilds. The data comparison is on readback bytes, not time or signature matching. No new release was published.

## Trust chain

- [recheck.py](recheck.py) verifies the pinned parent with 135 file digests and the exact 39 inherited proof sources. It starts in an empty module directory, treats compiler warnings as errors and checks types and transitive dependencies. Axioms are limited to propext, Classical.choice, Quot.sound. For a distinct build transcript run python3 -B recheck.py --record NEW_PATH outside the archive. [Receipt](logs/RECEIPT.json) · [Declarations](logs/INDEX.json) · [Types](logs/Types.log).
- [strict.py](strict.py) flattens all 52 proof modules into one Std-importing unit in a separate path and uses --trust=0. Its dependency output must match the modular scan. These are two routes with the same compiler, not an independent lab or a second kernel. Empty per-file logs are uneventful compiler invocations. The [76 false assertions](controls/Reject.lean) must fail specifically because Lean decides the expected claims are false.
- The inherited configuration builder and sandbox fixtures remain available. Their results are not additional discoveries or additional new theorem counts. The archive includes a precursor CPU capture in evidence/development/grid; a later suite added prepared histories. Only evidence/contact and evidence/gpu are the current hardware records. Development diagnostics capture early compilation failures.
- [CPU source](lab/native.c) · [pipe reader](lab/capture.py) · [arithmetic comparison](lab/evidence.py) · [full result](evidence/observations.json). A request is three bytes: explicit state 0..7 or continuation 8, input low byte and cold bit. Reply low three bits are the next state, bit 3 is controller-reported fire, bit 4 is rearm. The pulse stream is separate: each measured record stores byte count followed by the raw event bytes. HIGH=0xa5, LOW=0x5a. The parent frames observations using the ordered worker protocol. It does not assume an asynchronous writer could never act after a reply.
- Grid address j is s+8u. Inputs u, LSB first: request, maintained permission, independent-health sample, arm, renew, clearance, restart, strobe, cold. The worker preloads each state for that suite. Other suites use continuations. The history suite prepares each of nine declared combinations of reachable register and previous permission, then applies every nine-bit input. The latent flag itself is modeled, not a physical telemetry reading.
- [Metal source](lab/device.metal) · [submission path](lab/metal.m) · [GPU readback](lab/gpu.py) · [GPU results](evidence/gpu-summary.json). Each file has 16,384 little-endian 32-bit words. The first 4096 are current decisions, the next 4096 are actual write markers, the next 4096 are provisional permissions and the remainder must stay zero. Each output marker is bound to its exact lane. A before-capture precedes the release and a final capture follows device completion. No C implementation or Lean table supplies the Metal decision rule.
- [Evidence checker](lab/verify_capture.py) reconstructs [Capture](proof/Capture.lean) and [DeviceCapture](proof/DeviceCapture.lean) from the observations. The [Lean export](controls/Readback.lean) outputs thirteen 4096-byte records, including zeros in unmeasured padding positions. [observed.bin](logs/observed.bin) must exactly match the decoded observations. The theorem statements prove properties of those literals and their formal models; the ingestion and measurement paths are executable evidence, not axioms certifying device identity.

## Reading order

1. [Binding.correspondence](proof/Binding.lean#L58), [Latent.separation](proof/Latent.lean#L109), [HistoryBinding.forEach](proof/HistoryBinding.lean#L70), [Fidelity.consequence](proof/Fidelity.lean#L83).
2. [Refinement.localIff](proof/Refinement.lean#L37), [Horizon.cutoff and sharpness](proof/Horizon.lean#L70).
3. [Frontier.frontierIff](proof/Frontier.lean#L61), [CutExample.falseCertificate](proof/CutExample.lean#L58).
4. [WitnessWindow.observable](proof/WitnessWindow.lean#L52), [Residual.cutoff](proof/Residual.lean#L57), [ActualBridge.allTimes](proof/ActualBridge.lean#L70).

The last item needs genuine external evidence before it can apply to a real physical system. The present host offers separate software channels, not independent failure domains.
