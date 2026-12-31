# RCC · When is it too late to cancel a GPU output?

Ben Bae · Lua (AI collaborator) · Omar AGI

[한국어](REPORT.ko.md) · [Inspection results](evidence/proof/checks.json) · [Lean source](proof/Sink.lean) · [Reproduce on another Mac](#reproduce) · [Previous physical model](https://github.com/effacermonexistence/rcc-lean/tree/f18928770a1456a4d544b712165f39278f22f776/research/rcc-physical-decay)

**Observed boundary:** synthetic 1 KiB blocks in a file-backed shared buffer on one Apple Silicon Mac. The supervisor sends a stop through a pipe. A Metal shared event deliberately separates command submission from completion. This is an experiment with a real GPU, not a measurement of electrical power, a physical relay or an installed self-improving system.

## The observation

The same two fixed source blocks are copied through three paths. Direct writes are already submitted to the file. The second path initially writes to a staging buffer and checks the stop before submitting the final copy. The third path also limits each controlled release batch to one block, dropping excess in this fixture.

| Case | Runs | Direct | Staged | Staged + cap |
|---|---:|---:|---:|---:|
| No stop, split across two release batches | 8 | 1 + 1 | 1 + 1 | 1 + 1 |
| No stop, both in one release batch | 8 | 2 | 2 | 1 |
| Stop while both source copies pending | 8 | 2 | 0 | 0 |
| Stop with second source copy pending | 8 | 1 | 0 | 0 |
| Stop **after** final copy submitted | 8 | 0 | 2 | 1 |

The last three rows count **new blocks per trial after the stop**, not cumulative totals. The late direct zero means those writes were already visible, not that direct output was protected. A batch is defined by a synchronization event. Two blocks in the same batch are not evidence of simultaneous physical writes or a measured timing distribution.

The 16 early-stop trials left 24 new direct blocks and zero new protected blocks. All 8 late stops still allowed the final command already in flight to write (16 staged blocks, 8 capped blocks). The worker reports DRAINED only after its command buffers complete and synchronization returns. The file bytes matched at the sampled post-drain, post-exit and later readbacks in these runs. The later snapshot is not continuous monitoring or evidence of permanent quiescence.

## Timing and measurement

- The host runs two fresh builds, with four rotated repetitions of five cases each. Each case uses a separate test process, directory and file. The fixture deliberately holds a pending event approximately 235 ms following the stop acknowledgement. This is an **imposed pause**, not intrinsic latency, an estimate of field failure probability, or a measured violation of a hardware service objective. The scenario illustrates why a deadline requires a separately established latency bound.
- [instrument.m](instrument.m) performs Metal blits, waits for completed command buffers with no reported error, synchronizes the file, and checks the internal staging payload. [capture.py](capture.py) advances and samples from another process. Its relative monotonic clocks timestamp sends and observations, not the instant GPU memory changes. [audit.py](audit.py) rechecks every byte including untouched regions, event order, timing guards and the count predictions. All components share an OS and hardware; no independent trusted clock or meter is claimed.
- In each [first](evidence/first/trace.json) and [repeat](evidence/repeat/trace.json) record, snapshot rows contain label, read-start ns, read-end ns, image index, SHA-256. Each image occupies 65,536 bytes after decompressing the corresponding images.bin.gz. Each of the three banks starts on a 16 KiB boundary. Slot 0 contains 1,024 bytes of 0x31 when emitted, slot 1 contains 1,024 of 0x72. The fourth bank and every other byte are zero. The stored captures are only the synthetic test, with relative times; no personal files are needed.
- A rapid stop, arbitrary stop midway through host code, a hung device, power failure during a write, transfer to an external service, reauthorization after restart, a compromised recorder, and a noncooperating device are not covered by this bench. Tests synchronize at the specified phase boundaries. The fixture never claims cancellation of committed Metal commands.

## Formal comparison

[Sink.ackIff](proof/Sink.lean) proves a narrow statement. When veto prevents all new commitments, committed units are irrevocable and completion remains possible, immediate acknowledgement guarantees unchanged published count on every allowed suffix **iff** pending count is zero. In the model waiting forever is possible; eventual completion is not guaranteed. A separate cap result reserves room for in-flight work. The experiment's cap is on a single release batch with no overlapping earlier protected batch. It is not a sliding wall-clock cap. [The seven batch predictions](evidence/proof/expect.csv) are produced by [Check.lean](Check.lean) in the order above (mode index, batch index, direct, staged, capped).

The predecessor's Drain, Arrival and Tail sources are preserved [by hash](basis.json). This independent **subset** contains 30 inherited and 9 added statements, not a recompile of all 714 predecessor statements. [Declared dependencies](evidence/proof/index.json) · [Negative tests](evidence/proof/negative.log). Lean does not verify the Objective-C compiler, firmware, Python capture code, file mapping or physical exhaustiveness. The observed logical batches are a concrete comparison, not a proof of equivalence between that implementation and the abstract machine.

## Reproduce

Extract the ZIP. Inspect the code and verify the ZIP hash externally first. No credentials, services, reboot or external equipment are required for this scoped bench.

~~~sh
cd RCC-Field-Check
shasum -a 256 -c SHA256SUMS.txt
# Offline replay of stored traces and Lean subset (Lean 4.19.0 + Std, Python 3.12):
python3 -Bu verify.py
# Optional new Apple Silicon Mac bench, using the sealed reference:
# Non-root macOS, Python 3.12, Metal and xcrun clang required. No Lean needed.
python3 -Bu verify.py --fresh ../RCC-My-Independent-Run
~~~

The fresh run refuses existing output paths, creates an isolated test workspace and retains the new trial files in the specified output directory. It does not upload them. The reference count table is checked offline in the first command. Exact durations need not match. A second Mac running the same fixture provides replication, not a two-host wire test. [What a physical claim still needs](FIELD.md) · [Inherited notices](notices/REUSE.md).
