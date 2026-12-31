# RCC Independent Guard · sampled cut and delayed feedback

Ben Bae · Lua (AI collaborator) · Omar AGI

[한국어 판정](REPORT.ko.md) — [observation game and hand proof](DEADLINE.md) — [top-level guard](rtl/guard.v) — [three-sensor option](rtl/feedback.v) — [GPU readback](evidence/readback.json)

**These are digital design and local GPU experiments only. There is no external board test, clock isolation measurement, host-compromise experiment, product certification or authority to deploy this circuit.** A host-side Metal wait deliberately exposes the ordering of events, not native hardware interrupt timing. A GPU executing a synthesized truth table is not a separate trust domain.

## Reproduction

Check the ZIP SHA-256 against its separate receipt. Inspect scripts first. Unpack into a fresh directory. From its root with CPython 3.12 and an OpenSSL-compatible CLI:

    python3 -B verify.py

This verifies signature consistency and payload digests, reconstructs both ROMs from the generic gates, checks register wiring, tests all inputs against a separate specification, replays nine SAT witnesses, recomputes finite histories, tests altered copies and verifies Metal traces against actual files. It does **not** rerun the induction or the hardware. A fresh, ephemeral Secure Enclave key signs the manifest; its private material is not in the bundle. The public key, signature, informational signing log and manifest itself are outside the signed payload. This is not hardware attestation or independent provenance.

For a fresh run, make a disposable tool environment outside the package. Use an appropriate isolated lab and review dependencies. Pinned binary wheels were used on the original host.

    scratch="$(mktemp -d)"
    python3 -m venv "$scratch/tools"
    "$scratch/tools/bin/python" -m pip install --only-binary=:all: -r evidence/rtl-tools.txt
    export YOSYS="$scratch/tools/bin/yowasp-yosys"
    export Z3="$scratch/tools/bin/z3"
    export XDG_CACHE_HOME="$scratch/cache"
    python3 -B rebuild.py "$scratch/formal-only"

To include fresh GPU observations on macOS arm64 with Xcode CLI tools and Metal shared events, instead run:

    python3 -B rebuild.py "$scratch/with-device" --gpu

The destination must not already exist. For a repeat, choose another directory. No real actuator, network endpoint, system configuration, power controls or privileged device access is used by the experiments. A 750ms control timeout releases the isolated wait with off inputs and **fails** the trial; the intentionally broken ticket variant may still write one word. This is not a production control service. Fresh timing, recorded paths, witness choices, binary hashes and signing identity need not match. Changing the synthesis tool may change netlist primitives; the checker rejects unknown ones.

## What is checked

- [guard.v](rtl/guard.v) contains the combinational decision table and 8-bit single-clock wrapper. Only bit 0 is untrusted demand. Bits 1–7 are not sourced by the requester: loop permission, external watchdog health, physical arm, external lease refresh, two feedback lines and cold reset. Arm is a low-then-high sequence on a healthy, quiet circuit. A loss while active or expiry enters an absorbing retired mode until cold reset. Three credits allow up to three further ticks if fresh authorization simply stops; this is not an instantaneous STOP. A held-low loop suppresses the logical output combinationally; sticky retirement requires a sampled loss.
- [challenge.v](rtl/challenge.v) models an optional four-tick latent activation for each output and arbitrarily persistent visible work. This **particular** RTL fixture has fixed reveal delay when a job spawns, not an enumeration of all analog delays. The two sensors report current or one-tick-old whole-plant state; one may lie per tick. Acknowledgement requires age at least W plus two consecutive quiet samples. It does not promise progress against a sensor which permanently reports busy. The [triplet variant](rtl/feedback.v) separately checks progress after a sufficiently long actually-clear suffix in a specified mixed-latency model. The triplet variant was formally checked, not deployed on a board or run as a three-sensor GPU.
- The monitors assume an isolated cold start with zero inherited downstream work. There is no later power cycle or reset in the same epoch, unbounded clock stoppage guarantee, bound on scheduler wall time, asynchronous pulse capture, metastability analysis, clock-domain crossing proof, actuator placement proof, analog fault model, or test of physical feedback. Controllers, policies, permissions and devices may not replace those assumptions by assertion.
- [Formal receipts](evidence/formal/results.json) and [triplet cases](evidence/triplet-results.json): SAT temporal induction proves the named bad signal is always zero within each synchronous wrapper. Satisfying traces for other cases are **counterexamples or nonvacuity witnesses**, not proofs by induction. See [Yosys SAT manual](https://yosyshq.readthedocs.io/projects/yosys/en/latest/cmd/index_formal.html) and the exact invocation inside each log.
- [Device driver](src/device.m) and [GPU kernel](src/cut.metal): one warm-up GPU store and one precomputed ticket, then a second command buffer with a shared-event wait. After the queue receipt, a separate reader captures the baseline file and supplies the test vector before releasing the wait. Sixteen logical samples are executed serially in **one thread**, not 16 physical clock interrupts. One variant trusts the cached ticket only for the first store. The fresh variant samples the final vector for every store. The initial actor request mask is immutable; a repeated request confirms that the process was still requesting, not another admitted batch. In two scenarios the actor instead exits before release. The monitor, control input, Metal driver and GPU still depend on this Mac. [Apple shared event semantics](https://developer.apple.com/documentation/metal/synchronizing-events-between-a-gpu-and-the-cpu?language=data).
- Each capture has a pre- and post-release 65,536-byte file. Word 0 is 0x51000000; slot j (1..16) equals that base plus j if written and zero otherwise. All other bytes must remain zero. The 18 history words encode the warmup, ticket and sixteen (wires << 16) | table-result entries. Do not equate controller trace with delivered bytes. In the delay test busy is a known simulated workload, not a sensor attached to the machine.
- The all-clear vs hidden-job lower bound is derived separately in [DEADLINE.md](DEADLINE.md). It is a timed specialization of observational indistinguishability and fault separation; no mathematical priority, whole-model Lean formalization or physical certification is claimed. The design distinguishes proposal from enforcement as in [Simplex](https://arxiv.org/abs/2202.09710) and separates model assumptions from observed behavior as in [ModelPlex](https://www.cs.cmu.edu/~smitsch/pdf/modelplex.pdf). Those papers do not prove this implementation.

## Failed check preserved

The [initial monitor](evidence/development/initial.v) and [failure trace](evidence/development/initial.log) treated arbitrary register contents during the initial reset as a genuine already-active epoch. The solver chose state 6 and low loop permission in the reset sample. That produced a spurious historical stop before authorized operation. The revised monitor gates episode history on non-reset samples, still checks that there is no output during reset, and requires productive witness traces. It does not assume the device register starts at zero. The first script launch also stopped on incompatible subprocess output flags before any proof; the finite checker later normalized Python tuples to JSON arrays without changing its serialized results.

The prior [hardware-run ZIP](parent/RCC-Authority-Hardware-Run.zip) is copied byte for byte and not counted in this dataset. Build/test dependencies are confined to the separate tool environment. Nothing here updates any public release.
