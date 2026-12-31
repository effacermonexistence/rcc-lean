# RCC Trip Sandbox

Offline digital thought experiment, not a device driver or authorization procedure.
[한국어 보고서](REPORT.ko.md) · [Model](proof/Trip.lean) · [Traces](evidence/results.json)

### Inspect the frozen sweep with Python 3.12 (no packages)

From the unpacked directory:

    python3 -B bench.py
    python3 -B bench.py --backlog last
    python3 -B bench.py --shared-clock
    python3 -B bench.py --shared-power --shared-meters
    python3 -B bench.py --shared-power --shared-meters --loss-off
    python3 -B bench.py --delegated neither
    python3 -B bench.py --delay-b 3

Columns show path conduction for maximal demand at ticks 0,1,2,3,4. A 1 at index 2 violates the hypothetical deadline. The external time base is not the board clock. Both means a source before two barriers in series; last means between them; neither means past them. The retired scope cannot re-arm. Each installation has one command, one of seven persistent fault labels including healthy, an energized load and two control domains. In the shared variants both barriers use A's indicated dependency. On power loss either a passive trip immediately blocks or the barrier retains its prior conducting state. Clock loss holds the last state. Faults occur at command time; simultaneous independent faults, analog transients and changes in topology are outside the sweep. The two endpoint meters either share A's dependencies or use A and B independently. A silent failure is modeled as an explicit missing reading. The upstream ideal command is not a meter. These are stipulated models, not assumptions that any real wiring conforms.

### Full check

With Lean 4.19.0 + Std on PATH:

    python3 -B verify.py

Rebuilds the inherited five proof modules, then Trip, compares named dependency outputs with a second concatenated --trust=0 build, tests seven negative assertions, rebuilds the guard table and compares the Python simulation to all Lean sweep bytes. No compiled objects shipped. The full check writes to a new temporary directory, not the research sources. Use --record only for new development without an evidence directory. The simulator is independent code for the same model, not independent physical evidence.

[Parent source and reuse](https://github.com/effacermonexistence/rcc-lean/tree/674c4d69e599e2081e91f0e8c3fbc9cdebe40bc5/research/rsi-release-gate) · Ben Bae · Lua (AI collaborator) · Omar AGI. Unmodified Count, Observation, Collision, Deadline, Guard and Tables from RCC-RSI-Release-Gate. The reference guard.bin is from RCC-Independent-Guard. See [notices](notices/REUSE.md). This separate study does not extend the field approval status of the release gate.
