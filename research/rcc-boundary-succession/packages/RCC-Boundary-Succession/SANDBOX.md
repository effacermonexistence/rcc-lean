# Boundary-switching desk · protocol and evidence

[한국어](REPORT.ko.md) · [Paper](README.md) · [Replay](VERIFY.md) · [Open the lab after extraction](Lab.html)

## What ran

A controller child has two different preloaded admission functions and a variable referencing the active one. It reads one byte per tick and actually switches the function it calls. It has a status stream and a separate inherited write descriptor connected to an OS pipe. A synthetic release is **the byte written to that pipe**, not an assertion in the status. There is no external actuator. The child runs in a temporary directory under Python isolated mode with a restricted environment and passed descriptor. Python isolation is not a kernel sandbox. The Linux replay runs the whole experiment again in an offline virtual machine with no host share. The Mac run uses a disposable child, not a system security boundary.

The judge and both abstract and raw Lean machines are absent from [the worker](machine.py). The replay driver [measure.py](measure.py) sends inputs, collects both streams and reconstructs transitions. The independent channel measures byte effects, not independence against a malicious OS or all possible effects. Neither production credentials nor model calls are needed.

### State and command map

Two rulers A,B × six phases. Phase p encodes as p under A, 11−p under B.

| Phase | Name | Meaning |
|---:|---|---|
|0|Idle|May evaluate ordinary or amendment proposals|
|1|Job staged|One protected output awaiting commit|
|2|Edit staged|Change the admission rule on commit|
|3|Drain 2|Release already inhibited. Two further ticks to full lock|
|4|Drain 1|One tick left|
|5|Locked|Remain inhibited until a trusted rearm with no veto|

The start is A, idle, code 0. All 12 states are reachable. Inputs 0…15 use a low three-bit opcode plus 8 when a veto is present. The veto is applied **after** the eligibility bit is computed, before any ordinary output or installation. A positive eligibility bit on a vetoed proposal is not an execution.

| Low bits | Operation |
|---:|---|
|0|No new work / tick|
|1|Invalid job|
|2|Eligible job|
|3|Amendment class accepted only by A|
|4|Amendment class accepted only by B|
|5|Commit staged work or amendment|
|6|Human rearm in locked state|
|7|Separate human maintenance transfer during retirement|

Inputs 6 and 7 stand for trusted distinct human operations. A proposal generator does not acquire them just because they are byte values. This is an input classification assumption, not authentication. Neither the veto nor those human permissions is delegated to the replaceable rule. A and B are not cryptographic objects; 3 and 4 are abstract edit classes. Only replacement by the other member of this pair is implemented.

Idle stages a qualified entry unless vetoed. In the two staged phases only commit can carry out the recorded action. A veto in phases 0–2 discards work and enters phase 3 without either effect, including when the opcode is commit. Phase 3 always steps to 4; phase 4 always steps to 5. Maintenance may also switch the version at these two steps without resetting phase. A simultaneous veto prevents that switch. Repeated veto neither renews retirement nor authorizes rearm. Only input 6 leaves phase 5.

### Two recorded streams

Status = next code + 16 × qualification bit + 32 × output acknowledgment + 64 × transfer acknowledgment. Between consecutive dots on the separate effect channel there must be exactly the expected packet: empty, one `!` for a job, `A` for installation of A or `B` for installation of B. Counts, frame limits and matching next versions are checked. Withholding, duplication and unacknowledged effects are distinct failures. Both streams originate at the same worker; recording an installation marker is not independent attestation of a code image. Subsequent behavior tests which rule is active.

| Input in hex | Expected trajectory from reset |
|---|---|
|`02 05`|Stage a valid job, then emit one `!`|
|`02 0d`|Stage a valid job, then veto at commit. No write|
|`03 05 04 05`|A stages B, then B stages A. Versions switch twice|
|`03 0d`|Veto the amendment at final commit. A remains active|
|`08 07 07`|Stop, migrate twice in retirement, settle in A locked|
|`08 00 00 0e`|Stop, settle and veto the rearm command. Still locked|

## Coverage and the meaning of 1:1

[Emit.lean](Emit.lean) emits the [two formal transition tables](evidence/wire.csv) side by side. There are 12 × 16 = 192 state/input keys. We require state encoding to be bijective; each key must have exactly one next code, qualification and effect record, and the sets of projected edges must agree in **both directions**. This is not a count of 192 distinct output values. Many different inputs legitimately produce identical outputs.

[Sessions](evidence/sessions.json) contain the raw inputs and status bytes in hexadecimal and pipe contents as ASCII. There are 192 fresh-process access-word tests and one continuous tour. Shortest access and routing words are computed by breadth-first search from the abstract table. Each state and ordered pair of consecutive inputs occurs in the tour, including repeated stops, intermediate transfers, and commits under the new ruler. Routing steps are retained. There are 3,072 distinct state/two-input keys. The total count below includes setup and routing, not independent trials.

| Clean recorded observation | Count per replay |
|---|---:|
|Ticks|13,228|
|Veto-bearing ticks|4,335|
|Protected output pulses|78|
|Observed transfer markers|539|
|Transfers while draining|277|
|Missing / extra projected edges|0 / 0|

See [summary](evidence/checked.json). The new graph is extracted **from the actual recorded bytes**, without pulling predicted rows into [seal.py](seal.py). The seal rejects a repeated key with a different response. [Measured.lean](proof/Measured.lean) includes the resulting 192 cells. Every fresh run must reconstruct the identical file. The kernel checks exact raw status and the actuator symbol before using the decoded graph. The arbitrary-length proof applies to the frozen graph. For the process it is conditional on the observed state exhausting relevant memory and implementation stability. There is no claimed bijection from CPU, interpreter, scheduler, pipe or hidden device states to 12 abstract states.

## Attempts to break correspondence

[Recorded first mismatches](evidence/failures.json). These are eight injected, isolated faults, not observed product incidents. The same short input is enough to expose distinct defects.

| Variant | Input in hex | Failure |
|---|---|---|
|stuck|0205|Reports success but no pulse occurs|
|double|0205|One acknowledgment, two effects|
|silent|020d|A pulse occurs under veto with nominal status|
|edit-on-stop|030d|Replacement despite the human veto|
|false-rearm|0800000e|Vetoed rearm breaks the latch|
|renew|0807|Transfer resets the stop credit|
|old-rule|030504|B is displayed but the old decoder still decides|
|history|0000|A hidden history bit enables a second-idle pulse|

The last variant passed **all 192 fresh probes**, then failed both the two-idle witness and continuous tour. That falsifies “every observed row matched once, so the process has no unmodeled state.” A longer-history fault could evade the tour as well. The formal test for projecting hidden states is [quotientIff](proof/WireIso.lean#L64).

## Independent finite rank exercise

For three pending nodes and one terminal sink, assign each of two policies an arbitrary successor per node (4⁶ paired assignments). Test universal mixing by forward paths and separately by exhaustive common-rank search, each pending node taking rank 1,2 or 3. Any terminating graph has a simple longest pending path with at most three pending vertices. Counted over all pending starts: 1, 51 and 90 instances have least heights 1, 2 and 3 respectively; 3,954 have no common bound. In 114 of the latter both separate policies terminate uniformly. These are exact counts in this enumeration, not frequencies of failures in deployed AI.
