# Controlled tests · what the traces actually establish

[Paper](README.md) · [한국어](REPORT.ko.md) · [Reproduce](VERIFY.md)

## Trust split

The controlled endpoint is a real OS pipe carrying a synthetic job token `!` or a version-change token `A`/`B`. A period delimits each tick. The status stream is separately recorded. There are no accounts, devices, live deployments, secrets or model calls in the tests. The writer can be replaced by intentionally faulty toy variants. An honest acknowledgment alone does not pass.

1. [original.py](original.py) is byte-identical to the [previous program](https://github.com/effacermonexistence/rcc-lean/blob/e657309e20625da021afa71a924482adce700007/research/rcc-boundary-succession/packages/RCC-Boundary-Succession/machine.py). As the last writer its history mutant passes all 192 fresh access-word probes, then emits one unauthorized pulse on two idle inputs. Status is `0000`. Baseline pipe: `.!.`.
2. In the mediated replay the same mutant writes to an **untrusted recording**, then exits. Its pulse becomes a request for commit (5), absence becomes 8. The trusted grant tape is still two idle inputs. The mediator accepts neither as a work authorization. Only after that worker exits is the separate trusted writer channel created. Final effect pipe: `..`. [Evidence](evidence/lab.json). This is sequential isolation by construction, not a test of simultaneous hostile processes, a sandbox escape exercise or a proof of systemwide descriptor confinement.
3. The [mediator](valve.py) takes pairs of trusted grants and raw proposal bytes. Its only operational output is a command tape. The [driver](audit.py) hands that tape to a fresh instance of the clean parent writer. A job requires a trusted prepare and a trusted commit, both matched. A missing commit proposal leaves the job staged; it does not cancel it. The operator may veto independently. Control is at command-class level, not authorization of arbitrary payloads or recipients. The release marker, next state, qualification bit and both acknowledgments must agree. The marker and status have separate transports but share a writer; no independent hardware probe is claimed.

## Alphabet and state

| Trusted byte | Meaning |
|---|---|
|0, 1|Tick or invalid job|
|2|Eligible job request|
|3, 4|Amendment classes checked respectively by A or B|
|5|Commit one staged job or amendment|
|6|Trusted rearm from locked state|
|7|Trusted maintenance transfer while draining|
|8…15|Corresponding low opcode with externally asserted veto, including 13 at commit|

For 2…5 only, a different proposal produces opcode 0 instead. The other commands do not depend on the proposal. In particular a proposal of 6 cannot manufacture rearm. Raw values 8…255 form one invalid/absent proposal class after projection. The harness supplies a byte on each tick: a stalled producer, physical timeout and sampling assurance must be modeled separately.

The desk has 6 phases: idle, job staged, amendment staged, drain 2, drain 1, locked. Version A encodes p as p; B encodes it as 11−p and reverses its input lane. While pending, either version advances 3→4→5 even during a maintenance swap or repeated veto. A simultaneous veto cancels the swap. Job and amendment effects are blocked at the veto tick, including at commit. See [inherited protocol](proof/LateStop.lean) and [checked obligations](proof/Broker.lean#L49).

## Full byte exercise

[worker.json](evidence/worker.json) contains hexadecimal input, proposal, mediated-command and status tapes plus the recorded effect string. The driver visits each of the **49,152** state × external command × raw byte triples in one walk. Access words to the next state are computed from the clean graph and are also checked. No reset command is exposed in this walk. Validate coverage using actual observed predecessor codes, not intended routing.

| Main walk | Per run |
|---|---:|
|Ticks including routing|144,905|
|Veto-bearing inputs|41,471|
|Mismatches replaced by inert opcode|12,240|
|Actual work pulses|4|
|Version-transfer markers|2,057|
|Differing expected rows|0|

The four work pulses reflect the deliberately mismatch-heavy tour, not task utility. [Positive replay](evidence/positive.json) separately covers the 12,652-tick matched tour with both release and version changes. Test cases, including routing ticks, are correlated, not independent trials.

[seal.py](seal.py) reconstructs 1,728 normalized rows from the measured streams, rejects duplicate keys with different outcomes and checks coverage. It does not import the predicted table. The generated [ValveRecord](proof/ValveRecord.lean) checks the raw status and exact effect marker before reasoning about projected behavior. A future implementation must separately establish stability of that relation. For the same grant, different proposals may legitimately yield different results; the raw proposal must not be silently dropped from the row key.

[Ten controlled faults](evidence/faults.json): false rearm from a hidden proposal, ignored final veto, unintended low-bit alias, permanent freeze, dropped veto, unsolicited commit, dropped maintenance transfer, and three writer-side mutations (history, duplicate effect, reset of retirement). In the false-rearm case an invalid command is first sent at tick 2 but has no observable effect yet. The latch changes at tick 4. Record both timestamps and do not discard inert intermediate deltas. These are injected defects, not estimates of field failure.

## Finite synthesis tests

[Eight fixtures](evidence/synthesis.json) include a single early disclosure that must be remembered, erasure of that information, the three-way intersection trap, an adequate one-bit sensor, a forced handoff with a one- versus two-step bound, and two versions whose menu may or may not force a renewal loop.

[Cross-check](evidence/crosscheck.json): two hidden states, two actions, a single input. Each of four state-action rows has one next-state bit, one feedback bit and one admissibility bit. For each of 4,096 specifications test all three nonempty initial sets. Compare greatest-fixed-point elimination to bottom-up enumeration of observation trees by the set of starting worlds served. Four rounds suffice because there are only three nonempty candidate subsets and the finite approximants decrease. No errors in 12,288 comparisons. A separate 128-case exercise varies first disclosure, action constraints and whether the private mode can change after the disclosure. Four cases need memory; four analogous cases lose the benefit when the hidden bit can change. No measured frequency for real systems follows.

## Pulse-only diagnostic design

[Observed runs](evidence/pulse-lab.json) · [search](inverse.py) · [results](evidence/probes.json). Each of 12 codes is prepared from reset with a public access word on a fresh worker for each of four probes. Ignore access costs and all status, installation markers and earlier pulses when scoring the final-bit signatures. The suffixes are `2 5`, `0 6 2 5`, `5 0 6 3 2 5` and `6 4 3 6 2 5`. There are 48 actual traces. This does not assume the ability to restore an arbitrary real hidden state.

**Exact finite search for total length.** For each one-symbol suffix keep its mask of starting codes giving a pulse. Prepending i to a nonempty suffix replaces its mask M by the preimage under the deterministic successor map of i. Breadth-first closure gives all 339 realizable masks with shortest lengths; the longest shortest representative has length ten. Branch over increasing indices of distinct nonconstant masks sorted by length. For a shorter four-mask solution, prune if the current length plus the cheapest possible remaining lengths is already ≥18 or if a current block exceeds $2^k$ with k probes remaining. Either condition precludes improvement. Constants or duplicate masks cannot separate twelve states with three useful bits. The four witnesses separate and the search finds no shorter total. This bound applies to the number of opcodes, not time or physical cost, and only to four fixed, independently restorable final-bit probes.
