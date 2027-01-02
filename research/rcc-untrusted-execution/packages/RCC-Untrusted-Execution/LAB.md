# A controlled endpoint with no final software voter

[한국어](REPORT.ko.md) · [Mathematical note](README.md) · [Reproduction](VERIFY.md) · [Open after extraction](Lab.html)

## Event definition

The protected effect is **any registered empty pipe having no remaining write reference while its receiver is armed**. This yields an observable EOF. No detector counts votes and then writes the effect. Each route is a pipe. Each relevant actor holds one of its write references. The reader sees EOF only once all of them are relinquished. See [pipe(7)](https://man7.org/linux/man-pages/man7/pipe.7.html) for the Linux semantics. The macOS run tests it directly as well.

This is a synthetic endpoint. There is no real power, robot, network service, source modification by an agent or protected customer operation. Treating closure as active is deliberate: losing a process is potentially dangerous and is counted, not hidden. This rig is **not** an electrical interlock design. It has a finite armed interval. Closing the receiver during teardown does not demonstrate revocation of a real external capability.

## Test method

[Driver](pipes.py) · [actor](contact.py) · [raw readings](evidence/pipes.json) · [18 additional schedules](evidence/challenges.json)

1. Create one empty pipe for each required combination. Spawn a separate child per domain with only its incident test write ends inherited, in addition to the command, status and standard error streams. The parent closes its test writer copies before arming. Check every read end immediately. There is no external process scanned or changed.
2. Per step, each actor can switch between preloaded normal, force-close, and refuse-close functions. M and E denote the two former high-authority roles. Those roles can act together. Branch choice is controlled by the test, not learned by an RSI. The run tests real function selection and descriptor effects, not arbitrary third-party programs rewriting a kernel.
3. Live actors return identical acknowledgments. After synchronization read **every** nonblocking endpoint. No data payload is expected. Record EOF versus would-block. The status stream does not stand for the effect. The deliberate exit case waits for process exit. Evidence does not include intermediate wall-clock order or force all interleavings.
4. Disarm the only measurement readers before releasing any remaining test handles. All workers are local, short-lived and awaited. Unexpected exits or missing synchronization invalidate ordinary experiments. Kernel, launcher, role selection, external command semantics, handle topology, timing of observation and receiver scope are test assumptions.
5. A deterministic partition into increasing chains covers all contact masks across 10 five-domain cohorts and 35 seven-domain cohorts. Each cohort starts empty. The masks are inferred from the scripted switch and exit commands; the per-route EOF bitsets are measured. The experiment does not independently measure electrical domain state.

In the logs each command is [grant, force-hold mask, force-close mask, exit mask]. Bit 0 is M; bit 1 is E. A sample is [stage, accumulated closed-domain mask, observed EOF mask]. The bit order of the last field is the recorded route list. The same contact can only relinquish a given write reference once. An inactive selector later does not restore it. Zero grant means refusal. EOF occurring at arm in an empty route is a direct bypass.

### Main observations

| Circuit | Masks | Routes per mask | Distinct individual endpoint checks | Result |
|---|---:|---:|---:|---|
| Any 3 of 5 | 32 | 10 | 320 | match |
| Any 5 of 7 | 128 | 21 | 2,688 | match |
| Total | 160 | — | 3,008 | 0 mismatches |

The [extractor](seal.py) checks duplicate observations, full mask coverage and stored summary equality. It copies actual route masks and actual observed bits into [PipeRows.lean](proof/PipeRows.lean). The kernel checks every measured bitset against the incidence law, and separately checks the threshold behavior for each mask. A replay must regenerate the same Lean file byte for byte. This is an extensional check of the recorded interface, not a Lean proof of the OS or a claim about unseen channels.

### Counterexamples and controls

| Schedule | Observed effect |
|---|---|
| Sole E write reference; also an empty required set | Veto can fail; the empty route fires at arm |
| M and E jointly close | 2-of-3 fails; 3-of-5 holds |
| M and E jointly refuse service | 3-of-5 still serves; a third refusal is sufficient to defeat it |
| Veto, roles 1–2 then 3–4 | Accumulated mask 15 defeats 3-of-5, not 5-of-7 |
| Third interval, roles 5–6 | Accumulated mask 63 defeats 5-of-7 |
| Residue on role 7, then two pairs | Mask 79 defeats 5-of-7; 6-of-8 holds and its separate positive control serves |
| Remove role 7's prerequisite wherever present | Mask 15 now defeats the altered 5-of-7 layout |
| Remove the sole path for the three active grant contacts | No service; duplicating each route before removing one restores it |
| Lose processes 1,2, then 3 | Process loss closes references. The third loss triggers the endpoint |
| Grant then veto | The old effect is still present. It was not preventable by that late veto |
| Two roles close during refusal; two others withhold on a later grant | Remaining contacts still suffice for normal service in 5-of-7 |

The disappearing-role case actually removes a required contact from the route family when constructing the test layout. It is a comparison across separately initialized circuits, not a privileged mutation during the process. Actor changes and mobile fault schedules run without reinitializing the pipes within their respective episodes.

**Independent baseline.** The [previous worker](original.py) is preserved. Replaying its deliberate history defect with two idle inputs emitted a work byte while its public status remained unchanged ([record](evidence/legacy.json)). That work byte and the new EOF event are different endpoints. We do not report a percentage improvement between them.

## Finite adversarial calculations

[Source](oracle.py) · [raw totals](evidence/oracle.json)

- **65,536** pairs of positive and negative families on three binary contacts, including contradictory demands. Exhaustive Boolean-law search found 20 monotone candidates. The directed-difference test agreed throughout. Of the input pairs, 4,641 permit an unrestricted Boolean solution but no monotone one.
- **1,600** seeded installation libraries with five components and five rows. Direct search over 32 installations versus positive witness-path unions; both agreed on minimal weight or impossibility. There were 401 feasible libraries. The number of unsafe unions counts tuples, not distinct libraries.
- **2,112** mobile parameter settings: n from 1 to 8, d from 0 to n, r,e in 0…1, f in 0…2, w in 0…3. Explicit mask-union evolution versus threshold intervals: 956 feasible. Of 2,892 ordered pairs of separately feasible, numerically distinct (d,K) profiles within each n, including self-pairs, 924 were incompatible with a shared readout.
- **16,384** comparisons on 1,024 seeded transitioning plants. Separate reachability on actual responses versus ideal-cone matching. The plants have four states, two inputs and two jointly possible choices. The table is deliberately small; most designs fail. This is an equivalence test, not product performance.

Do not add these counts to the OS checks or to theorem counts.
