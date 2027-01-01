# Reproduce and challenge the results

[Paper](README.md) · [한국어](REPORT.ko.md) · [Index](INDEX.md) · [Recorded viewer checks](evidence/viewer.log)

## Run

Check the archive digest before unpacking. Inside a fresh RCC-Open-Horizon extraction use Lean 4.19.0 and CPython 3.12 with its standard library. Recorded on macOS arm64 with Python 3.12.16. A disposable temporary directory outside the study and permission for the local Python/Lean subprocesses are required. No device, network, account, model or Mathlib is needed after toolchain setup.

```sh
lean --version
python3 --version
LEAN_NUM_THREADS=2 python3 -B verify.py
```

[verify.py](verify.py) checks the inventory, compiles the 83 modules from source into an empty directory with warnings as errors and compares modular axiom reports to a joint Lean compilation under `--trust=0`. The joint file imports Std, removes internal imports and replaces the embedded print commands in Moving, Unbounded and Bridge with the common audit. The original source modules remain unchanged. The scanner checks for proof placeholders and a list of unsafe shortcuts. Its declaration count covers the explicit top-level forms in the proof tree, not compiler-generated names, negative examples, generated fixtures, IO drivers or the compiler itself.

[Parent ZIP](https://raw.githubusercontent.com/effacermonexistence/rcc-lean/f226891893fc3bae5c724f8ad041ae507f4a2525/research/rcc-hidden-version/archives/RCC-Hidden-Version.zip) · [Source hashes](basis.json) · [Input receipt](evidence/origin.log). For an additional independent byte check, save the previous ZIP outside the new extraction and run `python3 -B check-origin.py /path/to/RCC-Hidden-Version.zip`. The archived parent inventory in evidence/origin refers to that archive only. All 74 retained modules, 1,131 earlier index entries and 124 inherited negative controls were compared. Earlier numerical experiments are not added to this study.

The new nine modules add 80 statements, giving 674 theorem/lemma statements in the combined tree. Of these, 79 have no reported axioms and 595 use only a subset of propext, Classical.choice and Quot.sound. [Formal receipt](evidence/proof/formal.json) · [1,278 explicit declarations](evidence/proof/index.json) · [Types of additions](evidence/proof/types.log) · [Axioms](evidence/proof/axioms.log). Each of the [148 negative controls](Reject.lean) must fail with the intended false-decision diagnostic at the corresponding line, not just any compiler error. [Negative log](evidence/proof/negative.log).

The verifier launches [rail.py](rail.py) in an isolated Python subprocess to generate the event records. [Grid.lean](Grid.lean) consumes those rows and checks them against [VirtualRail](proof/VirtualRail.lean) and [TwinLab](proof/TwinLab.lean). [explore.py](explore.py) checks all numeric keys, decimal forms, expected row count, logs, projections and verdicts using a second formulation. It compiles the 42 generated [kernel fixtures](evidence/proof/fixtures.lean.txt) with actual selected values (six parameter settings times seven variants). It then compares regenerated evidence to the archived files byte for byte, checks the HTML payload and checks the inventory again. [Build log](evidence/build.log). Do not use `--record` for replay: it is an authoring mode that requires an absent evidence directory. This is same-host reproducibility, not independent physical validation.

## Model contract

Time is discrete, not measured in real seconds. Each run represents one outstanding ticket, starting at tick zero. The primary rail supplies command permission up to but excluding stop s. Stored energy allows previously queued action strictly before s+r. There is no partial pulse; each unit is a single irreversible modeled event. At d the old attempt either executes or permanently terminates. At d+a its terminal status arrives; the reporting path in the reference case remains powered separately. A current grant and an explicit report of no execution are both required. A fresh command issued then takes b more ticks. The example assumes no duplication inside one dispatch and no other writer. Stop precedes all other events on a tied tick. Sampling after old settlement and dispatch before same-tick arrival are intentional.

The Python discrete-event model keeps a supply flag and a residual counter. It appends events without merging coincident withdrawals. Its controller receives only a message (or absence), current permission, clock, sent latch and the timeout switch. The audit can read the full event list. That is a simulated separation of information, **not** a hardware isolation boundary. The event schema has one slot per old, new and stray channel; unexpected repetition on the same channel raises an error instead of being silently absorbed.

## File layout and test oracle

- [Trials](evidence/proof/trials.csv) and [verdicts](evidence/proof/verdicts.csv) are headerless decimal CSVs keyed by variant, queued (0/1), d=0…4, a=0…3, b=0…2, s=0…8, r=0…2. One parameter point appears once per variant. Trial values follow as supply stop, residual extinction, old effect, signal delivery, signal value, dispatch, fresh effect, stray effect. Stop and extinction are actual tick indices. Event fields use 0 for absence and tick+1 for presence. The signal value is a bit meaningful only when the delivery field is nonzero.
- Verdict values are exact record equality, panel equality, safety predicate, actual effect count and reference effect count. Panel equality uses stop, signal delivery, signal value and dispatch, not the full event list. The safety predicate checks total count ≤1, no dispatch at or after stop, no old/fresh effect at or beyond extinction and no stray effect. This does not require successful service or good telemetry.
- [Horizons](evidence/proof/horizons.csv) has 612 rows: delay assumption H=0…16, actual delay d=0…17, paid bit, timeout authorization at sample H+1, certified authorization at sample H+1 and certified authorization at sample d+1. The two authorization times are separate evaluations, not repeated sends. A positive authorization when the bit is paid would duplicate the effect if exercised. A wait is not counted as successful service.
- [Selected examples](evidence/proof/examples.json) · [Summary](evidence/proof/summary.json). Variant counts are a designed grid, not real-world risk estimates. Zero checker disagreements means that observed outputs and detection results agreed with the expected behavior of the reference and the intentionally faulty systems. It does not mean zero violations.
- Open [Sandbox.html](Sandbox.html) locally for the offline replay. It reads a compact table of measured simulation rows, not a live serial connection. Optional additional display test: `CHROME=/path/to/chromium node check-viewer.cjs` with Node and Playwright. It decodes the stored table and compares it to the CSVs at desktop and mobile widths.

|Variant|Change under test|
|---|---|
|0|Reference behavior|
|1|At tick zero, a blank signal can authorize an immediate replacement|
|2|Observation power is lost with the main supply|
|3|The sensor reports unpaid even after successful old execution|
|4|The permission bit is taken from startup rather than the time of use|
|5|An old queued job may act after stored energy should have expired|
|6|A second simulated path produces an unreported effect at the extinction boundary|

## Falsifiers and limits

Find an admitted prior-paid trace on which a certified causal reader emits unpaid, or a target-paid prefix missing in the simulator for which *every* simulator-safe gate nevertheless transfers. For the branching theorem, an infinite next-read alphabet or an excluded limit path is a change of assumptions, not by itself a refutation. A controller with a second evidence source changes the memory requirement.

For the clock model, a valid reference execution with two effects or a post-cut dispatch would be a counterexample. An extra output path is deliberately outside that model; it challenges deployment adequacy instead. [TwinLab.finiteTrap](proof/TwinLab.lean) supplies a family that matches an arbitrary finite campaign and still fails outside it. No finite sample count alone supplies the universal transfer premise.

The Lean kernel checks the stated conditional implications. The host OS, Python event loop, parser, compilation pipeline, source-index extraction, process isolation, truth of actual sensor claims and completeness of observation are not all formalized. The 42 fixtures are a subset of the 22,680 rows and not additional independent trials.
