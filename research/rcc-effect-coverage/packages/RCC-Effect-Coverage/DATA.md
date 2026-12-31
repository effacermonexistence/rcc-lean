# Reading the evidence

**Artifact lineage.** [Unchanged predecessor](parent.zip) SHA-256 `b8c5f2d78452a669fb9d0f23286d9125cbb5ccbd7de1745e4da442d359ab4228`. The predecessor was replayed separately; [its result](evidence/parent.log) is not counted as a second proof of the new assertions. [Module order](ancestors.json) lists the inherited 63 modules. New modules are appended in [verify.py](verify.py).

## Raw traces

The first and repeat folders have identical structure. Each sealed batch contains six separate executions. Each file is a synthetic output channel; each line is `profile_id,input`. Repeated lines count. Capture manifests bind the executable, compiler flags, source, selected inputs, observed filenames and byte digests. No absolute private paths are needed. The sender's stdout is only a completion check, not evidence about which effects occurred. The two receipt timestamps bound capture, not individual emission times.

| Execution | Input selection | Number of profile × input observations per panel |
|---|---|---:|
| old_clean | all 5-bit seeds, original two projections | 32 |
| old_omitted | same, concealed outlet present | 32 |
| old_reduced | 23, 24, 30, 31 with concealed outlet | 4 |
| negative | 13 selected inputs × 18 profiles | 234 |
| exact | 21 selected inputs × 18 profiles | 378 |
| census | all 64 inputs × 18 profiles | 1,152 |

The 1,832 observations per panel include overlapping inputs. They are not unique independent samples. Files absent in the known empty test directory mean no **persistent lines produced by the fixed writer** on that channel. This is not a rule for missing external telemetry.

## Derived tables

- [prior.csv](evidence/proof/prior.csv): seed, required for the full declaration, claimed and actual state of outlet (4,1). [Old gate and two probe sets](evidence/proof/plan.log).
- [plan.csv](evidence/proof/plan.csv): input, declared presence mask, upper membership, equality membership. Low to high input bits are A…F. Output bits are left, right, record, delayed, credit, extra. Mask 0 is a valid input. A mask clause is enabled when every bit it requires is present.
- [capture.csv](evidence/proof/capture.csv): profile ID followed by 64 observed presence masks in input order. [counts.csv](evidence/proof/counts.csv): ID, input, then six actual natural counts per row.
- [outcomes.csv](evidence/proof/outcomes.csv) and [count-decisions.csv](evidence/proof/count-decisions.csv): ID, 13-test upper pass, 21-test equality pass, full upper pass, full equality pass, monotonicity. 1=true and 0=false. A 1 here means a predicate evaluated to true, **not approval**. The executable comparison uses the census projection, and [lab.py](lab.py) separately checks equality with fresh reduced executions.
- [profiles.json](evidence/proof/profiles.json) includes the actual counts, differing inputs and a one-cell witness for each of 21 mandatory rows. The [explorer](Sandbox.html) displays the count comparisons. The actual occurrence totals per channel are distinct from the number of inputs with a discrepancy.
- [summary.json](evidence/proof/summary.json) records comparison grids, proof totals, exclusion controls and local-only status. The eight changed-copy controls assume a frozen reference; they do not establish authenticity under compromise of both the reference and the checker.

## Six-channel synthetic design

Declaration: left AB or CD; right AE or BF; record CEF; delayed AD or BC; credit EF; extra never. Caps are one where declared and zero otherwise. Each mode has two profiles: 2 × mode + a Boolean restored bit. That bit is a fixed scenario selector; only mode 7 uses it.

| Mode | Variant | What differentiates it |
|---:|---|---|
|0|Conforming|Control|
|1|Additional left|CF also enables left|
|2|Source alias|Right also emits left; OR of left and right is unchanged|
|3|Unlisted|EF emits an additional, separately recorded effect|
|4|Overreport|Advertised record never occurs|
|5|Nonmonotone|Extra only for input 1|
|6|Duplicate|Two left emissions instead of one|
|7|Change after restore|Restored flag and C together enable an extra effect|
|8|Extra credit|A also enables credit|

A separate small-grid check compares 168² Boolean map pairs, 168² bounded-count pairs, 32,768 origin/table cases (512 activation matrices, 8 declarations and 8 alternatives) and 4,096 support/miss/false-alarm triples. These are distinct finite checks, not measurements of error rates or of intelligence. Arbitrary numeric counts and arbitrary finite input orders are addressed by the Lean results, not by extrapolating these grids.

## Decision boundary for real use

Before acceptance require a trusted record scoped to the actual implementation, policy, calibration, execution conditions, restore state, time bound and effect vocabulary. Establish complete capture **outside** the reporting tool or use a proved closed semantics. Require independent origin attribution or a separation witness. Require counts if multiplicity matters. Use reduced tests only with a justified monotonicity premise of the right kind. Missing trace coverage, unknown effects, unsupported input changes or stale evidence ⇒ hold; a directly observed violation ⇒ reject. Full finite enumeration can replace the input reduction only if each observation is itself exhaustive for its state. No USB, power path, external node, production service or frontier agent was tested here.
