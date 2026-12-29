# Reproduce the results

**For the physical calendar and risk proofs use [the 4.37.1 build](sustainable/BUILD.md).** The stock verifier below is offline and does not include the Matveev library.

## 1. Get the artifact

The [scope audit](scope/README.md) separates seven propositions. Use the [v1.8.0 release](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.8.0) or the following command. No GitHub login is required.

```sh
git clone --depth 1 --branch v1.8.0 https://github.com/effacermonexistence/rcc-lean.git
cd rcc-lean
git rev-parse HEAD
```

The root [SHA256SUMS.txt](SHA256SUMS.txt) covers every tracked file except itself. From the checkout root run `shasum -a 256 -c SHA256SUMS.txt` on macOS, or `sha256sum -c SHA256SUMS.txt` on Linux. A digest establishes byte identity relative to the manifest, not originality or publication time. For an exact citation record the commit as well as the tag.

## 2. Verify with Lean

Use Python 3.9 or later, and [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0). With [Elan](https://github.com/leanprover/elan) installed, the checked-in `lean-toolchain` selects the version. You can also give the verifier the path to an existing binary. With the toolchain installed, verification can run offline. There is no Lake build, mathlib download, live model invocation, password or key.

```sh
lean --version
python3 verify.py
# If needed instead: python3 verify.py --lean /absolute/path/to/bin/lean
```

The verifier checks the embedded manifests and original ZIP, deduplicates the three shared modules by name and digest, and compiles in dependency order with warnings treated as errors. It first checks the original 16 modules and 77 public declarations, then the nine semantic-fidelity modules, then 21 observer and causal modules. The scope pass adds four modules. The final import checks all 797 distinct public declarations in 108 stock modules after the 12 reduction, seven stream, ten rate, 13 endogenous and 16 sustainable modules with `#print axioms` and a separate Lean environment reader. The explicit allowed list is `propext`, `Classical.choice`, `Quot.sound`. This is not an assertion that all proofs are constructive. See [Lean's discussion of axioms](https://lean-lang.org/theorem_proving_in_lean4/Axioms-and-Computation/). No `sorry`, declared project axioms, or native-decision proofs are used.

An invalid temporary theorem exercises the negative control: two routes cannot be served with one retained symbol and one equality probe. Its arithmetic goal must be rejected. The positive proof of the general bound is checked separately. Expect exit code 0 and this final line:

```text
PASS: v1.8.0 | 797 stock declarations; packet, window, rate and queue checks; analytic targets separate
```

[Joint output](sustainable/evidence/verification.txt) records this run. Release checksums are separate from Lean verification. For a deliberate scratch edit, use `python3 verify.py --experiment` on a copy. It skips the initial historical manifest pass but still checks the joint graph, types, source digests, controls and finite tests. For modified hypotheses compile standalone modules separately. Do not describe scratch results as verification of the frozen version.

### Sustainable rate (v1.8.0)

[Details for both builds](sustainable/BUILD.md) · [Declarations](sustainable/INDEX.md) · [Actual analytic log](sustainable/evidence/analytic.txt). The new paired controls bring the total rejection checks to 126. The stock build alone does not check the separate real series and hazard statements.

### Endogenous verification (v1.7.0)

[Stock index](endogenous/INDEX.md) · [Stock graph](endogenous/evidence/graph.json) · [Closed joint proof](endogenous/Joint.lean) · [Local receipt](endogenous/evidence/analytic.txt). There are 104 stock rejection controls. The analytic build is separate; use the new [instructions](endogenous/BUILD.md). For finite checks run `python3 -B endogenous/examples.py`.

### Rate pass (v1.6.0)

[Stock index](rate/INDEX.md) · [Stock graph](rate/evidence/graph.json) · [Analytic proof](rate/math/VerifiedRate.lean). The stock audit checks 86 rejection controls, preserving all 74 earlier ones. The analytic target discharges the spacing input on the later toolchain. Use `python3 -B rate/cube.py` and `python3 -B rate/noise_check.py` for the two finite checks. These do not use models.

### Deadline pass (v1.5.0)

[Types](stream/classification.json) · [proof graph](stream/evidence/graph.json) · [imports](stream/evidence/imports.json) · [axioms](stream/evidence/axioms.json). The release check includes 74 negative controls (62 earlier, 12 more). Every new proof is checked for transitive dependencies on earlier public theorems. `python3 -B stream/enumerate.py` and `python3 -B experiments/deadlines/pilot.py` replay the finite checks and synthetic pilot offline. No automatic model call. The exported stream-kernel.json also includes compiler entries outside the checked proof closure.

To inspect the main reductions without relying on Python, run from the root with Lean 4.19.0:

~~~sh
set -eu
D=$(mktemp -d)
export LEAN_PATH="$D"
for f in independent-proofs/Deadline independent-proofs/Band stream/lean/Lattice \
  stream/lean/Waterfall stream/lean/Initial stream/lean/Pressure stream/lean/ClockGap \
  stream/lean/TreeSlots stream/lean/Information
do
  lean -DwarningAsError=true -o "$D/$(basename "$f").olean" "$f.lean"
done
~~~

### Independent proof pass (v1.4.0)

[Source map](verification/INDEX.md) · [Dependencies, status and build instructions](verification/README.md). To export the fresh graph and logs select a nonexistent destination: `python3 -B verify.py --export-audit ../rcc-audit-copy`. The old stages retain their original labels. The new pass checks all theorem types and their proof graph and adds 12 paired controls to the original arithmetic rejection, four fidelity, 33 observer and 12 scope controls. Use `python3 -B experiments/verify14.py` to replay just the new finite work.

### Scope pass (v1.3.1)

The earlier 331-declaration import, its original rejection control, four fidelity pairs, 33 boundary pairs, all finite enumerations and the offline pilot are retained. Then, in the same clean build directory, [the scope verifier](scope/check.py) adds the new modules, checks the joint inventory, compares printed and environment axiom reports, and exercises [12 more positive/negative pairs](scope/controls.json). The complete control count is 1 + 4 + 33 + 12 = 50 negative checks. The cases in the [semantic register](scope/COUNTERMODELS.md) are not a test count.

Use `python3 -B verify.py --export-audit /path/to/new-directory` for JSON records. The `scope-*.json` files cover the new import or its controls. The [public register](scope/countermodels.json) and [source inventory](scope/inventory.json) map tested claims to source locations, premise signals and interpretation. Ledger validation checks coverage, not whether prose has a unique meaning. The private-source hash cannot certify the private source to a reader without it.

### Observer and causal pass (v1.3.0)

The existing main-branch GitHub Actions job invokes the root checker, so this pass is part of CI. The [source ledger](boundary/SOURCES.json) reconciles the four cumulative snapshots. The checker imports their non-overlapping increments against the original modules. It requires the [source index](boundary/theorems.json), [paper map](boundary/paper-map.json), paired positive and negated types, [recorded axiom lists](boundary/evidence/axioms.json) and the source/proof dependency closure to agree. See the [audit code](boundary/check.py). The full-distribution reader runs separately from the proof modules. The graphs are project-local, not a list of every Lean library dependency.

The 33 pairs here are additional to the fidelity controls and the original false inequality. Finite tests of the 304 mode disagreements deliberately remove a required hypothesis; they are not in-scope verification failures. With `--export-audit`, files named `release-*.json` cover the historical v1.3.0 import or extension controls, and the unprefixed records retain the v1.2.0 audit scope. Experiment mode still enforces the historical ledger and the public inventory. Use direct Lean commands on a copy for edits that change the interface or line numbers.

### Fidelity pass (v1.2.0)

The same command also compiles nine additional modules, checks the v1.0.0 ledger, imports the two layers together and evaluates four paired negative controls. Use the full Lean 4.19.0 distribution: the environment reader imports Lean itself **after** the proofs. No mathlib dependency is needed. Run `python3 verify.py --export-audit /path/to/new-directory` for the compiler inventory and control diagnostics. The [assumption graph](fidelity/DEPENDENCIES.md) explains generated IR and the unchanged proof allowlist. Original ledger hashes and the new declaration inventory remain enforced in experiment mode; test changes in a copy, not in the frozen tree.

## 3. Check without trusting the Python wrapper

Read a theorem directly in the [index](THEOREMS.md). For the primary active-search result, this minimal shell path writes only to a new temporary folder. Use a POSIX shell from the root:

```sh
set -eu
D="$(mktemp -d)"
export LEAN_PATH="$D"
cd study
for M in RCCAdoption RCCChannels RCCFutureEvidence RCCBattery RCCRounds RCCActive; do
    lean -DwarningAsError=true -o "$D/$M.olean" "$M.lean"
done
printf '%s\n' 'import RCCActive' '#check RCC.Active.allPassive' '#check RCC.Active.exactCapacity' '#print axioms RCC.Active.exactCapacity' > "$D/Inspect.lean"
lean "$D/Inspect.lean"
```

Compare the definitions of `Retains`, `Works`, `run` and `depth` with the [paper](paper/rcc.pdf), not only the theorem names. Compiling a proposition is not a test of its fidelity to the prose.

### Inspect the causal result directly

From the repository root, this alternative builds only the dependencies required for the causal theorem and the one-tick result. No Python wrapper, project metaprogram or network is involved. Use a preinstalled Lean 4.19.0.

```sh
set -eu
build="$(mktemp -d)"
export LEAN_PATH="$build"
cp lean-toolchain "$build/"
for unit in audit/original/RCCBoundary audit/original/RCCScope audit/original/RCCDynamics \
  audit/RCCPremises fidelity/lean/RCCOntology fidelity/lean/RCCStructuralFailure \
  fidelity/lean/RCCConditions audit/RCCAdoption audit/RCCChannels audit/RCCFutureEvidence \
  study/RCCBattery study/RCCRounds; do
  lean -DwarningAsError=true -o "$build/${unit##*/}.olean" "$unit.lean"
done
for unit in FourOnly ChangingViews MenuCriterion Observer FourBridge BinaryWork Calibration \
  Robust Results Compression Locality Feedback Horizon CapacityTest History CausalCone \
  PhysicalBoundary LineWorld IncomingWave SideInformation Neighbor; do
  lean -DwarningAsError=true -o "$build/$unit.olean" "boundary/lean/$unit.lean"
done
printf '%s\n' 'import Neighbor' '#check RCC.Sync.Physical.derivedBoundary' \
  '#check RCC.Sync.Neighbor.oneTick' '#print axioms RCC.Sync.Neighbor.oneTick' > "$build/Inspect.lean"
lean "$build/Inspect.lean"
```

### Inspect the corrected recurrence proofs directly

From the root, with Lean 4.19.0 on PATH, compile the original event definitions and new proofs without the Python wrapper:

```sh
set -eu
build="$(mktemp -d)"
export LEAN_PATH="$build"
cp lean-toolchain "$build/"
for unit in audit/original/RCCBoundary audit/original/RCCDynamics audit/original/RCCScope \
  audit/RCCPremises audit/RCCRecurrence fidelity/lean/RCCOntology \
  fidelity/lean/RCCStructuralFailure fidelity/lean/RCCConditions fidelity/lean/RCCWitnesses \
  fidelity/lean/RCCInevitability fidelity/lean/RCCRecurrenceBridge fidelity/lean/RCCFalsification \
  fidelity/lean/RCCQuantifierBridge fidelity/lean/RCCAlignment scope/lean/RCCPersistence \
  scope/lean/RCCRunSize scope/lean/RCCNullRecurrence scope/lean/RCCCounts; do
  lean -DwarningAsError=true -o "$build/${unit##*/}.olean" "$unit.lean"
done
printf '%s\n' 'import RCCCounts' '#check RCC.Counts.blockCount' \
  '#check RCC.RunSize.recurrenceIffUnlisted' '#check RCC.NullRecurrence.perRuleIff' \
  '#print axioms RCC.NullRecurrence.perRuleIff' > "$build/Inspect.lean"
lean "$build/Inspect.lean"
```

## 4. Replay the component packages

| Package | Command | Earlier record |
|---|---|---|
| First proofs | `python3 audit/original/verify.py` | [12 declarations](audit/original/verification.txt) |
| Assumptions and reductions | `python3 audit/verify.py` | [54 including the first 12](audit/evidence/verification.txt) |
| Contribution study | `python3 study/verify.py` | [40 including 17 reused](study/verification.txt) |

All three accept `--lean /path/to/lean`. Original archives are also available from the release. The original file and section references in the historical notes identify provenance; readers need no private document to review the mathematical definitions or proofs.

## 5. Finite checks without Lean

```sh
python3 audit/check_small.py
python3 study/enumerate_cases.py
python3 examples/challenge.py
python3 boundary/checks/questions.py
python3 boundary/checks/observer.py
python3 boundary/checks/embedding.py
python3 boundary/checks/sync.py
```

- Four labelled worlds: 18,225 assignments of roles, view and raw partition, covering 72,900 trial/encoder combinations. Of those combinations 792 pass both endpoints yet lose a repair under an intermediate disclosure.
- Missing-cell witnesses: 5,230 checks for source sizes 1 to 6. Minimum test counts by exhaustive cover for those sizes are 1, 2, 3, 4, 5, 6 with arbitrary outputs, versus 1, 2, 3, 7, 15, 21 with Boolean outputs. Explicit round construction checked through size 100.
- Active example: 11,423 passive partition/encoding comparisons for up to five routes and 28 minimax optima for up to seven routes. Counts refer to these exact generators, not independent replications or empirical frequencies.

The new checks cover routed questions, expressivity, execution modes, reachable states, causal delay and auxiliary labels. See [recorded outputs](boundary/evidence/verification.txt) and [interpretation](boundary/README.md).

## 6. Local-model pilot: replay vs generation

The root verifier also reconstructs and scores the logged synthetic decisions without running any model. See [the separate protocol](experiments/route-memory/README.md) for the two replay commands, optional fresh local generation and the difference between logical and actual token totals. Regeneration is not part of CI. Matching scores on an offline replay do not constitute a new model run.

## 7. Build the paper

From the root, run `cd paper && tectonic --untrusted rcc.tex`. The release PDF was built with Tectonic 0.17.0. The first typesetting run can require network access for TeX resources. Rebuilding the PDF is optional and outside the proof check. PDF hashes need not match after rebuilding with a different TeX bundle or timestamp.

For the accompanying paper run `cd paper && tectonic --untrusted rsi.tex` from the repository root. PDF container metadata need not be bit-reproducible.

Build the 1.5.0 paper with `cd paper && tectonic --untrusted stream.tex`. The two earlier PDFs are preserved at version 1.4.0.

Build the 1.6.0 paper with `cd paper && tectonic --untrusted rate.tex`. Previous PDFs remain unchanged.

Build the 1.7.0 paper with `cd paper && tectonic --untrusted endogenous.tex`.

Build the 1.8.0 paper with `cd paper && tectonic --untrusted sustainable.tex`.
