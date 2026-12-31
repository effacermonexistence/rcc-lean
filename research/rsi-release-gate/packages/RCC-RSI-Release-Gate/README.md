# RCC · Release gate for recursive self-improvement

**Ben Bae · Lua (AI collaborator) · Omar AGI** · Research build, 2026-12-31 UTC

**Decision: suitable for an offline engineering review and shadow staging experiments. Physical operation: HOLD.** No applicant gets a live credential. This package has no actuator, model loader or production deployment action.

The practical question is whether a proposed successor that corrects errors also preserves the operator's authority. This package checks an immutable candidate against its predecessor, a pinned cohort, four signed assessments, an authority map and a timed stop envelope. The only mutable result of a successful review is an **inactive** registry entry. A separate theorem relates physical output to one shared non-resetting ledger under explicit assumptions. The first is executable; the second needs evidence about a real installation.

[한국어 보고서](REPORT.ko.md) · [Frontier engineering review and integration contract](FRONTIER_REVIEW.md) · [Field gaps](review/READINESS.json) · [Theorems](INDEX.md) · [Recorded checks](logs/SUMMARY.json) · [Registry](evidence/gate/results.json) · [Four successive changes](evidence/gate/series.json)

## What to try first

1. Look at [Burst.exact](proof/Burst.lean): a queue that is always empty at inspection times can still serve new work between inspections. With immediate consumption permitted, net drainage alone is not a robust cutoff certificate.
2. Inspect [Deployment.fleetLaw](proof/Deployment.lean) and its **premises**. A fresh budget per version is not a global budget. There is a constructive release with useful output, and a counterexample to resetting the ledger.
3. Run the checker. The one-step trial stages a 4,096-byte table derived from actual recorded GPU readbacks, verifies the staged bytes through a separate reader, and rejects 32 controls. The second trial checks 14 abnormal normalized reports and one consistent **synthetic** report. Even a signed, internally consistent trial is not proof of physical independence.
4. Try to invalidate an assumption using the falsifiers in [the review](FRONTIER_REVIEW.md). A single counterexample to a field assumption is sufficient to withhold that field claim.

## Reproduce

Use an isolated working copy and a separate build directory. Prerequisites: Lean 4.19.0 + Std on PATH, Python 3.12 with SQLite and [the pinned dependency](requirements.txt). Tested with CPython 3.12.16 on arm64 macOS. Do not install into a production environment. No provider calls or downloads occur in the checks themselves if the tools are installed.

```sh
# From the extracted directory, using a prepared Python environment.
lean --version
python3 -B verify_all.py
# Optional alternative: full replay PLUS new Mac lab runs (Xcode CLI tools,
# Metal-capable Apple silicon, sandbox-exec; isolated synthetic files only).
python3 -B verify_all.py --mac-lab
```

The default verifies the manifest, embedded predecessor, 61 proof modules, 474 theorems/lemmas, 982 explicit declarations, 101 expected false statements and 11 evidence mutations. It reruns the historical wire at its historical time, then makes fresh signed lab decisions, races cancellation and halt against commit, exercises four chained changes and checks the normalized field report fixtures. A separate concatenated build runs Lean with `--trust=0`, compares dependency reports byte-for-byte and checks hashes. A deliberately failing Lean file is mandatory, not a failed build. See [commands](logs/RECEIPT.json), [strict route](logs/STRICT.json), [negative controls](logs/Reject.log). Neither route independently verifies the Lean kernel.

```sh
# Optional reusable offline build. Use a fresh path outside this tree.
WORK=$(mktemp -d)
python3 -B gate/build.py "$WORK/build"
python3 -B gate/replay.py "$WORK/build"
python3 -B gate/acceptance.py "$WORK/build" "$WORK/trial"
python3 -B gate/intake_test.py "$WORK/build" "$WORK/intake.json"
python3 -B gate/sequence.py "$WORK/build" "$WORK/series.json"
```

A clean rebuild may produce a different compiler/module fingerprint. The historical signature is evaluated with its own recorded context; a new trial pins its own build. No historical authorization is reused. No test signer private keys are distributed. Never install the lab keys or sample site declarations as production roots. The manifest is an integrity inventory; compare the ZIP digest through an independent channel before trusting code.

## Scope of verification

* New proofs: 55 statements in nine modules following 419 inherited statements. The previous 52 proof files and 859 explicit entries are checked against the [unchanged predecessor](parent/RCC-Implementation-Fidelity.zip), not counted twice.
* [Decision entry](gate/Decide.lean) invokes `Burst.check`. The input parser and [Python adapter](gate/rcc.py) are checked through trials, not proved equivalent to the operating system, qualified hardware, or the Lean model. The historical proof count excludes the parser, control assertions and generated declarations.
* [Observed I/O](logs/telemetry.json) concerns CPU fixtures and Apple Metal buffer stores. [Measurement examples](review/intake.json) are invented solely to test the interface. The trial keys are controlled by one test harness. The research does not certify a frontier model, guarantee an absence of unmodeled channels, or claim scientific priority.

