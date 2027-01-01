# Reproduce the observer study

[한국어](REPORT.ko.md) · [Paper](README.md) · [Source and limitations](SCOPE.md) · [Lean index](INDEX.md)

Use a fresh extraction of the published ZIP. Run the following from the directory holding the ZIP and its companion SHA-256 file (on Linux, substitute `sha256sum` for `shasum -a 256`):

```sh
shasum -a 256 -c RCC-Emergent-Observer.zip.sha256
unzip -q RCC-Emergent-Observer.zip
cd RCC-Emergent-Observer
uname -sm
lean --version
python3 --version
LEAN_NUM_THREADS=2 python3 -Bu verify.py
```

Prerequisites: Lean 4.19.0, including Std, on PATH or already available via the provided [toolchain pin](lean-toolchain); Python 3.12.16 standard library. No network, Mathlib or API key is needed once the tools are installed. Avoid adding any files under the extraction. Evidence is compared byte for byte; formatting changes can break replay. Do not use the maintainer-only flag `--record`: it will refuse an existing evidence directory.

## Checks

1. [Payload manifest](SHA256SUMS.txt) before and after replay. The archive hash is deliberately external. [ORIGINS](ORIGINS.json) pins the ten unchanged parent modules and their normalized index, with the inherited flag set to false for `new`. Source tree: [parent revision](https://github.com/effacermonexistence/rcc-lean/tree/43e56ae7b688ebfd46d4bad0641a45d6c3708dc4/research/rcc-nine-repairs/packages/RCC-Nine-Repairs).
2. Build each of 27 source modules in a new temporary directory. Warnings are errors. [verify.py](verify.py) checks explicit declarations using an index specialized to this source style. It compares the axiom report from compiled imports against a single concatenation from source with `--trust=0`. The [axiom audit](evidence/axioms.log) permits only propext, Classical.choice and Quot.sound, and lists dependencies per name. It covers named source declarations, not every generated projection or auxiliary theorem in Lean. The [type log](evidence/types.log) gives the actual types for the 117 new theorem/lemma declarations. No handwritten extension counts toward that number.
3. [Negative controls](Reject.lean): 25 false concrete claims must fail at the expected lines for the expected reason (`decide +kernel` proves their negations). Check the [diagnostics](evidence/negative.log); a generic compilation failure is not a pass. These controls are not a completeness test for the model.
4. Run [Grid](Grid.lean). [Python](check.py) generates a second answer independently of the formula implementation, using neighbor evolution, opposite pulse-pair enumeration, and Hamming disagreement times. All output rows must match. The Python comparison is a finite check, not the basis of the general proofs.
5. Compare every regenerated evidence file against the archived evidence. [Build receipt](build.log) is the original record pass; two full fresh-extraction replay transcripts are stored separately alongside the archive. Linux runs in a disposable, offline ARM64 guest on the same physical Mac, not a second laboratory. The [guest input hashes](guest-inputs.json) document the kernel, initrd, runtime libraries, Python and Lean artifacts. Reproduction does not require the original VM.

## Observation grids (CSV without header)

| File | Columns | Scope |
|---|---|---|
| [birth](evidence/birth.csv) | N, active, refractory, direction bit, tick, base-three word as integer | 2,240 complete states; N=3…16 through tick 2N; every treatment and mirror. Read the word padded to N trits, position zero most significant. |
| [time](evidence/time.csv) | N,a,b,e,h,required ticks | 10,296 threshold checks; N=3…24, all ordered positive lags up to N/2 with sum below N, e,h=0…2. |
| [clock](evidence/clock.csv) | N,s,u,e,required ticks or 0 for impossible, suggested spacing | 1,404 checks; N=3…20, all short spacings, u=0…3, e=0…2. A suggested spacing is meaningful only for feasible rings. |
| [triad](evidence/triad.csv) | train spacing, site, tick, forward cell, backward cell | 1,080 ternary comparisons, three trains, three sites, two circuits. |

## Other checks

[Checks](evidence/checks.json): every nonempty cyclic word with the required spacing, N=3…12. Evolve opposite signed starts, compute every different-site mask, and compare minimum whole-site distance with the residue formula for every nonempty panel. Test the distinguishing-coordinate condition for each possible initial site. For triples, normalize by rotation to contain zero, enumerate each pair of other sites through N=60 and test regular pulse collisions against gcd. For the 60-site experiment, use all 10 admissible regular spacings, all phases, both signs and each anchor; the second site is picked using only the first observed tape and site labels. For the drift example the 54 checks are three periods × nine ordered moves × two jump bounds, comparing actual arrival-pair sets. These counts overlap conceptually and do not represent independent experimental samples.

## Offline viewer

Open [Lab.html](Lab.html) locally. No dependency or upload. It evolves the two rings from initial data. To repeat the optional viewer check use Node, Playwright and Chromium; on macOS it defaults to Chrome. The visual viewer is not part of the Lean proof.

```sh
CHROME=/path/to/chromium node check-viewer.cjs
```

The [browser log](viewer.log) reports mobile and desktop offline checks against the time grid. Displayed ticks use abstract model time; wall-clock animation speed has no mathematical significance.

Credit: Ben Bae (research direction), Lua (AI collaborator: derivations, formalization, tests and drafting), Omar AGI (project). [Repository terms](notices/REUSE.md): code MIT, original research text and diagrams CC BY 4.0. Retained citation and notice files refer to the earlier work, not to a new tagged release.
