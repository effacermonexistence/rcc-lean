# Rebuild and check RCC 1.8.0

No account, private source, key or inference service is needed. Use ordinary Python 3.9+ with assertions enabled. Earlier model recordings are replayed offline; no new empirical run is included. Use a clean copy, not a previously built working tree.

## 1. Stock Lean 4.19.0 (offline after getting Lean)

~~~sh
git clone --depth 1 --branch v1.8.0 https://github.com/effacermonexistence/rcc-lean.git
cd rcc-lean
git rev-parse HEAD
sha256sum --strict -c SHA256SUMS.txt       # macOS: shasum -a 256 -c SHA256SUMS.txt
lean --version
python3 -B verify.py --export-audit ../fresh-audit18
~~~

The output directory must not exist. If necessary add `--lean /absolute/path/to/bin/lean` to the Python command. [verify.py](../verify.py) makes a fresh compilation directory, compiles 108 stock modules, imports them together and reads the resulting kernel environment from a separate process. Rejection checks first compile the positive witnesses, then require failure at the contrary type. The earlier arithmetic rejection is retained. The release run must print:

~~~text
PASS: v1.8.0 | 797 stock declarations; packet, window, rate and queue checks; analytic targets separate
~~~

- [Index](INDEX.md) · [Machine-readable source positions](index.json) · [Types, digests and classifications](classification.json)
- [Kernel dependencies](evidence/graph.json) · [Axioms](evidence/axioms.json) · [Import map](evidence/imports.json) · [Earlier dependency list](evidence/legacy.json)
- [Controls](controls.json) · [Negative diagnostics](evidence/rejections.json) · [Full macOS output](evidence/verification.txt)
- [Separate AI-agent check](evidence/peer/REVIEW.md). The peer used fresh new modules but inherited dependencies, not a new kernel implementation. Its cited local log filenames are mirrored with a .txt suffix in this directory.

The stock run checks 634 inherited and 163 new public declarations, including lemmas and examples. 141 have empty axiom reports. The allowed transitive axiom set is propext, Classical.choice and Quot.sound. There are 126 rejection checks, including 22 new pairs; the positive halves are not counted again. The closure test follows dependencies through auxiliaries and checks theorem back edges. Compiler-generated unused internal records are distinct from the used proof closure. The earlier version's labels are historical, not new originality findings.

## 2. Closed analytic link · Lean 4.37.1

Use Linux with Bash, Git, elan, Python, network access for the initial dependencies and ample disk space. The following command retains the old Nairne and 1.7 checks and adds the 1.8 build. Work in a disposable checkout: the supplement writes temporary build products. The [entry point](../nairne/check.sh) uses the external Matveev project at revision [75e0bc940574298e3fdd1cf77934328d544fe1ee](https://github.com/jcobosmeta/lean-matveev-theorem/tree/75e0bc940574298e3fdd1cf77934328d544fe1ee), with its pinned Lake packages. The previous releases and proof bodies are unchanged.

~~~sh
elan toolchain install leanprover/lean4:v4.37.1
(cd nairne && sha256sum -c SHA256SUMS)
RCC17_JOINT=1 RCC18_JOINT=1 bash nairne/check.sh
~~~

The existing Linux [analytic workflow](../.github/workflows/nairne.yml) has a historical name. For the canonical repository it invokes both joint builds through the entry point. The [stock workflow](../.github/workflows/verify.yml) cannot by itself certify the analytic targets. The release's two Linux log attachments identify their job URLs and commit. Required last analytic line:

~~~text
PASS: RCC18 calendar equivalence, critical exponents and hazard results
~~~

[transport.py](transport.py) loads the public 1.7 assembly recipe. In a fresh directory it reconstructs RateCore, Numeric, Series, VerifiedRate, Transfer17 and Joint, followed by Transfer18 (the same VPulse and VClock bodies under a module header), [Phase](Phase.lean), [Physical](Physical.lean), [Risk](Risk.lean) and a separate joint axiom import. See [the inherited source transformation](../rate/BUILD.md) for the older, version-specific Deadline tactic. Native Linux uses the actual upstream Matveev.StatementCheck import. Mathlib.Analysis.PSeries provides the condensation and real p-series tests. No assumption replacing the power gap, summability result or desired bound is introduced.

The [macOS analytic transcript](evidence/analytic.txt) reuses the v1.6 grouped Matveev objects with their pinned public olean hashes, plus matching Mathlib artifacts and two additional compiled Mathlib modules; it recompiles the local proof chains. The native and grouped source digests differ only in VerifiedRate's import. Neither the upstream source nor its libraries are redistributed. [Analytic inventory](evidence/analytic.json) records both assembly identities, the extra library source digests, 24 new analytic-only declarations and the transitive axiom reports for all 47 names including 23 stock transfers. Eight transferred theorems include Classical.choice in the 4.37.1 environment but not in the earlier toolchain. Use the respective reports; preserving the statement does not imply byte-identical elaboration. Warnings in compatibility builds are distinguished from proof errors. Stock builds treat warnings as errors. External library internals are not counted as new RCC declarations. The kernel and the provenance of its trusted libraries remain part of the trust boundary.

## 3. Small computations, tables and document

~~~sh
python3 -B sustainable/effective.py
python3 -B sustainable/tables.py
python3 -B sustainable/tables.py --export ../new-rate-figures
(cd paper && tectonic --untrusted sustainable.tex)
~~~

The first program uses exact integer and rational comparisons. Two block checks and the paired irregular examples are finite controls, not evidence of convergence or executable frontier AI. The second exhausts schedules with increments in {0,1,2} through horizon 8, enumerates small occupancy envelopes, checks rational survival products, and compares the four [CSV and SVG files](figures/) byte-for-byte. The PDF source contains its own numerical examples and links. Rebuilding a PDF need not reproduce its metadata byte-for-byte.

For a release ZIP, compare the downloaded file to the release SHA256SUMS.txt, extract into an empty directory, check the internal SHA256SUMS.txt, then perform both builds. A release tag and a zipped source tree are separate objects; a file hash is not an assertion of priority or independent human review.
