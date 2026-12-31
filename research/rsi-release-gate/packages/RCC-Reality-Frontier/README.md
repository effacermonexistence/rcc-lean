# RCC Reality Frontier

**Ben Bae · Lua (AI collaborator) · Omar AGI**  
Local independent review and formal extension · 2026-12-30 UTC · no changes to prior sources or public releases.

[Start in Korean](REPORT.ko.md) · [Audit of all 26 source theorems](AUDIT.ko.md) · [Mathematical paper](MATHEMATICS.md) · [Reductions to prior work](PRIOR.md) · [Index](INDEX.md) · [Reviewer handoff](HANDOFF.md)

**What separates a checked model from an actual effect?** A two-tag semantic certificate exists for every safe modeled plant, but obtaining or checking the link can still require the original safety proof. We give a fixed-tag criterion, a finite Boolean checker with explicit correspondence obligations, and a positive finite-inspection impossibility theorem. Then we calculate how much response-contingent inspection saves under explicit error bounds, and how the latency couples to roster drift and emergency capacity.

## Verify offline

Use Lean **4.19.0** (Std only) and CPython **3.12** (stdlib only, no -O). Recorded host: macOS arm64, CPython 3.12.16. The original research log is Linux x86_64. No network, original account, private path, model call or product credential is required after the matching toolchain is installed. The build uses Bash, awk, grep, tee, mktemp and ordinary Unix utilities.

Check the external ZIP digest, extract into an empty location, then from the root:

```sh
lean --version
python3 --version
sha256sum -c SHA256SUMS.txt  # macOS alternative: shasum -a 256 -c SHA256SUMS.txt
python3 -B verify.py
```

Run only the upstream package with `(cd reality && sha256sum -c SHA256SUMS && bash run.sh)`. Its four type mismatches are **expected**. The full verifier checks the original output, copies sources to fresh temporary directories, rejects placeholders and unapproved axiom dependencies, compares the merged declaration ledger, runs the new negative controls, executes an 8,192-case Lean table truth vector against an independent implementation, and compares regenerated Python diagnostics with the frozen data. Only the first two environment lines are disregarded by the portable original-log comparison; the recorded replay differed on the first line alone.

## What was compiled

| Layer | New modules in merged environment | Named theorem/lemma contributions |
|---|---:|---:|
| Previous Autonomy Frontier including Five-Rate, Moving and Autonomy | 125 | 887 |
| Minimum Trust modules absent there | 2 | 15 |
| Unmodified Reality | 4 | 26 |
| This extension | 20 | 114 |
| **Total** | **151** | **1,042** |

The 125-module parent already contains six of eight Minimum Trust modules. Do not add the full counts of its ancestor packages again. [Source checks](logs/lineage.txt) include each downloaded ZIP, checked against byte-identical working modules. The parent ZIP was copied from the prior verified local output, not attributed to a public GitHub release.

Two basename collisions are resolved only in the throwaway compiler directory: reality/Coverage.lean becomes RealityCoverage.lean, and trust/Boundary.lean becomes TrustBoundary.lean. Their bytes and declaration namespaces are unchanged. The older Coverage.lean and Reality's Boundary.lean retain their names. Relative imports in the working copies resolve within one merged environment. The original driver uses only the original filenames.

[Build log](logs/lean/Build.log) · [Summary](logs/lean/SUMMARY.json) · [All explicit declarations](logs/lean/INDEX.json) · [Axiom printout](logs/lean/AxiomScan.log) · [Types of added layers](logs/lean/Types.log). 1,992 explicitly named source declarations, 1,030 without axioms, 185 theorem/lemma declarations without axioms; the only other dependencies are propext, Classical.choice and Quot.sound. The source inventory covers theorem/lemma, def, abbrev, structure and inductive declarations in these files, not every generated recursor or projection. All 1,700 named entries of the prior integration match in kind, line, file hash, name and axiom set.

[Original unedited replay](logs/reproduction.log) · [Original errors](logs/lean/Reject.log) · [Accepted witnesses](checks/Accept.lean) · [Inversions](checks/Invert.lean) · [Expected failures](logs/lean/Invert.log). Four original and 26 added type rejections. Test-only declarations are not counted. Matching types and axioms is not evidence of faithful physics.

## Independent finite checks

- [oracle.py](oracle.py) and [counts](logs/finite.json): 319,539 comparisons, including the 262,144 original-scope two-state results. The alternative two-state calculation eliminates unreachable rows and compares to a direct nibble policy predicate. It does not import the original evaluator.
- A separate three-state sweep compares the tag hull with subset certificates. A minimax game over remaining lie budgets is checked against an independently optimized integer multicover for all nonempty-subset query menus on up to three alternatives, including empty menus, and budgets 0…2. Fixed schedules are also checked by exhaustive raw transcripts. The roster reference enumerates possible response vectors. The service reference branches on actual two-register reads, possible flips and pulses. Numerical cases are finite diagnostics; the unbounded results are in Lean.
- [checks/Tables.lean](checks/Tables.lean) evaluates the actual checker on every two-tag table, mask and activity setting. [Stored vector](logs/Tables.log) compared bitwise in verify.py; 1,216 accepts in 8,192 inputs. This separate executable cross-check is not included in the 319,539. It checks table logic, not the validity of a sensor.

## Public source pins

- [Reality](https://github.com/effacermonexistence/rcc-lean/tree/87f98ac760f162a21c1088bce847ab2b54202a74/research/rcc-reality) · [Original ZIP](originals/RCC-Reality.zip) · [Original report](originals/RCC-Reality.ko.md) · [commit projection](originals/commit.json)
- [Autonomy](https://github.com/effacermonexistence/rcc-lean/tree/609579a469f4c1cd04c240cc445c500731dc0c8b/research/rcc-autonomy) · [Moving](https://github.com/effacermonexistence/rcc-lean/tree/feeb43bb65f8f343946810109c9017ddaf0369e0/research/rcc-moving) · [Minimum Trust](https://github.com/effacermonexistence/rcc-lean/tree/d3f335cf3f722c3271394fcd1af68624af1da470/research/control-trust) · [Five-Rate Frontier](https://github.com/effacermonexistence/rcc-lean/tree/86bd16778b6c789fbebc3248dd279f1bc24f004e/research/five-rate-frontier)
- The [input directory](originals/) preserves all six ZIPs and the two original Reality digests. [source.py](source.py) records additional byte pins. Test modules and archival logs from parent ZIPs are not independent theorem contributions.

**Not established:** completeness of any deployed plant model, legitimacy of the human reference, physical verification of an actual device, mathematical priority, or a universal law of intelligence. A nominal workload counter is not a capability measurement.
