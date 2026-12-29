# Private verification record

Scope: audit of **RCC (Recursive Collapse Constraint)**, public work credited to Ben Bae · Lua (AI collaborator) · Omar AGI. Frozen target [573500af82302f4cf9cb842994eca4438d4d2f4d](https://github.com/effacermonexistence/rcc-lean/tree/573500af82302f4cf9cb842994eca4438d4d2f4d). Historical tags remain distinct. The [unaltered public archive](reference/rcc-lean-1.8.0.zip) includes the upstream LICENSE, LICENSES, REUSE, original sources and documentation. The private challenge files outside that ZIP are not another RCC release. No external model inference, verifier deployment, repository write or version bump is needed.

## Reproduce without a GitHub account

Use Python 3.9+ without optimization, stock Lean **4.19.0** available on PATH and a new temporary directory. Run from the extracted audit directory, not from an arbitrary unrelated Lean project. No Mathlib is needed to compile the new proofs. Package checksums are relative to that directory.

~~~sh
set -eu
# macOS: shasum -a 256 -c SHA256SUMS.txt
# GNU:   sha256sum --strict -c SHA256SUMS.txt
lean --version
tmp="$(mktemp -d)"
unzip -q reference/rcc-lean-1.8.0.zip -d "$tmp"
src="$tmp/rcc-lean-1.8.0"
(cd "$src" && python3 -B verify.py --export-audit "$tmp/original")
python3 -B checks/pins.py "$src" "$tmp/original"
python3 -B checks/replay.py "$src"
python3 -B checks/periodic.py
python3 -B checks/index.py "$src" "$tmp/index"
cmp "$tmp/index/new.tsv" evidence/new.tsv
cmp "$tmp/index/stock.tsv" evidence/stock.tsv
~~~

The public ZIP SHA-256 is `6d58de37ed7113e2468d3ff82089217006072f63d2019f52e6d397b31143c1ff`. The internal manifest digest is `4aee26aa37b78e3b469bb555c08a84718ce2e60f28be4855154607d7ebdffe7c`. Compare against the [release](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.8.0) rather than trusting only this file. A separate optional network comparison is `python3 -B checks/releases.py /path/to/clone-with-all-tags` with git and curl, using the pinned metadata. Require 28 MATCH lines, zero UNCONFIRMED and exact file counts for all ten tags. Check the [actual output](evidence/release-check.txt), not just a script exit status. Compare external tag and asset digests again if the public object changes.

## What ran

| Layer | Receipt and scope |
|---|---|
| Historical integrity | [Release inventory](evidence/public-releases.json), [Git refs](evidence/public-tags.tsv), [download report](evidence/release-check.txt). All 28 published assets matched recorded digests. Ten main ZIPs, 2,149 file occurrences counting repeats across versions, matched each tagged tree by contents. No claim about local file permissions or authorship from hashes. |
| New stock rerun | [Log](evidence/recheck-419.txt), [manifest](evidence/frozen-source.txt), [pin report](evidence/pin-report.txt), [locations](evidence/stock.tsv). macOS arm64; Lean 4.19.0 commit 6caaee842e94, Python 3.9.6. Run on a detached pinned tree. Stock v1.8 includes prior regression stages: 797 declarations, 141 empty axiom reports, 125 type mismatches plus one arithmetic rejection. All 3,355 graph entries and the 797 axiom records matched the release. Not ten separate compiler replays of historical toolchains. |
| Audit proofs | [Imports](evidence/imports.json), [joint run and control errors](evidence/replay.txt), [new locations](evidence/new.tsv). Fresh temporary builds: 37 inherited modules, 11 audit modules, 127 named theorems including helper lemmas and counterexamples. Reimport and print every listed theorem's dependencies plus the four selector operations. 13 theorem reports empty; others use subsets of propext, Classical.choice, Quot.sound. No nonstandard axiom dependency. Ten correctly typed witnesses, then ten intentional opposite-type failures, checked by name and error class. Their errors are expected. No assertion of kernel consistency or independent implementation of Lean. |
| Finite checks | End of [replay](evidence/replay.txt) and [periodic checks](evidence/periodic.txt). The programs enumerate or reanalyze data offline; no live model or frontier experiments. The first periodic-search implementation spent excessive time computing long returns on losing instances. It was interrupted, then replaced by an exact early-rejection screen before computing the **same** return criterion. Positive instances require a recurrence certificate. No failing mathematical row was removed. |
| Lean 4.37.1 | **Not recompiled in this audit.** [Recorded CI excerpt](evidence/ci437.txt) from [analytic job](https://github.com/effacermonexistence/rcc-lean/actions/runs/52494031201) and [stock job](https://github.com/effacermonexistence/rcc-lean/actions/runs/52494032323) on this SHA. Reconstructed 11 native and 11 grouped source inputs; hashes match both transcripts. Checked the archived 47-name v1.8 joint dependency summary including 24 analytical-only names. Stored logs and proof-text inspection are not a fresh native Matveev/Mathlib rebuild. 4.19 checks the weighted implication **conditional** on the spacing lemma. |

For a **fresh** analytic check follow the full [v1.8 build guide](https://github.com/effacermonexistence/rcc-lean/blob/v1.8.0/sustainable/BUILD.md) in a separate disposable copy with the pinned 4.37.1 toolchain, Mathlib and Matveev, not in the existing research tree. Neither the older Linux run nor its verification during development was substituted for the new causal proofs.

## Independent attack procedure and remaining trust

Three separate AI research assignments challenged (i) selectors and preview, (ii) reduction, irregular calendars and earlier claims, (iii) self-rewrites and shared resources. The main review constructed independent causal and finite-state formalizations, extended the selector through an explicit decoder, checked sharper incidence arithmetic and derived the changing-efficiency limit. Cross-checks included independent inspection of the selector by the resources reviewer, and the return test by the selector reviewer. This is not independent human refereeing or independent model-family replication. During review a proposed exceptional-packet constant of two was rejected: after reaching a dip, capacity must rise again, yielding three in the corrected limsup. A separate intermediate distance bound was corrected from three to four and the final aggregate estimate recomputed. Both corrections are reflected in [REDUCTIONS](REDUCTIONS.md).

The mathematical prose is not kernel-checked by compiling adjacent files. In particular the general-base derivation, sparse-calendar construction, fixed-decoder nonselection example, computability-index reductions, periodic termination, compact-state tradeoff, continuous-time extensions and variable-price asymptotics remain hand arguments. Look at the exact declarations in [new.tsv](evidence/new.tsv) for the proved portion. An invalid theorem dependency, unaccounted side channel, failing placement invariant or prior paper proving an equivalent implication is evidence for further revision, not something the checksums would detect.
