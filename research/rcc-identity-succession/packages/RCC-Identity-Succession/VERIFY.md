# Independent replay guide

[Research](README.md) · [한국어](REPORT.ko.md) · [Source index](INDEX.md) · [Originality](ORIGINALITY.md)

## Exact archive

Verify the sibling SHA-256 file. Unpack the ZIP into a new directory. In **RCC-Identity-Succession**, use Lean 4.19.0 (standard library only) and CPython 3.12:

```sh
uname -sm
lean --version
python3 --version
LEAN_NUM_THREADS=2 python3 -Bu verify.py
```

No cloud account, inference, network, model weights or physical equipment is needed for the proof replay. Do not add files to the extraction. Do not use `--record`, which is only for creating the initial proof evidence. New replay outputs go to a temporary directory. The replay checks the entire manifest before and after execution.

The [verifier](verify.py) compiles modules with warnings fatal, checks their named axiom reports against one combined source under `--trust=0`, rejects unapproved dependencies, and compares the entire reproduced evidence directory byte-for-byte. [Local build log](build.log), [types](evidence/types.log), [axiom audit](evidence/axioms.log), [source positions](evidence/index.json). Counts refer to explicitly named source declarations, not compiler auxiliaries or diagnostic executables. The only allowed dependencies are propext, Classical.choice and Quot.sound. Sixteen added statements use no axioms. The existence proofs using classical choices are not claims of a computable policy.

[ORIGINS.json](ORIGINS.json) pins [Identity Witness](https://github.com/effacermonexistence/rcc-lean/tree/f5270bd471faab4fc27b01dc7a8851f4db351822/research/rcc-identity-witness). All 15 proof modules and 204 indexed declarations (114 theorems) from that study are retained. The previous new/retained flags refer to its own parent, so they are restored when verifying that index digest. Eleven modules add 91 proof statements for a total of 205 and 372 indexed declarations. The independent previous runs remain separately counted; historical packages overlap.

## Cross-platform evidence

The [prior guest transcript](history/linux-prior.log) records actual replay of the unmodified Identity Witness, Residence and Theory Atlas archives in an ARM64 Linux guest. Their proof totals are **not additive**. The new archive's own Linux replay transcript and SHA-256 are outside the archive in the public research directory, avoiding circular self-attestation.

The comparison uses macOS ARM64 and Linux ARM64 on the same physical host. The offline guest used a Debian 6.1.0-50-arm64 kernel and initramfs, an ephemeral in-memory filesystem, no guest network, no shared host directory and no host disk attached. The compiler reports `aarch64-unknown-linux-gnu` and the same Lean release commit as the macOS build. Its distribution is the ARM64 Linux build of [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0). CPython 3.12.16 is from the ARM64 GNU/Linux [Python standalone release](https://github.com/astral-sh/python-build-standalone/releases/tag/20261215). [Guest input digests](history/guest-inputs.json) identify the actual downloaded files, not an attestation of a third-party execution. A Linux user can run the three commands above and the verifier on their own system; recreating the VM is unnecessary. This checks OS portability on ARM64, not x86 compatibility or a second proof kernel.

## Challenge sets

- [Reject.lean](Reject.lean) must fail at lines 3–19 individually with explicit kernel rejection of false claims; an unrelated error does not pass. See [negative.log](evidence/negative.log).
- For r,b,D in 1…3, [Grid.lean](Grid.lean) solves deterministic instances by recursive search over questions and replies, testing admissible actions at each leaf. [check.py](check.py) instead forms complete transcripts, checks that prefix replies do not depend on future probes, and combines maximal jointly feasible subsets across branches. The closed form is not the decision rule.
- [runs.csv](evidence/runs.csv): 6,278 rows, 81 full-cohort constructions. Columns: family (2 frozen binary, 3 frozen ternary, 4 rewritten binary), r, b, D, size, subset mask, decision. Bit 0 denotes the first world. Address words are lexicographic; in family 2 the shared center precedes private groups, and in the others veto 0 comes first. All subsets are checked through size 10 worlds; larger cohorts use empty, full and each single deletion. This tests minimality because feasibility is downward closed.
- [coordinate.csv](evidence/coordinate.csv): 442 additional masks over nine cohorts, same schema with family 5 and b equal to the number of permitted vectors. Lean enumerates vectors; Python compares the addressed pairs.
- [changes.csv](evidence/changes.csv): 2,816 rows. For n=0…10 and an eight-bit input, the first two low bits choose the initial protected bit and encoding; six remaining bits are ordinary inputs. Start at level n, make n replacements, then one more. The final four columns are the levels before and after the last replacement, resulting protected bit, and response on the newly included task.
- [finite.json](evidence/finite.json): additional one-round census uses r=2 and three commands. For each reply table and each veto the Python solver constructs the bitset of allowed plans. It tests all 400,102 subsets of sizes 1 to 6 over 12 binary or 27 ternary constraints. Exactly 12 binary minimal obstructions of size 5 and 324 ternary ones of size 6 occur. This scan does not inspect larger subsets; the general upper bounds are proved separately.

The test programs help find specification mistakes. They do not justify a behavioral measurement model or replace the Lean proofs. The [historical notices](notices/REUSE.md) preserve upstream attribution; the citation metadata in that subfolder is for the earlier work. Research direction: Ben Bae. Formalization, code, tests and drafting: Lua (AI collaborator). Project: Omar AGI.
