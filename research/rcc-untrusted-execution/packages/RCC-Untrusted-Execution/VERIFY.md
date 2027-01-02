# Reproduce this supplement

[한국어](REPORT.ko.md) · [Paper](README.md) · [All 799 entries](INDEX.md) · [Sandbox](LAB.md)

Download the ZIP and the adjoining checksum from the same immutable revision into a fresh directory. Inspect the scripts. Use [Lean 4.19.0](lean-toolchain), CPython 3.12.16 and a Unix host supporting subprocess file-descriptor inheritance and nonblocking pipes. Only Lean Std and Python stdlib are required for these commands.

```sh
shasum -a 256 -c RCC-Untrusted-Execution.zip.sha256
unzip -q RCC-Untrusted-Execution.zip
cd RCC-Untrusted-Execution
LEAN_NUM_THREADS=2 python3 -Bu verify.py
LEAN_NUM_THREADS=2 python3 -Bu chain.py
```

Use sha256sum on Linux if preferred. The tests create and reap disposable processes, including intentional process exits. They need no hardware, model service, network login or private keys. No privileged operations or external actuators. Do not write extra files into the extraction. The maintainer-only option `--record` creates evidence in a clean workspace; it is not the replay path.

## Checks

- [verify.py](verify.py) checks the [inventory](SHA256SUMS.txt) before and after replay. It compiles 13 modules in a fresh temporary directory with warnings as errors. Eight statements in Least and Mandate are unchanged from the [pinned parent](https://github.com/effacermonexistence/rcc-lean/tree/4239c7b91e3d0945dd5b6ffe08bc0c268a8fb305/research/rcc-hidden-control); 93 statements in eleven new modules bring this local check to 101. There are 201 explicit source declarations. [Types](evidence/types.log) · [dependencies](evidence/axioms.log) · [index](evidence/index.json). A combined source under `--trust=0` must match modular dependency reports. Only Classical.choice, Quot.sound and propext are accepted; 11 new statements have no reported axioms. [Eighteen false claims](Reject.lean) must fail at the intended lines through kernel decision. [Diagnostics](evidence/negative.log).
- The worker, oracle and parent failure replay run again. Generated evidence must match byte for byte. [seal.py](seal.py) extracts the actual contact table and must regenerate the compiled [PipeRows.lean](proof/PipeRows.lean) exactly. [Build record](build.log) · [source digests](ORIGINS.json).
- [chain.py](chain.py) recompiles [FullChain.lean](FullChain.lean) under `--trust=0` and checks all [1,414 dependency reports](chain-axioms.log). This flattened file contains 116 modules: 105 from the previous chain plus 11 additions. Total: 706 + 93 = 799 theorem/lemma commands; the 8 support statements are **not** counted twice. [Initial full check](chain-build.log). Providing the extracted parent package directory as the sole argument to chain.py additionally checks source reconstruction against pinned parent bytes. Earlier experiments are not counted as fresh tests.
- The enclosing publication carries the verification records from macOS ARM64 and an offline Linux ARM64 VM on the same host. [Guest component fingerprints](guest-inputs.json). This is not an independent hardware laboratory or a formal verification of Python, OS internals or an electrical device.
- Open [Lab.html](Lab.html) with [traces.js](traces.js) alongside it after extraction. Optional [browser test](check-viewer.cjs): run `node check-viewer.cjs` with Playwright and Chromium available. It verifies the embedded schedules, observed effects, layout and eight calculator settings at 375 and 1090 px. [Viewer check](viewer.log).

[License and attribution](notices/REUSE.md): code MIT; documentation and original synthetic data CC BY 4.0 as described in the repository notices. Ben Bae · Lua (AI collaborator) · Omar AGI. AI assistance includes formalization, test design, code and exposition.
