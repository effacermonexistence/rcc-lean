# Reproduce boundary succession

[Paper](README.md) · [한국어](REPORT.ko.md) · [Assumptions](LIMITS.md) · [Protocol](SANDBOX.md)

Use a fresh folder. Download the ZIP and adjacent checksum from the same pinned revision. Inspect the code before executing it. Install [Lean 4.19.0](lean-toolchain) and CPython 3.12.16 on PATH; only Lean Std and Python's standard library are used. The worker tests require a Unix-like environment with pipes and file descriptor inheritance. They do not require a GPU, external equipment, a network, root or credentials.

```sh
shasum -a 256 -c RCC-Boundary-Succession.zip.sha256
unzip -q RCC-Boundary-Succession.zip
cd RCC-Boundary-Succession
LEAN_NUM_THREADS=2 python3 -Bu verify.py
```

On Linux use `sha256sum -c` if preferred. Leave the extraction unchanged. Do not write logs into it. [verify.py](verify.py) checks the [exact inventory](SHA256SUMS.txt) before and after. It compiles and runs in fresh temporary directories, then requires the regenerated [evidence](evidence/checked.json) to match byte-for-byte. The maintainer-only `--record` option is not the replay command and refuses an existing evidence directory.

## Proof checks

- 96 proof modules: 88 unchanged parent modules plus 8 additions. The [parent manifest](ORIGINS.json) pins the hashes of all 88 and a normalized prior declaration index marking the whole parent chain inherited. The parent's additional Python grids are separate studies and are not counted as new experiments.
- [Index](INDEX.md): 583 inherited + 58 additional theorem/lemma statements = 641 in this chain. [Full explicit index](evidence/index.json) covers 1,101 named source declarations, not every generated auxiliary. Inspect [new types](evidence/types.log) and [axioms](evidence/axioms.log). 11 additions have no reported axiom dependencies. Only propext, Classical.choice and Quot.sound are allowed. Warnings are fatal. Modular build and a combined proof source recompiled with `--trust=0` must give matching dependency audits.
- [84 negative controls](Reject.lean), 70 inherited and 14 new. [Diagnostics](evidence/negative.log) must reject all the designated lines as false by decision, not by unrelated syntax errors. These controls are separate from the 8 injected worker faults.
- [Emit.lean](Emit.lean) emits 192 abstract and word-level edges. The worker never loads that table. [measure.py](measure.py) runs [machine.py](machine.py) with fresh probes and a continuous word. The driver compares acknowledgment bytes and actual OS-pipe writes, and checks the 4,096 small switch assignments. [seal.py](seal.py) reconstructs the [checked module](proof/Measured.lean) from [recordings](evidence/sessions.json) alone, not predicted values. The reconstructed module must be byte-identical to the one compiled. A mismatch rejects replay, not a request to overwrite the source.
- [Initial log](build.log). The enclosing publication includes two ZIP replays: macOS ARM64 and an offline Linux ARM64 VM running on the same machine, not a second laboratory. [Linux input digests](guest-inputs.json). The Linux guest uses its own kernel, Python and Lean. The theorem proof concerns abstract models and the fixed measured table. Source compilation, process testing and physical verification are distinct checks.

## Optional checks

With a clean extraction, the following rechecks the simulator only. It is not the Lean proof:

```sh
trial=$(mktemp -d)
cp evidence/wire.csv "$trial/"
python3 -B measure.py "$trial"
python3 -B seal.py "$trial"
cmp "$trial/Measured.lean" proof/Measured.lean
```

Open [Lab.html](Lab.html) next to [samples.js](samples.js) offline to step through the measured table. [check-viewer.cjs](check-viewer.cjs) compares the displayed dataset with all observed session cells, checks each state/input, demo traces, switching examples and horizontal overflow at 375 and 1090 px. Run `node check-viewer.cjs` with Playwright and Chromium available (CHROME may specify an executable). [Viewer record](viewer.log). The viewer is optional and is not the process being tested.

## Preservation

[Parent commit](https://github.com/effacermonexistence/rcc-lean/tree/95573a91013876c3562d598f4687c5c219ec5d5e/research/rcc-mutable-gate). No prior files need to be edited. Source code: MIT. Paper, synthetic data and documentation: CC BY 4.0 under the [repository notices](notices/REUSE.md). Ben Bae · Lua (AI collaborator) · Omar AGI. AI assistance includes formalization, implementation, testing and drafting.
