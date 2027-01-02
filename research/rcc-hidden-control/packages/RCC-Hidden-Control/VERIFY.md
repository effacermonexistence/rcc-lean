# Reproduce the checks

Use the ZIP and adjoining checksum from the same commit, an empty extraction directory, [Lean 4.19.0](lean-toolchain) and CPython 3.12.16 on PATH. Unix pipes and subprocess descriptor passing are required. Source uses Lean Std and the Python standard library. No API key, live hardware, model or network access is needed after fetching the package and installing tools. Run without elevated privileges.

```sh
shasum -a 256 -c RCC-Hidden-Control.zip.sha256
unzip -q RCC-Hidden-Control.zip
cd RCC-Hidden-Control
LEAN_NUM_THREADS=2 python3 -Bu verify.py
LEAN_NUM_THREADS=2 python3 -Bu chain.py
```

On Linux `sha256sum -c` also works. Keep logs outside the extraction. [verify.py](verify.py) checks [the inventory](SHA256SUMS.txt) twice, builds in a fresh temporary directory, reruns the worker and inverse studies, and compares all evidence bytes. Do not use the maintainer option `--record` for replay.

## Distinct audit scopes

- **Fast modular check.** 17 Lean proof files: 8 support files with 51 retained statements, 9 new files with 65 statements. 116 total, 238 named declarations. [Lean types](evidence/types.log) · [dependencies](evidence/axioms.log) · [machine index](evidence/index.json). Compiled with warnings as errors; imported and concatenated source under `--trust=0` must yield identical dependency reports. Standard allowlist: propext, Classical.choice and Quot.sound. No nonstandard axiom accepted. [Sixteen negative statements](Reject.lean) must each be rejected as false at the intended line, not for unrelated failures. [Diagnostics](evidence/negative.log) · [run](build.log).
- **Full chain.** [FullChain.lean](FullChain.lean) contains the parent 96 proof modules and these 9 additions in dependency order with only Std imported. [chain.py](chain.py) rechecks 706 theorem/lemma commands with `--trust=0`, matching [1,230 named dependency reports](chain-axioms.log) exactly. The 51 support statements are already among the original 641. Do not add 116 to 641. [Full build record](chain-build.log) · [Proof index](INDEX.md). Earlier Python experiments are not counted as new runs.
- **Source lineage.** [Parent publication](https://github.com/effacermonexistence/rcc-lean/tree/e657309e20625da021afa71a924482adce700007/research/rcc-boundary-succession) · [manifest](ORIGINS.json). The fast path takes only the least-number theorem from Renewal, reroutes the imports of Mandate and WireIso to omit unrelated dependencies, and reuses Recharter, Allowance, LateStop, AuthorityB and Measured unchanged. The full-chain source restores the complete parent, not the sliced copies. Passing the extracted parent package directory as the single argument to chain.py additionally reconstructs and compares the concatenation. [original.py](original.py) and [Emit.lean](Emit.lean) are unchanged from the parent machine.py and Emit.lean; [parent_test.py](parent_test.py) is a shortened test helper, not the original full driver.
- **Worker binding.** [audit.py](audit.py) runs [the gate](valve.py) and the child. [seal.py](seal.py) recovers [ValveRecord.lean](proof/ValveRecord.lean) from the actual serialized worker recording alone and must reproduce the file compiled above. [inverse.py](inverse.py) derives the game and diagnostic grids and runs the four probes on each of twelve restored configurations. These scripts are not themselves kernel verified. Inspect [the raw tape](evidence/worker.json), [the human-readable summary](evidence/lab.json), [faults](evidence/faults.json) and [checks](LAB.md).
- **Offline UI.** Open [Lab.html](Lab.html) with [samples.js](samples.js) beside it. It replays observed results and one explanatory sensor example. [Optional test](check-viewer.cjs): `node check-viewer.cjs` with Playwright/Chromium available, CHROME optionally specifying the executable. [Recorded UI results](viewer.log). Not a dependency of proof replay.
- The containing GitHub folder records macOS ARM64 and an offline Linux ARM64 guest on the same host. [Linux component digests](guest-inputs.json). A second operating system is not an independent laboratory. Preserve the scope distinction between the full chain and modular worker replays.

[Source notices](notices/REUSE.md): MIT for code, CC BY 4.0 for documentation under the repository terms. Ben Bae · Lua (AI collaborator) · Omar AGI. AI assistance includes the formalization, code, experiments and exposition.
