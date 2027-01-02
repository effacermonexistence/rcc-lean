# Reproduce RCC · Causal Ceiling

[English](README.md) · [한국어](REPORT.ko.md) · [Sandbox](LAB.md) · [Limits](LIMITS.md)

Use a clean directory containing the ZIP and its adjoining checksum. Inspect the code first. Tools: [Lean 4.19.0](lean-toolchain) and Python 3.12.16 on PATH, on a Unix-like host supporting nonblocking pipes, descriptor inheritance, threads and temporary directories. The primary tests use Lean Std and the Python standard library only. No network, credentials, elevated privileges, external machine control, model weights or cloud services are used by the replay.

```sh
shasum -a 256 -c RCC-Causal-Ceiling.zip.sha256
unzip -q RCC-Causal-Ceiling.zip
cd RCC-Causal-Ceiling
LEAN_NUM_THREADS=2 python3 -Bu verify.py
LEAN_NUM_THREADS=2 python3 -Bu chain.py
```

On Linux use sha256sum if preferred. Do not place extra files inside the extraction. The tests run short-lived child processes, consuming disposable claim records in temporary directories. They do not operate any real actuator. Do not use the maintainer flag `--record` for replay.

## Audit scopes

1. [verify.py](verify.py) checks [the inventory](SHA256SUMS.txt) twice, compiles each module afresh with warnings as errors, and demands identical dependency records from the imported chain and an independent concatenation checked with `--trust=0`. **25 modules, 219 statements: 101 inherited support statements and 118 additions.** The audit includes 384 explicitly named declarations, not all generated projections. 18 added statements have no reported axioms. Only propext, Classical.choice and Quot.sound are allowed. [Types](evidence/types.log) · [dependencies](evidence/axioms.log) · [module index](evidence/index.json). The [34 negative controls](Reject.lean), 18 inherited and 16 new, must fail by kernel decision at their assigned lines. [Observed rejection log](evidence/negative.log).
2. [Emit.lean](Emit.lean) emits [the actual rule table and level vectors](evidence/rules.csv). [synthesis.py](synthesis.py) checks the recurrence, exact witnesses and small enumerations. [sandbox.py](sandbox.py) runs an [independent child](issuer.py) and the retained contact workers. [seal.py](seal.py) regenerates [TrialCost.lean](proof/TrialCost.lean) from observed streams and status records. It must match the compiled version byte-for-byte. Every evidence file must match. The tests are not a proof of Python, filesystem or kernel reliability. [Build record](build.log).
3. [chain.py](chain.py) separately compiles [FullChain.lean](FullChain.lean) under `--trust=0`. It contains 116 prior modules plus 12 additions. **799 + 118 = 917** theorem/lemma commands. The 101 supporting statements in the modular check are already in the parent. Do not add 219 to 799. All [1,597 source declaration reports](chain-axioms.log) must match; [integrated index](INDEX.md) · [full compilation receipt](chain-build.log). This does not rerun earlier unrelated numerical experiments.
4. The [parent revision](https://github.com/effacermonexistence/rcc-lean/tree/382de4af073899e0b95701d5c82bfc73eaad0639/research/rcc-untrusted-execution) is pinned by [ORIGINS.json](ORIGINS.json). All 13 local support modules, pipes.py and contact.py are byte preserved. Pass the extracted parent package directory as the only argument to chain.py to additionally reconstruct and compare the integrated source. The enclosing publication records ZIP replays on macOS ARM64 and an offline Linux ARM64 guest on the same host. [Guest inputs](guest-inputs.json). This is not a second independent hardware laboratory.
5. The optional [viewer](Lab.html) uses [stored data](replay.js) only. Open after extraction. With Playwright and Chromium installed run `node check-viewer.cjs` (CHROME optionally specifies the executable). [Test source](check-viewer.cjs) · [375 and 1090 px receipt](viewer.log).

[Notices and reuse](notices/REUSE.md) · Ben Bae · Lua (AI collaborator) · Omar AGI. Code under MIT; documentation and original synthetic data under CC BY 4.0 as described there. AI assistance includes formalization, implementation, test design and drafting.
