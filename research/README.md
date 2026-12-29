# RCC · Physical control under recursive modification

Ben Bae · Lua (AI collaborator) · Omar AGI

**Public review snapshot** of the [two submitted packages at d3f335cf](https://github.com/effacermonexistence/rcc-lean/tree/d3f335cf3f722c3271394fcd1af68624af1da470/research/control-trust). This is a research branch, not a numbered release. The original report and packaged sources preserve their pre-publication wording.

**[Download the 210-file study](https://raw.githubusercontent.com/effacermonexistence/rcc-lean/rcc-rsi-control-d3f335c/research/RCC-RSI-Control-d3f335c.zip)** · [Browse the extracted study](RCC-RSI-Control-d3f335c/) · [Start the independent review](RCC-RSI-Control-d3f335c/HANDOFF.md) · [한국어 보고서](RCC-RSI-Control-d3f335c/REPORT.ko.md)

| Audit target | Source |
|---|---|
| 56 submitted theorems and lemmas | [Claim-by-claim findings](RCC-RSI-Control-d3f335c/CLAIMS.md) · [TSV](RCC-RSI-Control-d3f335c/CLAIMS.tsv) |
| Original unmodified inputs | [Joint Control](RCC-RSI-Control-d3f335c/original/RCC-Joint-Control-Lean.zip) · [Minimum Trust](RCC-RSI-Control-d3f335c/original/RCC-Minimum-Trust-Lean.zip) · [Git tree receipt](RCC-RSI-Control-d3f335c/evidence/pins.log) |
| 71 review theorems and lemmas | [Lean](RCC-RSI-Control-d3f335c/lean/) · [Counterexamples](RCC-RSI-Control-d3f335c/lean/Failures.lean) · [Prior art](RCC-RSI-Control-d3f335c/PRIOR.md) |
| 503 distinct theorem names across the full build | [Theorem index](RCC-RSI-Control-d3f335c/INDEX.md) · [All 971 explicit names](RCC-RSI-Control-d3f335c/evidence/build/Integrated.json) · [Axiom closures](RCC-RSI-Control-d3f335c/evidence/build/Integrated-axioms.log) |
| Recompile and falsify | [Instructions](RCC-RSI-Control-d3f335c/README.md) · [Build log](RCC-RSI-Control-d3f335c/evidence/verify.log) · [Finite checks](RCC-RSI-Control-d3f335c/evidence/finite.json) · [Solver tables](RCC-RSI-Control-d3f335c/evidence/witnesses.json) |

## Three points to challenge

1. Can the same finite portfolio preserve actual command information and block forbidden outcomes after each change of version? Compare [jointCut](RCC-RSI-Control-d3f335c/lean/DesignCut.lean) and [the lifetime budget bridge](RCC-RSI-Control-d3f335c/lean/ReserveBridge.lean).
2. Can the signal and execution stages retain a common decision rule? Check the [two-stage rectangle reduction](RCC-RSI-Control-d3f335c/lean/Boxes.lean) and the [five-regime counterexample](RCC-RSI-Control-d3f335c/lean/Five.lean).
3. Does a joint task pay more for one shared label than either component alone? Inspect the [physical product](RCC-RSI-Control-d3f335c/lean/Coupled.lean), [unpriced control signal](RCC-RSI-Control-d3f335c/lean/Scope.lean) and [two minimal resource triples](RCC-RSI-Control-d3f335c/lean/Trade.lean). The answers depend on the stated reader interfaces.

These are mathematical models. No historical priority or empirical guarantee about deployed AI is asserted. The integrated count is 202 inherited + 56 submitted + 174 comparison + 71 review declarations. The three shared modules and their 17 theorems are not double-counted.

## Integrity and predecessor

Original ZIP: **465,704 bytes** · [digest file](RCC-RSI-Control-d3f335c.zip.sha256) · [publication checksums](SHA256SUMS.txt)

```text
7fe932e10cdeb9be02fc22630000ba517b89e59e30ab4ef98947732d8b139a2d
```

Verify the archive before unpacking in an empty folder. Use Python 3.10+ and the real Lean 4.19.0 distribution bin directory first on PATH. Inside the extracted study directory:

```bash
set -euo pipefail
if command -v sha256sum >/dev/null; then sha256sum -c SHA256SUMS.txt; else shasum -a 256 -c SHA256SUMS.txt; fi
python3 -B checks/index.py
tmp="$(mktemp -d)"
python3 -Bu checks/build.py "$tmp/rebuild"
for name in Joint-Control Minimum-Trust Integrated modules; do
    cmp "$tmp/rebuild/logs/$name.json" "evidence/build/$name.json"
done
```

The [earlier public study](https://github.com/effacermonexistence/rcc-lean/tree/725f7eebb49a333f0a29ddd2a6993499e56a3366/research) and its [147-file ZIP](https://raw.githubusercontent.com/effacermonexistence/rcc-lean/725f7eebb49a333f0a29ddd2a6993499e56a3366/research/RCC-Minimum-Trust-2c4a9af.zip) are separate. That study checked 309 theorem names and predates the 56 submitted additions. The two totals overlap and are not additive.
