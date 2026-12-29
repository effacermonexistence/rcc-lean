# RCC · Minimum trust for effective intervention

**Public research snapshot** · Ben Bae · Lua (AI collaborator) · Omar AGI

[Download the original ZIP](https://raw.githubusercontent.com/effacermonexistence/rcc-lean/rcc-minimum-trust-2c4a9af/research/RCC-Minimum-Trust-2c4a9af.zip) · [Browse all 147 files](RCC-Minimum-Trust-2c4a9af/) · [한국어 보고서](RCC-Minimum-Trust-2c4a9af/REPORT.ko.md) · [Paper](RCC-Minimum-Trust-2c4a9af/Paper.pdf) · [Reproduce](RCC-Minimum-Trust-2c4a9af/README.md)

**Scope:** this is the unchanged review of the [safety design at 2c4a9aff](https://github.com/effacermonexistence/rcc-lean/tree/2c4a9affe6d3a5ae35289239a1b33fde75b56a94/safety-design). The historical descriptions of local review status in the files have been preserved. This publication is not a new numbered release. The [later control-trust additions at d3f335cf](https://github.com/effacermonexistence/rcc-lean/tree/d3f335cf3f722c3271394fcd1af68624af1da470/research/control-trust) are **not** part of the 147-file archive or its 309-theorem count.

## Independent audit entry points

- [Original handoff](RCC-Minimum-Trust-2c4a9af/original/) · [Comparison modules](RCC-Minimum-Trust-2c4a9af/reference/) · [Review proofs and countermodels](RCC-Minimum-Trust-2c4a9af/lean/)
- [Assumption audit](RCC-Minimum-Trust-2c4a9af/AUDIT.md) · [Originality analysis](RCC-Minimum-Trust-2c4a9af/ORIGINALITY.md) · [Theorem index](RCC-Minimum-Trust-2c4a9af/INDEX.md)
- [All signatures](RCC-Minimum-Trust-2c4a9af/evidence/proofs/Statements.log) · [Axiom dependencies](RCC-Minimum-Trust-2c4a9af/evidence/proofs/Everything.log) · [Build log](RCC-Minimum-Trust-2c4a9af/evidence/build.log) · [Negative controls](RCC-Minimum-Trust-2c4a9af/evidence/proofs/Negative.lean)
- [Publication checksums](SHA256SUMS.txt) · [Unchanged internal manifest](RCC-Minimum-Trust-2c4a9af/SHA256SUMS.txt)

ZIP length: **358,985 bytes**. SHA-256:

```text
6c13142221a3905b88e383a6ffe966d3dac2a7ad3bd00ce5ce03dc3801c75c45
```

From the extracted directory containing the original README, with Python 3.10+ and the Lean 4.19.0 distribution bin directory first on PATH:

```bash
set -euo pipefail
if command -v sha256sum >/dev/null; then sha256sum -c SHA256SUMS.txt; else shasum -a 256 -c SHA256SUMS.txt; fi
python3 -B checks/receipt.py
tmp="$(mktemp -d)"
python3 -Bu checks/verify.py "$tmp/replay"
cmp "$tmp/replay/logs/INDEX.json" evidence/proofs/INDEX.json
cmp "$tmp/replay/logs/modules.json" evidence/proofs/modules.json
```

The packaged negative-control file must fail in the expected way. Use the driver rather than compiling every file indiscriminately.
