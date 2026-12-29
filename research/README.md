# RCC · Independent selector cross-verification

**Public audit snapshot, not a new RCC release.** This directory publishes the original `RCC-CrossVerification-1837.zip` and all 156 files extracted from it, without editing the audit. References to a private review or no publication inside those files describe the time of the original checks. The publication does not change their evidence or scope.

**[Download original ZIP](https://raw.githubusercontent.com/effacermonexistence/rcc-lean/rcc-cross-verification-1837/research/RCC-CrossVerification-1837.zip)** · [Browse sources](RCC-CrossVerification-1837/) · [한국어 보고서](RCC-CrossVerification-1837/REPORT.ko.md) · [English paper](RCC-CrossVerification-1837/Paper.pdf) · [Originality audit](RCC-CrossVerification-1837/ORIGINALITY.md) · [Reproduction instructions](RCC-CrossVerification-1837/REPRODUCE.md)

## Audit the same-budget selector first

| Audit question | Exact sources |
|---|---|
| Which selector preserves the feasible initial alphabet? | [Subtree selector](RCC-CrossVerification-1837/reference/earlier/lean/Selector.lean#L178) · [exact decoding](RCC-CrossVerification-1837/reference/earlier/lean/Decode.lean#L67) |
| What is the independent direct-address construction? | [Original Selector.lean](RCC-CrossVerification-1837/original/Selector.lean) · [original review](RCC-CrossVerification-1837/original/RCC-Independent-Audit.ko.md) |
| Where is the comparison proved? | [sameCost](RCC-CrossVerification-1837/lean/Separation.lean#L21) · [strict](RCC-CrossVerification-1837/lean/Separation.lean#L43) · [noFirstSlot](RCC-CrossVerification-1837/lean/Separation.lean#L66) · [seedFailure](RCC-CrossVerification-1837/lean/Separation.lean#L88) · [Lean log](RCC-CrossVerification-1837/evidence/lean419/Separation.log) |
| Where is the direct-address reserve argument checked? | [Reserve](RCC-CrossVerification-1837/lean/Reserve.lean) · [EndToEnd](RCC-CrossVerification-1837/lean/EndToEnd.lean) |
| Where are the weighted bound and its scope? | [RunBound](RCC-CrossVerification-1837/lean/RunBound.lean) · [Weighted](RCC-CrossVerification-1837/lean/Weighted.lean) · [Adversarial comparison](RCC-CrossVerification-1837/A-ATTACK.md) |

Here **K counts initial messages, not bits**. In the packaged separation example, K = 1 is feasible for another encoding, while the first direct-address block has zero slots. This is outside the direct-address theorem's reserve hypothesis. The example separates coverage, not correctness under that hypothesis. The same-budget result allows source lookahead; it is not a strict online result.

## Evidence and integrity

[Full index](RCC-CrossVerification-1837/evidence/INDEX.json) · [Audit receipt](RCC-CrossVerification-1837/evidence/RECEIPT.json) · [Lean 4.19.0](RCC-CrossVerification-1837/evidence/lean419/) · [Lean 4.37.1 grouped](RCC-CrossVerification-1837/evidence/lean437/) · [Original manifest](RCC-CrossVerification-1837/SHA256SUMS.txt) · [Publication manifest](SHA256SUMS.txt)

The index contains 200 distinct named items across two toolchains, including 41 original `Wire` theorems and 77 added `Cross` theorems and lemmas. Count each theorem name once. This is not a count of original mathematical discoveries. See the reproduction guide for library and toolchain boundaries.

Original ZIP: **6,354,409 bytes** · SHA-256 `e6fcf149ad9e4b1a9b8c8f2dff1310399207fd23da7d727aaaaa1a6accfb340b`.

For a checkout of this branch, run from **this research directory** (on Linux use `sha256sum -c` instead of `shasum -a 256 -c`):

```sh
set -eu
shasum -a 256 -c SHA256SUMS.txt
cd RCC-CrossVerification-1837
shasum -a 256 -c SHA256SUMS.txt
python3 -B checks/package_inventory.py
```

If downloading only the ZIP, verify its digest above, unzip in an empty directory, and start at the `cd` command. The inventory checks the saved evidence, not a new Lean build. To recompile follow [REPRODUCE.md](RCC-CrossVerification-1837/REPRODUCE.md).
