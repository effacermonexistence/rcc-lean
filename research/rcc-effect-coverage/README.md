# RCC · What did the tool actually do?

**Ben Bae · Lua (AI collaborator) · Omar AGI** | Research supplement, 2026-12-31 UTC

A tool may satisfy every check on its declaration while producing an effect the declaration omits. What additional observation makes that omission detectable? These studies extend the [earlier handoff](../rcc-transitive-envelope/README.md). Each ZIP here is an intact, independently extractable research package. Totals overlap.

| Study | Read | Original | Replay |
|---|---|---|---|
| 06 · Open Extension | [English](packages/RCC-Open-Extension/README.md) · [한국어](packages/RCC-Open-Extension/REPORT.ko.md) | [105 files](archives/RCC-Open-Extension.zip?raw=true) | [513 statements](recorded/RCC-Open-Extension.replay.txt) |
| 07 · Effect Coverage | [English](packages/RCC-Effect-Coverage/README.md) · [한국어](packages/RCC-Effect-Coverage/REPORT.ko.md) | [164 files](archives/RCC-Effect-Coverage.zip?raw=true) | [586 statements](recorded/RCC-Effect-Coverage.replay.txt) |
| 08 · Transient Ledger | [English](packages/RCC-Transient-Ledger/README.md) · [한국어](packages/RCC-Transient-Ledger/REPORT.ko.md) | [116 files](archives/RCC-Transient-Ledger.zip?raw=true) | [640 statements](recorded/RCC-Transient-Ledger.replay.txt) |

## Latest result: two ways the accounting can fail

Two versions each meet a zero-shortfall bound from the empty starting state. Alternate them with a retained flag, and **n unbooked effects can occur in 2n steps**, ending where they started. A second example respects the cumulative budget yet spends an earlier credit after a local stop. See [countermodels](packages/RCC-Transient-Ledger/proof/TransientCases.lean), [joint reserve criterion](packages/RCC-Transient-Ledger/proof/Reserve.lean), [post-stop criterion](packages/RCC-Transient-Ledger/proof/CountTransfer.lean) and [the finite calculation](packages/RCC-Transient-Ledger/proof/Peak.lean).

The latest package contains the cumulative proof closure: **640 named statements** (586 retained + 54 additions) and 47 negative controls. The controlled writer experiment has seven scenarios. The directory ended empty in all seven, including one with 16 transient creations. Events between synchronization points are not certified. The accounting bound reduces to a special case of the classical energy objective; no priority claim is made.

## Where to start

1. [The original pair](packages/RCC-Open-Extension/proof/NovelSurface.lean) shares a single description. [The augmented check](packages/RCC-Effect-Coverage/proof/AuditGate.lean) distinguishes the pair when another source reveals the omitted outcome. Self-report alone still fails.
2. In one six-bit declaration, 13 whole-row probes suffice to detect excess and 21 to verify equality **under monotonicity and faithful observation**. The [nonmonotone example](packages/RCC-Effect-Coverage/proof/ToyLab.lean) defeats both reductions.
3. [Multiplicity](packages/RCC-Effect-Coverage/proof/Multiplicity.lean) separates occurrence from repetition. [Renewal](packages/RCC-Effect-Coverage/proof/Renewal.lean) applies count bounds at successive versions under explicit transfer, accounting and observation conditions.
4. For a visual replay, extract the Effect Coverage ZIP and open `Sandbox.html` offline. The synthetic Mac trials do not certify external hardware, arbitrary agents or universal RSI safety.

## Reproduction

From this directory, use Lean **4.19.0** and CPython 3.12:

~~~sh
shasum -a 256 -c PUBLICATION.sha256
(cd packages/RCC-Open-Extension && python3 -Bu verify.py)
(cd packages/RCC-Effect-Coverage && python3 -Bu verify.py)
(cd packages/RCC-Transient-Ledger && python3 -Bu verify.py)
# Optional separate macOS synthetic file experiment (non-root, xcrun clang and sandbox-exec)
(cd packages/RCC-Effect-Coverage && python3 -Bu verify.py --mac-lab)
(cd packages/RCC-Transient-Ledger && python3 -Bu verify.py --mac-lab)
~~~

[Archive catalog](CATALOG.json) · [File inventory](PUBLICATION.sha256) · [Cumulative proof index](packages/RCC-Transient-Ledger/INDEX.md) · [Verification scope](packages/RCC-Effect-Coverage/DATA.md) · [Notices](packages/RCC-Effect-Coverage/notices/REUSE.md)

The original texts, including their historical local status and licensing notices, are preserved. The replay logs are same-host observations; they are not independent Linux attestations.
