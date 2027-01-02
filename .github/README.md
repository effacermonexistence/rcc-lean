# RCC · Recursive Collapse Constraint

**What can an observer inside a system know, and what can it still control?**

Imagine a payment request with no receipt. It may have failed, or succeeded without leaving a record. If exactly one charge is required and retries can charge twice, those cases call for opposite decisions. If every available observation is the same, no decision rule can reliably tell the two cases apart. The next question is whether **one action works in both**.

[The original theorem](../audit/original/RCCBoundary.lean#L22) · [The recovery problem](https://github.com/effacermonexistence/rcc-lean/blob/5e2bc3043fff1dd80fbc861379d05e43313260cc/research/rcc-commit-recovery/README.md) · [Control synthesis](https://github.com/effacermonexistence/rcc-lean/blob/6b03c5cf989c8ad3b194583a16835dc1dfc43c2a/research/rcc-control-synthesis/README.md)

**[Research guide](../research/README.md)　·　[한국어 연구 지도](../research/README.ko.md)　·　[Archive downloads](../research/guide/ARCHIVES.md)**

## Choose a question

| I want to know… | Start here |
|---|---|
| What does incomplete observation actually rule out? | [Theory](../RCC.md) · [Counterexamples](../scope/COUNTERMODELS.md) |
| How fast can a system verify its own improvements? | [v1.8.0 paper](../paper/sustainable.pdf) · [Assumptions and tests](../sustainable/STATUS.md) |
| Can short tests replace a long one? | [Clock research](https://github.com/effacermonexistence/rcc-lean/blob/12d91a7edeb267ecfc27b0d54ae16f6bc3c9dc85/research/clock-handoff/README.md) · [Memory and resets](https://github.com/effacermonexistence/rcc-lean/blob/12d91a7edeb267ecfc27b0d54ae16f6bc3c9dc85/research/clock-handoff/RCC-Clock-Resolution/README.md) |
| Can the verifier change without losing the human veto? | [Mutable Gate](https://github.com/effacermonexistence/rcc-lean/blob/95573a91013876c3562d598f4687c5c219ec5d5e/research/rcc-mutable-gate/README.md) · [Counterexamples](https://github.com/effacermonexistence/rcc-lean/blob/95573a91013876c3562d598f4687c5c219ec5d5e/research/rcc-mutable-gate/packages/RCC-Mutable-Gate/TESTS.md) |
| Can stable updates become unstable in combination? | [Theory Atlas](https://github.com/effacermonexistence/rcc-lean/blob/3944432a6a984530d07928f164a381c1be5abfe6/research/rcc-theory-atlas/README.md) · [Switching criterion](https://github.com/effacermonexistence/rcc-lean/blob/3944432a6a984530d07928f164a381c1be5abfe6/research/rcc-theory-atlas/packages/RCC-Residence/README.md) |

## Verify or challenge a claim

The [numbered releases](https://github.com/effacermonexistence/rcc-lean/releases) and [supplementary studies](../research/README.md) have separate builds. Follow the instructions for the result you are reading. For the v1.8.0 release, start with [reproduction](../REPRODUCE.md), [theorem index](../sustainable/INDEX.md) or [falsification](../FALSIFY.md).

A proof establishes an implication under its stated assumptions. A physical system must still meet those assumptions. The guide separates formal results, finite checks and [related cosmology diagnostics](https://github.com/effacermonexistence/orthogonal-projection-term-benchmarks/tree/57c8bef70e4cdb7ce33ea865dda852c17001925e).

**Original overview:** [English](../README.md) · [한국어](../README.ko.md) · [简体中文](../README.zh-CN.md) · [日本語](../README.ja.md) · [Français](../README.fr.md)

Ben Bae · Lua (AI collaborator) · Omar AGI　|　[Citation](../CITATION.cff) · [Reuse](../REUSE.md) · [History](../research/guide/HISTORY.md)
