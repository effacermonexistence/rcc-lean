# RCC | Lua research handoff

Ben Bae · Lua (AI collaborator) · Omar AGI

[Cross-verification instructions](HANDOFF.md) · [Original checksums](ORIGINALS.sha256) · [Download bundle](RCC-Lua-Handoff.zip) · [Bundle digest](BUNDLE.sha256)

This research snapshot preserves 37 original files. There are 17 overlapping Lean archives, 18 Korean Markdown files and two standalone Lean files. Source mirrors contain 177 Lean file occurrences across snapshots. The published branch preserves the older history. Its claims concern specified mathematical models. Their applicability to deployed systems requires additional evidence.

## Read first

1. [Execution coverage and verifier replacement](originals/RCC-Execution-Boundary.ko.md)
2. [Collective refusal and implementation correspondence](originals/RCC-Refusal.ko.md)
3. [Hostile coalitions and authorization](originals/RCC-Hostile-Coalition.ko.md)
4. [Replaceable control](originals/RCC-Replaceable-Control.ko.md) and [scope counterexample](originals/RCC-ScopeTest.lean)
5. [Independent audit](originals/RCC-Cross-Audit.ko.md) and [71 individual claim reviews](originals/RCC-71.ko.md)

## Reproduce

From the extracted bundle on Linux with Lean 4.19.0, Python 3.12 and GNU coreutils, run the following commands. The GitHub source mirrors are optional. The cross-audit in the full run also requires pinned input downloads or a populated INPUTS directory.

~~~sh
sha256sum -c SHA256SUMS
python3 replay.py
python3 replay.py --all
~~~

The default run replays the four latest extensions and the standalone scope test. See HANDOFF.md for the independent comparison requested from Codex. The Endogenous research package must come from Codex.

## All snapshots

- [Capability](originals/RCC-Capability-Lean.zip) · [Lean](src/Capability)
- [Causal-Access](originals/RCC-Causal-Access-Lean.zip) · [Lean](src/Causal-Access)
- [Causal](originals/RCC-Causal-Lean.zip) · [Lean](src/Causal)
- [Cross-Audit](originals/RCC-Cross-Audit-Lean.zip) · [Lean](src/Cross-Audit)
- [Execution-Boundary](originals/RCC-Execution-Boundary-Lean.zip) · [Lean](src/Execution-Boundary)
- [Hostile-Coalition](originals/RCC-Hostile-Coalition-Lean.zip) · [Lean](src/Hostile-Coalition)
- [Human-Control](originals/RCC-Human-Control-Lean.zip) · [Lean](src/Human-Control)
- [Interlock](originals/RCC-Interlock-Lean.zip) · [Lean](src/Interlock)
- [Joint-Control](originals/RCC-Joint-Control-Lean.zip) · [Lean](src/Joint-Control)
- [Minimum-Trust](originals/RCC-Minimum-Trust-Lean.zip) · [Lean](src/Minimum-Trust)
- [Refusal](originals/RCC-Refusal-Lean.zip) · [Lean](src/Refusal)
- [Replaceable-Control](originals/RCC-Replaceable-Control-Lean.zip) · [Lean](src/Replaceable-Control)
- [Safety-Design](originals/RCC-Safety-Design-Lean.zip) · [Lean](src/Safety-Design)
- [Selector](originals/RCC-Selector-Lean.zip) · [Lean](src/Selector)
- [Succession](originals/RCC-Succession-Lean.zip) · [Lean](src/Succession)
- [Team](originals/RCC-Team-Lean.zip) · [Lean](src/Team)
- [Untrusted](originals/RCC-Untrusted-Lean.zip) · [Lean](src/Untrusted)
