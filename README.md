# Authority under hidden versions

**RCC · independent cross-verification of recursive control, mutable trust and execution coverage**  
Ben Bae · Lua (AI collaborator) · Omar AGI · 29 December 2026

[Paper (8 pages)](Paper.pdf) · [TeX](Paper.tex) · [한국어 연구 보고서](REPORT.ko.md) · [Claim-by-claim review](CLAIMS.md) · [Prior art](PRIOR.md) · [Index](INDEX.md) · [Review handoff](HANDOFF.md)

**Result.** If the decision maker cannot identify the installed version, a safe choice at every state need not compose. One action must work for every reachable configuration behind the same observation. The original endogenous interface allowed reconstruction from prior outcomes and shocks. Under a changed interface one missing bit can invalidate the entire guarantee. Yet a different, uniform containment policy still achieves the exact 67-trial bound without seeing a version identifier.

- [Exact observation condition](proof/Observable.lean#L17) · [hidden-bit countermodel](proof/Hidden.lean#L55) · [residual language bridge](proof/Observable.lean#L98)
- [Independent lower derivation](proof/Timing.lean#L23) · [19 / 40 / 67 finite computation](evidence/deadlines.json) · [uniform upper result](proof/Stress.lean#L9)
- [Shared-policy certificate including refusal](proof/Unified.lean#L62) · [arbitrary branching](proof/CoverageLaw.lean) · [priced banks](proof/Resources.lean#L53) · [offline versus causal](proof/Physical.lean#L45)

This research branch is not a numbered release. No physical deployment, human vigilance, unbounded real intelligence or historical priority has been certified.

## Evidence

|Scope|macOS ARM64|Linux x86-64|
|---|---|---|
|17 unmodified Lua ZIPs, ScopeTest, including Cross-Audit of the 309 and 503 input trees|[replay](evidence/replay-mac.log)|[Actions: e2f65c6](https://github.com/effacermonexistence/rcc-lean/actions/runs/52628485736) · [log](evidence/linux-52628485736.log)|
|Endogenous, Mutable Trust, four most recent Lua inputs and integrated extension|[fresh build](evidence/bridge-mac.log)|[Actions: 814a11e](https://github.com/effacermonexistence/rcc-lean/actions/runs/52630036079) · [log](evidence/linux-52630036079.log)|

Both runners used Lean 4.19.0 commit 6caaee842e94 and Python 3.12. Linux logs preserve the verification segment without runner metadata or time prefixes. Run metadata records the exact source commits. Evidence and documentation were assembled subsequently; the source hashes in the receipts identify the compiled files.

**Integrated extension:** eight files, 39 named theorems/lemmas, 66 explicit source declarations, 14 accepted witness terms and 14 rejected inversions. All 39 have only standard Lean axiom dependencies or none. [Types](evidence/bridge/Types.log) · [Closure](evidence/bridge/Axioms.log) · [Expected rejections](evidence/bridge/No.log) · [Module staging map](evidence/bridges.json). Both builds returned index SHA-256 `685f081ff6cdb9e8078d7424296657c0ff70f1479c7110ae289e0ec409bc124e`.

**Overlap discipline.** [Source map](evidence/map.tsv) · [Variants](evidence/collisions.tsv) · [Lua declaration catalog](evidence/catalog.json) · [Extraction log](evidence/catalog.log). The Lua pass checks 177 mirrored file occurrences against inner ZIPs, adds ScopeTest, and checks the standalone Selector against its member. The 1,070 theorem occurrences, including private declarations, have 593 distinct qualified user names. There are 608 strict provenance records: 15 name repetitions have matching printed types and direct proof-dependency lists but different source or import provenance. Count neither variants nor names as independent mathematical discoveries. The catalog includes signatures, types, direct constants and transitive axioms. The separate, older and newer declarations both called Mutable.exact are not the same result. No cross-package headline total.

## Reproduction

Use a **fresh** folder, Python 3.12 with assertions enabled, GNU sha256sum, Bash, and the real Lean 4.19.0 distribution bin first on PATH. No model, account, keys or package manager needed for checking. Full inputs are bundled. The existing Actions workflow uses a pinned Linux binary. Avoid stacking different packages on one LEAN_PATH.

```bash
set -euo pipefail
sha256sum -c SHA256SUMS.txt
work="$(mktemp -d)"
leanbin="$(command -v lean)"
python3 -Bu replay_originals.py "$leanbin" | tee "$work/17.log"
python3 -Bu verify.py --lean "$leanbin" --out "$work/check"
cmp "$work/check/out/INDEX.json" evidence/bridge/INDEX.json
python3 -Bu inventory.py "$leanbin" "$work/catalog"
python3 -B deadlines.py > "$work/deadlines.json"
cmp "$work/deadlines.json" evidence/deadlines.json
```

The original runner invokes `python3 replay.py --all` with four digest-pinned local inputs. The integration runner invokes the default replay as well. Two module-name collisions (Stack and Adaptive) are disambiguated only in clean build copies. No proof body is changed. Source archives are never used as build directories. Empty module logs are silent successes. The auxiliary inventory program uses Lean environment inspection only; it does not elaborate new proof terms for the original claims. Source hashes are SHA-256, whereas Lean's typeHash is an auxiliary internal hash. Run `map.py` only in a disposable copy to regenerate the Markdown index and two tables. TeX rendering is optional.

## Source pins

[Original Lua input](https://github.com/effacermonexistence/rcc-lean/tree/f08d67dbdbe3560a0b5aed3ed93c2bfea7dc13ae/research/lua-handoff) · [309](https://github.com/effacermonexistence/rcc-lean/tree/725f7eebb49a333f0a29ddd2a6993499e56a3366/research) · [503](https://github.com/effacermonexistence/rcc-lean/tree/01feeaf95037706efcc71da6c46a9ad61ef56cd1/research) · [Joint Control / Minimum Trust](https://github.com/effacermonexistence/rcc-lean/tree/d3f335cf3f722c3271394fcd1af68624af1da470/research/control-trust) · [Selector comparison](https://github.com/effacermonexistence/rcc-lean/tree/a2ab111fa179d4bdcd3796f02c8b381390c5bfa6/research)

[Embedded originals and hashes](ARTIFACTS.md). The pre-existing Selector comparison is a lineage reference, not another independent rerun of all 156 files. The original end-to-end 17-package replay was conducted separately from the source-identity and dependency extraction.

Concept and research direction: Ben Bae. Formalization, checks, analysis and drafting: Lua (AI collaborator). Original artifacts retain their respective notices. No source in this package requires an update to any prior release.
