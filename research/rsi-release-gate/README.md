# RCC · Can a successor keep the same safety limits?

**Ben Bae · Lua (AI collaborator) · Omar AGI** · Research supplement, 2026-12-31 UTC

An empty queue at every inspection can hide effects between inspections. A safe one-report budget can permit two reports if a successor starts a new ledger. These are explicit counterexamples. The final study proves conditional bounds and tests an **inactive staging gate**. Physical operation remains **HOLD**.

**[One download: research handoff](RCC-RSI-Research-Handoff.zip?raw=true)** · [SHA-256](RCC-RSI-Research-Handoff.zip.sha256) · [How to reproduce](START.md) · [한국어 연구 보고서](packages/RCC-RSI-Release-Gate/REPORT.ko.md) · [Engineering review](packages/RCC-RSI-Release-Gate/FRONTIER_REVIEW.md)

## The shortest route through the evidence

1. **What fails?** [Empty buffer, late pulse](packages/RCC-RSI-Release-Gate/proof/Burst.lean#L23) and [reset budget](packages/RCC-RSI-Release-Gate/proof/Deployment.lean#L118).
2. **What can be proved?** [The exact threshold](packages/RCC-RSI-Release-Gate/proof/Burst.lean#L34) and [several generations on a shared ledger](packages/RCC-RSI-Release-Gate/proof/Deployment.lean#L79). Inspect the premises in PlantCase and Fleet. The latest build covers 474 named theorem declarations, **419 inherited + 55 additions**, 982 explicit declarations audited and 101 false statements rejected. [Index](packages/RCC-RSI-Release-Gate/INDEX.md) · [Strict replay](packages/RCC-RSI-Release-Gate/logs/STRICT.json)
3. **What actually ran?** [Latest ZIP](archives/RCC-RSI-Release-Gate.zip?raw=true) · [Release CLI](packages/RCC-RSI-Release-Gate/gate/rcc.py) · [Signed lab trial](packages/RCC-RSI-Release-Gate/evidence/gate/results.json) · [Four changes](packages/RCC-RSI-Release-Gate/evidence/gate/series.json) · [Mac replay](receipts/prepublication/RCC-RSI-Release-Gate.log). The workload is a recorded controller table, not model training or a benchmark of intelligence.
4. **What is missing?** [Field readiness](packages/RCC-RSI-Release-Gate/review/READINESS.json). Evidence about physical independence, complete mediation and continuous custody is not supplied by the compiler or by simulated signers.

## Ten research snapshots

| Study | Review question | Files | Original ZIP | Replay |
|---|---|---:|---|---|
| [RCC-Autonomy-Frontier](packages/RCC-Autonomy-Frontier/) | Audit of autonomous control and counterfactual reference choice | 173 | [ZIP](archives/RCC-Autonomy-Frontier.zip?raw=true) · [hash](archives/RCC-Autonomy-Frontier.zip.sha256) | [log](receipts/prepublication/RCC-Autonomy-Frontier.log) |
| [RCC-Reality-Frontier](packages/RCC-Reality-Frontier/) | Linking modeled guarantees to actions in a changing implementation | 200 | [ZIP](archives/RCC-Reality-Frontier.zip?raw=true) · [hash](archives/RCC-Reality-Frontier.zip.sha256) | [log](receipts/prepublication/RCC-Reality-Frontier.log) |
| [RCC-Authority-Hardware-Run](packages/RCC-Authority-Hardware-Run/) | Residual GPU copies after STOP; paired readbacks | 335 | [ZIP](archives/RCC-Authority-Hardware-Run.zip?raw=true) · [hash](archives/RCC-Authority-Hardware-Run.zip.sha256) | [log](receipts/prepublication/RCC-Authority-Hardware-Run.log) |
| [RCC-Independent-Guard](packages/RCC-Independent-Guard/) | Sampled digital interlock and delayed feedback | 177 | [ZIP](archives/RCC-Independent-Guard.zip?raw=true) · [hash](archives/RCC-Independent-Guard.zip.sha256) | [log](receipts/prepublication/RCC-Independent-Guard.log) |
| [RCC-Guard-Lean](packages/RCC-Guard-Lean/) | Deadline and authority-cut formalization | 43 | [ZIP](archives/RCC-Guard-Lean.zip?raw=true) · [hash](archives/RCC-Guard-Lean.zip.sha256) | [log](receipts/prepublication/RCC-Guard-Lean.log) |
| [RCC-Guard-Closure](packages/RCC-Guard-Closure/) | Changing failure domains and finite controller checks | 141 | [ZIP](archives/RCC-Guard-Closure.zip?raw=true) · [hash](archives/RCC-Guard-Closure.zip.sha256) | [log](receipts/prepublication/RCC-Guard-Closure.log) |
| [RCC-RSI-Effect-Invariant](packages/RCC-RSI-Effect-Invariant/) | Which external effects can a changing program cause? | 97 | [ZIP](archives/RCC-RSI-Effect-Invariant.zip?raw=true) · [hash](archives/RCC-RSI-Effect-Invariant.zip.sha256) | [log](receipts/prepublication/RCC-RSI-Effect-Invariant.log) |
| [RCC-Protected-Boundary](packages/RCC-Protected-Boundary/) | Separation across inherited authority and handover | 136 | [ZIP](archives/RCC-Protected-Boundary.zip?raw=true) · [hash](archives/RCC-Protected-Boundary.zip.sha256) | [log](receipts/prepublication/RCC-Protected-Boundary.log) |
| [RCC-Implementation-Fidelity](packages/RCC-Implementation-Fidelity/) | Actual writes versus reported approvals | 349 | [ZIP](archives/RCC-Implementation-Fidelity.zip?raw=true) · [hash](archives/RCC-Implementation-Fidelity.zip.sha256) | [log](receipts/prepublication/RCC-Implementation-Fidelity.log) |
| [RCC-RSI-Release-Gate](packages/RCC-RSI-Release-Gate/) | Shared budget across generations and immediate arrivals after cut | 307 | [ZIP](archives/RCC-RSI-Release-Gate.zip?raw=true) · [hash](archives/RCC-RSI-Release-Gate.zip.sha256) | [log](receipts/prepublication/RCC-RSI-Release-Gate.log) |

The table counts archive member paths, not distinct intellectual contributions. All ten ZIPs match their source digests and have expanded source mirrors here. The compact download includes them through nine byte-identical predecessor links plus two earlier public supplements (Clock Handoff and Unified). Run the materializer in [START.md](START.md) to recover the ten stand-alone ZIPs and source trees. The historical wording inside each original describes its creation context. Do not add theorem counts across overlapping builds.

[Machine-readable catalog](CATALOG.json) · [Prepublication checks and environment retry](receipts/prepublication/) · [Earlier public branches and tagged versions](HISTORY.md) · [Full inventory](PUBLICATION.sha256) · [Reuse](notices/REUSE.md)

## 한국어 안내

원본 연구 ZIP 10개와 압축 해제한 1,958개 파일을 보관했다. 최신 결과는 **전체 세대가 하나의 권한 한도를 공유**하고 **차단 직후 도착한 작업까지 통제**하는 조건을 다룬다. 장비에서 확인한 것은 제한된 CPU·GPU 시험이고, 실제 프론티어 모델과 외부 차단기의 안전 인증은 아니다. 기존 릴리스와 별개로 공개하는 연구 브랜치다.
