# RCC · Can a successor inherit a dangerous combination of rights?

**Ben Bae · Lua (AI collaborator) · Omar AGI** | Research supplement · 2026-12-31 UTC

An old job carries one prerequisite. A new delegate brings another. Neither can act alone. Can they bypass the authorized writer when the two coexist? A second question follows a legitimate send: **what stops a retired job at the receiving endpoint?**

[Download the complete five-study handoff](RCC-Sandbox-Handoff.zip?raw=true) · [Checksum](RCC-Sandbox-Handoff.zip.sha256) · [Reproduce](START.md) · [한국어 보고서](packages/RCC-Transitive-Envelope/REPORT.ko.md) · [Latest proofs](packages/RCC-Transitive-Envelope/INDEX.md)

## Start with the counterexamples

- **Rights.** Of 86,016 synthetic transitions, ignoring prior rights missed 6,012 cases in the modeled upper envelope. In 2,412, neither source tested separately was enough. [Construction](packages/RCC-Transitive-Envelope/proof/CarryScope.lean) · [Interactive HTML, download then open locally](packages/RCC-Transitive-Envelope/Sandbox.html?raw=true)
- **Exclusivity.** Merging mutually exclusive worlds can cause false alarms. [The exact subfamily condition](packages/RCC-Transitive-Envelope/proof/PolicyFrontier.lean#L154) preserves every future answer in the stated monotone language. This is not a token benchmark.
- **Destinations.** Matching a numeric payload can miss a changed recipient. [Typed routing](packages/RCC-Transitive-Envelope/proof/Router.lean) · [State and effect comparisons](packages/RCC-Transitive-Envelope/evidence/proof/summary.json)
- **Stop.** With work already sent, a sender stop at tick 3 did not suppress everything at the receiver. Adding an absolute receiver end at tick 5 suppressed the three tick-5 effects, but not the eight at tick 4. [Delivery theorem](packages/RCC-Transitive-Envelope/proof/AtReceiver.lean) · [Expiry and ownership](packages/RCC-Transitive-Envelope/proof/TerminalFence.lean)

## Research sequence

| Study | Read | Download | Publication replay |
|---|---|---|---|
| 01 · Physical trip model | [Report](packages/RCC-Trip-Sandbox/REPORT.ko.md) | [ZIP](archives/RCC-Trip-Sandbox.zip) | [Log](checks/RCC-Trip-Sandbox.txt) |
| 02 · Moving failures and recovery | [Report](packages/RCC-Trip-Continuity/REPORT.ko.md) | [ZIP](archives/RCC-Trip-Continuity.zip) | [Log](checks/RCC-Trip-Continuity.txt) |
| 03 · Endpoint correspondence | [Report](packages/RCC-Effect-Correspondence/REPORT.ko.md) | [ZIP](archives/RCC-Effect-Correspondence.zip) | [Log](checks/RCC-Effect-Correspondence.txt) |
| 04 · Two roles, one host | [Report](packages/RCC-Two-Host-Interlock/REPORT.ko.md) | [ZIP](archives/RCC-Two-Host-Interlock.zip) | [Log](checks/RCC-Two-Host-Interlock.txt) |
| 05 · Transitive authority | [Report](packages/RCC-Transitive-Envelope/README.md) | [ZIP](archives/RCC-Transitive-Envelope.zip) | [Log](checks/RCC-Transitive-Envelope.txt) |

The last proof closure has **471 named theorem statements, of which 74 are additions**, in 56 modules. The other studies overlap. The checks here are fresh default replays from the original ZIPs, not new field trials. [Original receipts](recorded/) · [Catalog](CATALOG.json) · [Inventory](PUBLICATION.sha256) · [Site obligations](packages/RCC-Transitive-Envelope/FIELD.md)

The studies are conditional mathematics and bounded lab fixtures, not certification of a deployed frontier model or hardware. A snapshot's own local wording records its creation context. The prior ten-study collection and its historical index remain available at the [previous pinned research tree](https://github.com/effacermonexistence/rcc-lean/tree/674c4d69e599e2081e91f0e8c3fbc9cdebe40bc5/research/rsi-release-gate). Earlier branches and tagged releases are separate. [Reuse](notices/REUSE.md)

## 한국어 안내

권한 이관과 조합, 수신기의 정지·재시작까지 다룬 후속 연구 5편이다. 최신 연구부터 보려면 [한국어 보고서](packages/RCC-Transitive-Envelope/REPORT.ko.md)를 열면 된다. 통합 ZIP에는 중첩된 원본 5개와 복원 도구가 있다. 이전 연구 자료는 위의 고정 링크로 연결했다.
