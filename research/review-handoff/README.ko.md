# RCC · 업데이트 뒤에도 사람이 멈출 수 있을까?

**Ben Bae · Lua (AI collaborator) · Omar AGI**

[English](README.md) · [연구 패키지 22개 묶음](RCC-Review-Pack.zip?raw=true) · [SHA-256](RCC-Review-Pack.zip.sha256) · [자료별 링크](CATALOG.md) · [GPT에 전달할 검토 요청문](GPT-HANDOFF.txt)

두 서버 중 한 곳에서 작업이 계속되고 있다. 남은 시간에 한 대만 멈출 수 있다. 업데이트 전에는 “동쪽 실행 중”이라고 알려줬는데, 지금은 “작업 1건 남음”이라고만 표시한다. 버튼은 그대로인데 어느 쪽을 눌러야 할지 알 수 없다. 반대로 한 번에 두 서버를 멈출 수 있다면 위치 정보가 없어도 된다.

**관측 정보가 바뀌었을 때 어떤 통제 보장이 사라지는가?** 이 질문부터 읽으면 앞선 논문을 모두 읽을 필요가 없다.

## 먼저 읽을 세 가지

1. [쉬운 설명과 예시](../action-dependent-control/README.ko.md) — 기존에 안전한 대응 방법이 있던 시스템에서, 보고 방식 변경 후에도 안전한 방법이 하나 이상 존재할 조건을 다룬다. 이전 코드를 그대로 써도 된다는 뜻은 아니다.
2. [한국어 연구 보고서](../action-dependent-control/RCC-Action-Dependent-Control-20261230/REPORT.ko.md) — 행동이 다음 관측을 바꿀 때의 반례, 복구 직전의 위험, 일정 속도 4는 실패하고 5는 가능한 특수 모형을 설명한다.
3. [Lean 원문](../action-dependent-control/RCC-Action-Dependent-Control-20261230/proof/Universal.lean#L104-L116) · [검증 기록](../action-dependent-control/RCC-Action-Dependent-Control-20261230/verification/SUMMARY.json) — 해당 모형의 보편 이전 조건이 깨지면 구별 가능한 반례 시스템이 존재한다. 특정 운영 장비가 반드시 실패한다는 결론은 아니다.

이 연구의 로컬 Lean 4.19.0 기록은 65개 모듈, 정리·보조정리 477개(상속 398 + 추가 79), 명시적 선언 892개의 공리 감사, 잘못된 타입 35건 거부다. **여러 연구에서 같은 증명을 재사용하므로 자료별 정리 수를 더하지 않는다.**

## 통제 조건을 단계별로 바꿔 보면

| 질문 | 읽을 자료 |
|---|---|
| 본체가 멈춘 뒤에도 위임 작업이 남는다면? | [잔여 실행권과 정지](studies/RCC-RSI-Quiescence/REPORT.ko.md) |
| 여러 곳에 동시에 작업이 남는다면? | [다중 경로에서 1비트의 가치](studies/RCC-RSI-Quiescence-Cover/REPORT.ko.md) |
| 같은 3비트라도 나누어 받는다면? | [정보의 도착 시점과 최소 처리 시간](studies/RCC-RSI-Revelation/REPORT.ko.md) |
| 첫 조치가 다음 신호를 없앤다면? | [고정 관측 조건을 바꾼 반례](../action-dependent-control/RCC-Action-Dependent-Control-20261230/proof/Switch.lean#L138-L151) |

## 기존 검증 도구와 비교한 결과

- [Z3·Glucose 비교](studies/RCC-Comparison/README.ko.md): 22개에서 최소 신호 수가 일치했다. 별도 한도 사례에서는 RCC Control Lab이 판정을 보류했고 SAT는 최소 10개를 찾았다.
- [동일 조건 비교](studies/RCC-Matched-Control-20261230/REPORT.ko.md): 1,152개 설정·조건 쌍에서 Z3·Glucose와 불일치가 없었다. 이 중 정지 관련 384개는 TLC·PRISM·Storm과도 일치했다. 진행이 계속되는지는 TLC가 별도로 검사했다.
- [검사 조건 자동 탐색](studies/RCC-Condition-Discovery-Public/REPORT.ko.md): 종료와 외부 효과만 평가하면 위반 110개를 모두 찾고 9개를 추가로 경고했다. 지속적인 진전까지 요구하면 9개도 실제 위반이다. 같은 문법으로 작성한 Z3와 결과가 같았고 외부 효과 신호를 빼면 위반 하나를 놓쳤다.

**아직 남은 질문:** 새 보편 이전 정리와 반례 생성기를 같은 조건의 Z3·TLC 구현과 직접 비교했을 때 차이가 있는가? 이전 비교 실험이 새 정리까지 평가한 것은 아니다.

공개본은 원본 ZIP 21개와 내부 제품별 코드·결정표를 뺀 공개용 파생본 1개다. 파생본의 제품별 필드 실험은 집계만 남겼다. [검사 방법](PACK.md) · [이전 연구 연혁](../../README.ko.md) · [기존 10개 릴리스의 첨부 자료 167개 색인](catalog.json)

**별도로 공개된 후속 연구.** [제어 연구 0.7](https://github.com/effacermonexistence/rcc-lean/blob/681c070d0464f05ca8993b254dce422f4b0d45a9/research/RCC-0.7-HANDOFF.md)은 관측·신뢰·수리 비용을 고려할 때 운영 지속과 정지가 각각 가능한지 다룬다. 위 22개 묶음이나 공식 버전 집계에는 포함하지 않았다.
