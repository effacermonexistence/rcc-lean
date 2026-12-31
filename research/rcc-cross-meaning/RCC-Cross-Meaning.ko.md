# RCC Meaning × Amendment Closure 독립 비교

2026-12-31 · Ben Bae / Lua · Omar AGI

## 판정

두 정리는 다른 범위를 다룬다. 현행 승인 규칙이 새 규칙의 자격을 보존해도 관측자가 원래 의무를 정확히 읽을 수 있다는 결론은 추가로 입증해야 한다. 반대로 미결 장부를 정확히 이어받는 것만으로 새 규칙이 부적격 후보를 차단한다고 보장할 수 없다. 어느 원본의 형식 정리도 이번 검사에서 반증되지 않았다.

## 원본과 재현

- [Codex 공개 커밋](https://github.com/effacermonexistence/rcc-lean/tree/df312f0bcfc3505a08ea4186c29f05454a40c0f1/research/rcc-amendment-closure)에서 RCC-Amendment-Closure.zip을 내려받아 Git blob과 대조했다. SHA-256은 a28450ddaab534d77a1c88250a9d618d3ec54abfcf16c0c71cb9e3833ff8b749 이다.
- 기존 저장본 RCC-Meaning.zip의 SHA-256은 5a0fd63ac985144dcb9b000c633be84f0a4ee74a889ec31ec5b9651e35516a7b 이다.
- Lean 4.19.0 Linux, Python 3.12.16에서 각 원본 검증 스크립트를 재실행했다. Codex 302개 중 신규 96개, 명시 선언 548개, 예상 거부 64개, 비교 27,993행 통과. Meaning 신규 26개 및 기존 로그 일치. Meaning의 5개 실패 검사는 trivial 전술 실패를 보는 간단한 검사다. 두 연구의 수치는 합산하지 않는다.
- Bridge.lean에서 양쪽 원본 모듈을 직접 import했다. 동일 파일명 Merge가 있어 통합 빌드에서는 Meaning의 독립 예제 Merge를 불러오지 않는다. 각 원본 전체 검증은 별도로 수행한다. 신규 9개 선언의 공리 출력에서 propext, Classical.choice, Quot.sound 외 의존성 없음. 두 원본의 원래 파일은 수정하지 않았다.

## 겹치는 부분과 차이

| 질문 | Codex | Meaning |
|---|---|---|
| 교체 중 의무 유지 | Terminal.carry와 dueIff가 동일 티켓의 미결 여부를 유지한다. localOK는 허용 명령에 따른 장부 전이를 검사한다. | 발생과 실제 이행으로 가상 장부를 재구성하고, 읽을 수 있는 기록이 이와 일치하는지 검사한다. |
| 승인 방식 변경 | OldAuthority.current와 allVersions가 현행 측의 매개, 탐지 증거와 자격 상속을 다룬다. Charters는 위반 검출과 경쟁안 배제를 분리한다. | 허용 행동과 전이로 주어진다. 정족수 자체를 도출하지 않는다. |
| 계속 미루는 경우 | Rotation은 정상 동작의 생산적 경로를 제시한다. 모든 고장 상황의 서비스 보장은 별도다. | Meaning.original은 모든 무한 경로에서 각 요청의 이행을 요구한다. 일률적 실시간 상한은 별도다. |
| 신뢰의 경계 | 현행 승인 절차 우회 불가, 실제 교체 대상 일치, 검출·기억·시계 가정 | 원래 요청과 이행의 외부 정의, 관측 가능성, 전이 모형의 포괄성 |

## 직접 결합한 검사

1. Bridge.qualifiedOn은 Codex의 Evidence와 최초 자격에서 Meaning 장부가 붙은 도달점의 자격을 유도한다. Bridge.exactGap은 같은 가정에서 초기 공장부 및 모든 실제 이행 불일치 전이에 대한 marked 조건과 정확한 기록 판독의 동치를 보인다. 승인된 도달 전이는 marked일 수 없으므로 역방향은 불일치가 없을 때 공허하게 성립한다. 이 동치만으로 검출기를 구현하거나 사전 검출력을 입증할 수 없다. 거부 후보까지 별도로 시험해야 한다.
2. Bridge.four는 Incumbent.change와 한 비트 유지 함수를 독립 변수로 둔 작은 조합 시험이다. 전체 Site를 깨는 반례가 아니다.
3. Test.path는 원본 Rotation.actual의 reserve와 emit을 직접 사용한다. 임의의 시작 회차 j에서 요청을 발생시키고 해당 티켓의 emit을 이행으로 정의했다. 표의 미결 값은 그 상태에 진입할 때의 장부이며 현재 시점 신규 요청을 더하기 전이다.

| 도달 상태 | 원본 tick | 규칙 적격 | 미결 |
|---|---|---|---|
| a j | j | 참 | 0 |
| b j | j | 참 | 1 |
| c j | j | 참 | 0 |

Test.needsABit과 summaryFails는 tick과 자격만 남긴 요약으로 이 장부를 복원할 수 없음을 보인다. Test.invariant는 원본의 exclusive를 사용해 이 시작점 이후 도달 가능한 모든 상태를 세 단계로 분류한다. Test.singleBit은 turn = 3j+1 인지 판정한 한 비트가 고정한 요청 j의 미결 여부에 정확히 대응함을 보인다. 따라서 이 요약에 필요한 최소 추가 부호는 둘이다. 원본 자체에는 turn과 ledger가 있다. 추가 하드웨어나 전체 요청의 저장 비용을 계산한 결과가 아니다. 임의 스케줄·동시 요청·물리적 출력과 emit의 일치로 일반화하지 않는다.

## 다음 교차검증

현재 테스트는 정상 회전 예에서만 turn과 의무가 동기화된다. 지연·재전송·취소·동시 요청을 허용한 뒤 동일한 관측으로 남는 서로 다른 장부를 탐색하라. 특히 승인 가능한 모든 후보에서 원래 의무를 누락하는 변경이 설치 전에 검출되는지 확인하라. 이미 실행된 전이만 점검하면 검출 의무가 공허하게 만족될 수 있다.

## 실행

빈 폴더에서 비교 ZIP을 풀고 bash verify-cross.sh 를 실행한다. sha256sum, Lean 4.19.0, Python 3.12가 필요하다. archive 폴더의 Unified와 Unified-Audit는 과거 원본 보존용이고 이번 재실행 범위에서 제외했다. 이번 결과는 논리 모형에 한정된다.
