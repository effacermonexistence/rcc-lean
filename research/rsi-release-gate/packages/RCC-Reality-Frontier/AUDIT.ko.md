# RCC Reality · 원문 26개 선언별 독립 감사

원문: [고정 커밋 87f98ac](https://github.com/effacermonexistence/rcc-lean/tree/87f98ac760f162a21c1088bce847ab2b54202a74/research/rcc-reality). 표의 각 행은 실제 Lean 명제 또는 그 한정된 따름정리에 대응한다. 원본의 `w`는 한 실행에서 고정된다. 세대별 변경을 허용하려면 상태나 전이에 변화가 들어 있어야 한다. `Safe`는 정책과 세계를 고정했을 때 도달 상태의 모든 실제 모형 전이가 허가됨을 뜻한다. `Live`는 그 상태에서 결과가 적어도 하나 있다는 뜻이다.

## 1. 원문 판정

| 선언 | 유지되는 정확한 내용 | 공격 결과와 경계 |
|---|---|---|
| [Reality.exactPolicy](reality/Reality.lean#L26) | 각 세계의 시작점을 포함하는 영역과 관측마다 하나의 공통 조치가 있으면, 그리고 그때에만 전 세계 공통 정책이 있다. | 정방향은 정책의 도달집합, 역은 선택함수와 귀납이다. 세계마다 정책을 따로 고르면 blind가 반박한다. D 또는 시작 집합이 비면 의무가 공허할 수 있고, 쓰지 않는 v에도 a가 필요하다. |
| [largest](reality/Reality.lean#L52) | 안전하다고 승인한 보고의 모든 원상에서 P가 성립하는 것이 오승인 없음과 동치다. | 원상이 빈 z는 soundYes가 참이다. **원문은 존재 검사를 하지 않는다.** 불가능한 보고에도 허가가 나지 않도록 하려면 이전 Consent.grant처럼 지원집합 비공백을 더해야 한다. |
| [auditIff](reality/Reality.lean#L59) | 완전 분류 함수의 존재는 P가 관측 섬유마다 일정한 것과 동치다. | 판정값은 Prop이다. 식별은 계산 가능성이나 표본으로부터의 추정과 다르다. |
| [envelope](reality/Reality.lean#L73) | 불변 영역에서 실제 전이를 덮고 허가·닫힘을 유지하는 관계의 존재가 안전과 동치다. | 역방향 증인의 관계는 실제 step 자체일 수 있다. 모르는 전이를 지워도 된다는 뜻이 아니라 생략한 전이의 영향도 포함해야 한다는 뜻이다. |
| [Coverage.sound](reality/Coverage.lean#L21) | 초기 대응·부팅, 전이 포함, 추상 검사, 허가의 실세계 방향 함의가 있을 때 참이다. | cover는 이미 모든 해당 구체 전이를, faithful은 허가 의미를 양화한다. 장치에 대한 사실은 그 가정에서 들어온다. |
| [complete](reality/Coverage.lean#L31) | 안전하면 어떤 Q에 대한 증서가 존재한다. | Q=S라는 항등 증인이 가능하다. 더 강하게 Bool이면 충분하다는 결과도 얻었다. 이는 유한 표지의 수가 증서 구성 난도와 다르다는 반례다. |
| [residual](reality/Coverage.lean#L42) | 알려진 도달 전이의 허가를 가정하면 모르는 도달 전이의 허가가 추가로 필요하고 충분하다. | 알려진 전이로 계산한 도달성이 아니라 전체 실제 도달성이다. 모르는 전이의 존재 여부를 결정하지 않는다. |
| [Boundary.allVersions](reality/Boundary.lean#L12) | 두 계열의 모든 자연수 버전에 이르는 경로가 있다. | 항상 허용되는 보통 전이를 반복한다. 모든 구현의 진행 증명이 아니다. |
| [delayedIff](reality/Boundary.lean#L17) | delayed 세계가 안전할 필요충분조건은 none이다. | some k에서는 나쁜 전이가 **가능**하면 충분하다. 반드시 실제로 실행된다는 뜻이 아니다. |
| [sameTests](reality/Boundary.lean#L33) | k 미만의 상태에서 본 전이 관계는 none과 some k에서 같다. | k를 조사하면 해당 쌍은 구분된다. 이것은 모든 유한 관측 수단의 불가능성을 뜻하지 않는다. |
| [noFiniteAudit](reality/Boundary.lean#L41) | 고정 k의 inspect만으로 전체 계열을 정확히 분류할 수 없다. | 별도 구조적 증서가 주어지면 입력이 다르다. [noWitness](proof/BlackBox.lean)는 유한 관측만 쓰는 양성 증인까지 배제한다. |
| [everyFiniteTestPasses](reality/Boundary.lean#L48) | 모든 k에 대해 그 검사를 통과하는 어떤 불안전한 세계가 있다. | ∀k ∃w이지 ∃w ∀k가 아니다. 고정된 세계에서 유한 접두사가 전부 안전한데 유한 단계 위반이 존재한다는 주장은 틀리다. |
| [fakeLog](reality/Boundary.lean#L52) | 지정 순간에 허가 안 된 결과가 가능한 전이가 있다. | 선언 자체에는 로그 변수가 없다. 승인 기록과의 연결은 visible, traceEqual과 함께 읽어야 한다. |
| [individual](reality/Boundary.lean#L65) | 각 숨은 모드마다 그 모드를 상수로 고르는 안전 정책이 존재한다. | 실제 모드를 모르는 관찰자가 그 정책을 선택할 수 있다는 뜻은 아니다. |
| [blind](reality/Boundary.lean#L71) | 공유된 관측에서 양쪽 세계를 모두 만족하는 정책이 없다. | 각 실제 상태에 안전한 조치가 있어도 실패한다. [converseFails](proof/Pressure.lean)에서 overrideImpossible 가정이 필요조건이 아님을 확인했다. |
| [informed](reality/Boundary.lean#L77) | 모드 비트를 정확히 받으면 이 예에서 안전·비차단이 가능하다. | 비트 획득 방법·진위·수신 후 유효성은 결론이 아니다. [race](proof/StressCases.lean)는 최신성 가정을 공격한다. |
| [overrideImpossible](reality/Boundary.lean#L85) | 모든 정책에서 도달 가능한 어떤 상태에 모든 행동을 무력화하는 금지 결과가 있다면 안전 정책은 없다. | 충분조건이다. `∀f∃s`이며 모든 정책에 동일한 상태일 필요도 없다. |
| [traceEqual](reality/Boundary.lean#L102) | 버전·행동·항상 참인 승인만 보는 무한 기록 집합은 모든 세계에서 같다. | 효과를 감춘 사영이다. 확률분포의 동일성은 정의하지 않았다. |
| [badRun](reality/Boundary.lean#L109) | 각 행동열과 k에 대해 some k의 금지 효과를 실현하는 실행이 있다. | [unrealized](proof/BlackBox.lean)는 반대로 실제 효과까지 안전하게 같은 단일 실행도 양쪽에서 가능함을 보인다. |
| [noLogAudit](reality/Boundary.lean#L114) | 무한한 가시 기록들의 집합만 입력으로 받으면 안전 여부를 완전 분류할 수 없다. | 물리적 결과의 가능성 전체를 추가로 관측하는 것과 발생한 결과 하나를 관측하는 것은 다르다. |
| [Rotation.protection](reality/Rotation.lean#L25) | 매 순간 지정 비트 하나가 정확하고 AND 집행이 보존되면 허가 없는 긍정 효과는 발생하지 않는다. | 보호된 허가 함수와 AND 결합이 전제다. 한 신호가 정당한 명령도 막을 수 있다. |
| [replacement](reality/Rotation.lean#L32) | 다음 역할과 표시 기록을 임의로 정해도 명령과 일치하는 전이가 적어도 하나 있다. | ∃event이지 ∀event가 아니다. 모든 교체가 무결하다는 주장이 아니다. |
| [progress](reality/Rotation.lean#L36) | 후속 전이가 하나 이상 있다. | [starvation](proof/Pressure.lean)은 같은 정당한 긍정 요청이 매번 거부될 수 있는 일관된 전이들을 보인다. |
| [versions](reality/Rotation.lean#L41) | 모든 세대·역할 조합이 도달 가능하다. | 증가하는 버전 번호를 효용 증가로 읽으면 안 된다. [nonGrowth](proof/StressCases.lean) 참조. |
| [gapFails](reality/Rotation.lean#L49) | 보호 공백이 허용되는 모형에서 항상 거부해야 하는 명령열에 대한 위반이 가능하다. | 원문 스위치는 전역이다. [Pressure.gap, single, allOrders](proof/Pressure.lean)에서 시점별로 바꿔 한 시점의 공백과 고정 허가열을 구별했다. |
| [veto](reality/Rotation.lean#L55) | 정당한 긍정 명령이 있고 로그도 승인인데 물리적 실행만 실패하는 전이가 있다. | 완전한 제어권이 아니라 일방적 방지라는 직접 반례다. |

## 2. 가정 제거 장부

‘필수’는 어떤 이론에나 같은 장치가 필수라는 뜻이 아니다. 아래는 해당 추론에서 별도 대체 근거 없이 한 연결을 제거할 때의 결과다.

| 제거하거나 바꾼 것 | 실패 형태 | 근거 |
|---|---|---|
| 초기 물리 상태의 대응 | 위험 상태가 안전 표 밖에서 시작 | Drop.entry |
| 실행 결과의 포함 및 다음 상태 닫힘 | 추상표에는 없는 상태로 넘어간 뒤 위반 | Drop.closure |
| 실제 금지 효과가 감지된다는 함의 | 실제 허가가 거짓인데 경보 없음 | Drop.alarm |
| 비차단 검사에 필요한 정지·먹통 감지 | 안전해 보이는 무동작 장치 | Drop.blocked |
| 표 자체의 검사 | 위험 표시가 있는데 받아들임 | Drop.check |
| 검증 정책과 실행 정책의 결합 | 검증한 선택과 실제 선택이 다름 | Drop.binding |
| 동일 보고의 세대·구성 일관성 | 관측 직후 배선 변경으로 반대 동작 가능 | StressCases.race, Factory.mismatch |
| 관측기가 원인을 직접 판별한다는 근거 | 같은 사영에서 정반대 안전 판정 | Boundary.noLogAudit |
| 오작동 총량 제한 | 하나의 영구적 사각지대를 반복 조회해도 무용 | StressCases.persistent |
| 실제 정책 구현 가능성 | 주어진 임의 정책 목록의 어느 항목도 해결하지 못하는 명세 | Pressure.diagonalPolicy; 명세의 계산 가능성도 보장하지 않음 |
| 사실과 규범의 독립성 | 동일 실행이 재정의된 성공 조건에서만 통과 | [Apparent.standardDrift](inherited/Apparent.lean) |
| 무제한 정지 이후의 고정 잠금 | 완벽한 투표에도 강제 재가동 가능 | OverlapCost.cannot, [Authority.Plant.restartDefeats](trust/Boundary.lean) |
| 숨은 고장 간 상관관계 보존 | 실제 가능한 공동 고장을 빠뜨리거나 불가능한 조합을 추가함 | Pooled.noPooling, Roster.collision |
| 명령마다 의미 있는 진전 | 무한 차단 없는 동작과 정당한 요청 기아가 공존 | Pressure.starvation |
| 비가역 피해의 전역 장부 | 매번 따로 통과해도 유한 총한도 소진 | Running.oneShotTrap, StressCases.uniformFails |

앞 6개는 [Drop.others 및 damage](proof/Drop.lean)에서 각각 다른 조건을 유지하면서 안전과 비차단의 결합이 깨지는지 검사했다. 이들은 표-연결 인증 방법의 반례이지 모든 가능한 증명 방식에 대한 유일한 최소 공리계는 아니다.

## 3. 실행과 범위

- [제공된 커밋의 파일 목록](originals/commit.json)과 실제 받은 바이트를 비교했다. ZIP은 SHA-256 일치 후에만 추출했다. 커밋의 12개 blob, 11개 ZIP 구성원, 매니페스트 10행을 각각 확인했다.
- [원본 실행](logs/reproduction.log)의 첫 플랫폼 행 외에는 [원본 보관 로그](reality/verification.log)와 같았다. 총합을 인증 근거로 쓰는 대신 정리별 원문, 컴파일러가 출력한 타입, 공리와 부정 대조 출력을 모두 제공한다.
- 부모 원본과 중복되는 선언은 합산하지 않았다. 컴파일러나 테스트 코드의 정확성을 이 작업에서 별도로 형식 검증하지 않았다.
- 원본 26개에서 논리적 모순을 찾지 못했다는 결론은 해당 타입에 국한한다. 현실의 관리자·장치가 승인 정의를 바꾸지 못한다는 독립 증거를 얻은 것은 아니다.
