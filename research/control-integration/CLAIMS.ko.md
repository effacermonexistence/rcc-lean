# 원본 0.7 · 개별 주장 감사

원문 그대로 컴파일한 정리 30개는 모두 명시된 타입에서 통과했다. “제한”은 반례가 부정하는 강화 해석 또는 생략된 전제다. 원본의 Audit.lean은 24개만 직접 질의하며 나머지 6개는 각 파일에서 질의한다. 여기서는 합친 환경에서 전부 다시 조회했다.

축약: P = propext, C = Classical.choice, Q = Quot.sound, — = 공리 의존성 없음. [정확한 타입](evidence/lean/Statements.log) · [공리 의존성](evidence/lean/AuditAll.log) · [인덱스](evidence/lean/INDEX.json)

| 원문 | 명제 | 증명 점검 | 제한·반례 | 공리 |
|---|---|---|---|---|
| [Ground.hitIff](original/Foundations.lean#L13) | 증명 유도 ↔ 모든 목표 차단 집합을 seed로 적중 | 귀납으로 한 의존성을 추적. 역방향은 증명 가능한 집합의 여집합을 차단 집합으로 선택 | 양의 규칙 및 주어진 seed. 일반 타입에서 무한 전제 가능, 진실·물리 신뢰의 증명은 아님 | CQP |
| [Ground.affordable](original/Foundations.lean#L40) | 같은 비용함수와 예산에서 두 존재 명제가 동치 | 앞 정리 치환 | cost는 임의 집합 함수. 가산 요금이나 최솟값 달성 자체를 증명하지 않음 | CQP |
| [Ground.noCircular](original/Foundations.lean#L45) | 자기 의존만 가능한 단일 사실은 무근거 증명 불가 | 전집합 차단 | 외부 근거가 들어온 순환까지 금지하지 않음 | CQP |
| [Ground.freeFact](original/Foundations.lean#L52) | 빈 전제 규칙은 빈 seed로 증명 | 의존성 전칭의 공허 참 | 규칙 자체의 검증 비용은 모형 밖 | — |
| [Evidence.menuIff](original/Foundations.lean#L60) | 정보를 모두 아는 송신자 코드 ↔ 세계별로 성공 항목이 있는 표 | 복호표 추출 및 세계별 고전적 선택 | 실제 관측이 더 좁으면 실패. Observed7.gap | C |
| [Evidence.blindConflict](original/Foundations.lean#L69) | 같은 관측의 두 세계에 공통 행동이 없으면 전역 정책 없음 | 한 출력에 두 요구 대입 | 필요한 모든 장애가 두 세계에서 드러나지는 않음 | — |
| [Evidence.pairwiseNotEnough](original/Foundations.lean#L75) | 세 세계의 모든 쌍이 만족 가능하지만 전체는 아님 | Fin 3에서 제3의 행동, 대각선 모순 | 일반적인 최소 방해 크기가 항상 3은 아님 | CQP |
| [Evidence.twoSuffice](original/Foundations.lean#L87) | 배제되는 값이 하나인 예에 두 항목으로 충분 | 0 또는 1 선택 | 임의 문제의 1비트 상한이 아님 | QP |
| [Dynamic.transfer](original/Dynamics.lean#L13) | 모든 목표 집합에서 전임 연산자 포함이면 승리 이전 | 기존 불변영역 재사용 | 필요조건 아님. Upgrade.localNotGlobal | — |
| [Dynamic.fixed](original/Dynamics.lean#L18) | 최대 불변집합과 자기 전임이 일치 | 후속으로 제한, 역으로 현재점 추가 | 막힌 행동은 제외. 관측 가능한 상태라는 전제가 필요 | — |
| [Dynamic.lostIff](original/Dynamics.lean#L34) | 각 유효 비차단 결정에 패배 후속이 존재 ↔ 비승리 | 고정점의 부정 | 결정이 없으면 전칭이 참. 완전관측이나 유한 패배시점이 자동으로 따라오지 않음 | CQP |
| [Dynamic.finiteUpper](original/Dynamics.lean#L51) | 승리면 각 유한 지평 생존 | 지평 귀납 | 역은 일반적으로 거짓 | — |
| [Dynamic.stabilize](original/Dynamics.lean#L60) | 전 상태의 한 단계 역포함이 있으면 유한 해가 정확 | 해당 층을 불변집합으로 채택 | 한 시작점의 일시적 동일성만으로는 부족 | — |
| [Dynamic.shiftBound](original/Dynamics.lean#L69) | 이동된 전임 포함 아래 이전 최대 ≤ 새 최대 + 손실 | 이전 최대에서 손실을 뺀 한 수준으로 이전 | 양쪽 최대 존재와 전역 모의를 가정. 국소 완화는 Upgrade.localShift | QP |
| [Dynamic.costJump](original/Dynamics.lean#L80) | 새 최소가 이전 수치보다 큼 ↔ 새 조건이 이전 수치에서 거짓 | 새 최소와 상방 단조성 | 이전 최소성 인자 _x는 실제로 쓰이지 않음. 새 집합 비단조면 예컨대 {1,3}에서 이전 2로 실패 | — |
| [Dynamic.countdown](original/Dynamics.lean#L94) | 체력 n에서 n단계 생존 | 자연수 귀납 | 양의 진전 아님 | P |
| [Dynamic.finiteOnly](original/Dynamics.lean#L102) | 매 유한 지평에서 성공, 단일 영구 정책은 없음 | 시작 시 큰 타이머 선택과 유한 소진 | 초기 선택 무한. 유한 제어 기저에서는 Upgrade.compact | P |
| [Limits.crossing](original/Limits.lean#L7) | 중첩된 단계에서 한 칸 경계 판정 가능 | 더 높은 임의 해를 r+1로 이전 | 비중첩 수준 예 {0,1,2,3,5}에 적용 불가 | QP |
| [Limits.anyTrajectory](original/Limits.lean#L22) | 외생적으로 넣은 임의 수열을 경계로 구현 | 한 상태 문턱을 수열로 정의 | 내생 학습이 그 수열을 만들었다는 결과가 아님 | — |
| [Limits.trapIff](original/Limits.lean#L39) | 포화 뒤 미도달 ↔ 목표 밖 폐쇄 함정에 포함 | 회복 집합 여집합과 귀납 | 포화 전 또는 무한 지평에 대한 자동 동치 아님 | CQP |
| [Limits.stalePair](original/Limits.lean#L67) | 상황별 정답은 있지만 공통 정답은 없음 | Bool 유한 결정 | 실제 관측 불가를 입증하지 않음 | — |
| [Unified.localIff](original/Unified.lean#L36) | 한 단계 게임 ↔ 신뢰 차단·메뉴·비어 있지 않은 후속·전칭 안전 | Ground.hitIff와 선택, 실제 후속 추출 | 매 상태 가능 세계 존재, 양의 신호 수. 빈 세계면 Admit만 참일 수 있음 | CQP |
| [Unified.integratedIff](original/Unified.lean#L60) | 시작점에서 비차단 유효 정책 ↔ Admit 불변영역 | Renewal과 localIff를 합성 | 추가로 행동 타입 비공집합. 비용 최적화·관측 획득·실제 정지·진전은 내장되지 않음 | CQP |
| [Example.costs](original/Example.lean#L22) | 5개 수준의 상수표를 평가 | 내부 Bool 식 및 리스트 폴드의 decide | 99는 예시 센티널. JSON이나 MetaAudit과의 일반 동치가 아님 | — |
| [overlap](original/Coalitions.lean#L4) | 고장집합이 다른 두 설명에 공통 메시지 존재 조건 | 양쪽 모두 정상인 사용 채널 비교·혼합 메시지 구성 | 고장 채널의 임의 발화 모형, 독립 고장 불필요 | P |
| [robustIff](original/Coalitions.lean#L19) | 모든 양립 메시지에서 같은 Bool 라벨 ↔ 강건 복호기 존재 | overlap과 양의 라벨 증인 존재 판정 | family 공집합 또는 불가능한 메시지에 유의. 다중 행동 공통 허용과 구별 | CQP |
| [Audit.adaptiveIff](original/MetaAudit.lean#L26) | 깊이 제한 트리 ↔ 재귀 Feasible | 깊이 귀납 및 답변별 트리 선택 | 답이 전혀 없으면 주어진 정의상 성공 가능. LiveAudit7.rejectSilence로 차단 | C |
| [Audit.identifiable](original/MetaAudit.lean#L62) | 관측 섬유에서 Bool 상수 ↔ 정확한 판정 함수 | 관측별 참 증인 선택 | 계산 가능성·도달 시간은 없음 | CQP |
| [Audit.hiddenConflict](original/MetaAudit.lean#L76) | 모든 질문에 공통 응답이 있고 안전 결정이 충돌하면 두 세계 동시 충족 불가 | 트리 귀납, 공통 답변 경로 추적 | 무응답을 허용하는 vacuity에 앞의 공동 응답 가정이 중요 | — |
| [Renewal.renewableIff](original/Renewal.lean#L13) | 고정 상태 정책의 모든 도달점 유효·비차단 ↔ 불변영역 | 도달 폐쇄, 역은 상태별 선택 | 행동 타입 비공집합, 필요한 기억은 상태에 넣어야 함. 무진전 루프 허용 | CQP |

## 이번 통합에서 추가한 50개 명시적 정리·보조정리

개수는 파일 내 선언 수다. 의미상 별개의 50가지 발견을 주장하지 않는다.

- [LiveAudit7.total](proof/AuditLive7.lean#L16) · —
- [LiveAudit7.totalIff](proof/AuditLive7.lean#L21) · CP
- [LiveAudit7.realized](proof/AuditLive7.lean#L33) · —
- [LiveAudit7.rejectSilence](proof/AuditLive7.lean#L42) · —
- [LiveAudit7.bind](proof/AuditLive7.lean#L52) · CQP
- [LiveAudit7.noBinding](proof/AuditLive7.lean#L67) · —
- [Upgrade.essential](proof/Bounds7.lean#L9) · CQP
- [Upgrade.monotone](proof/Bounds7.lean#L32) · —
- [Upgrade.shorter](proof/Bounds7.lean#L37) · CQP
- [Upgrade.uniformFail](proof/Bounds7.lean#L46) · QP
- [Upgrade.compact](proof/Bounds7.lean#L67) · CQP
- [Upgrade.timerNoBasis](proof/Bounds7.lean#L88) · CQP
- [Upgrade.localShift](proof/Bounds7.lean#L92) · QP
- [Upgrade.lossIff](proof/Bounds7.lean#L99) · QP
- [Upgrade.localNotGlobal](proof/Bounds7.lean#L114) · —
- [Upgrade.silent](proof/Bounds7.lean#L124) · —
- [Compact7.uniqueCost](proof/FiniteTest7.lean#L14) · —
- [Compact7.localTest](proof/FiniteTest7.lean#L23) · CQP
- [Compact7.testIff](proof/FiniteTest7.lean#L57) · CQP
- [Compact7.deterministic](proof/FiniteTest7.lean#L67) · —
- [Compact7.basis](proof/FiniteTest7.lean#L76) · CQP
- [Compact7.oldPass](proof/FiniteTest7.lean#L88) · CQP
- [Compact7.exactCost](proof/FiniteTest7.lean#L93) · CQP
- [Interruption7.again](proof/Interruption7.lean#L11) · CQP
- [Interruption7.noFreeReset](proof/Interruption7.lean#L28) · —
- [Interruption7.reachesNotLocked](proof/Interruption7.lean#L39) · —
- [Interruption7.activeNoRecovery](proof/Interruption7.lean#L45) · —
- [Interruption7.noRank](proof/Interruption7.lean#L55) · —
- [Interruption7.linearWait](proof/Interruption7.lean#L67) · QP
- [Interruption7.noUniform](proof/Interruption7.lean#L80) · QP
- [Interruption7.crossingWeak](proof/Interruption7.lean#L94) · —
- [Observed7.stepIff](proof/Observed7.lean#L25) · CQP
- [Observed7.integrated](proof/Observed7.lean#L45) · CQP
- [Observed7.recoversInformed](proof/Observed7.lean#L57) · CQP
- [Observed7.coloring](proof/Observed7.lean#L82) · CQP
- [Observed7.gap](proof/Observed7.lean#L105) · P
- [Observed7.informedTwo](proof/Observed7.lean#L126) · P
- [Observed7.blindNone](proof/Observed7.lean#L130) · —
- [Suite7.trans](proof/OptimalSuite7.lean#L16) · CQP
- [Suite7.upper](proof/OptimalSuite7.lean#L38) · CQP
- [Suite7.forced](proof/OptimalSuite7.lean#L53) · CQP
- [Suite7.lower](proof/OptimalSuite7.lean#L67) · CQP
- [Suite7.optimal](proof/OptimalSuite7.lean#L73) · CQP
- [Suite7.laneOrder](proof/OptimalSuite7.lean#L82) · —
- [Suite7.inject](proof/OptimalSuite7.lean#L88) · CQP
- [Portfolio7.priceIff](proof/Portfolio7.lean#L27) · CQP
- [Portfolio7.separator](proof/Portfolio7.lean#L38) · CQP
- [Portfolio7.coreIff](proof/Portfolio7.lean#L67) · CQP
- [Portfolio7.implementation](proof/Portfolio7.lean#L100) · CQP
- [Portfolio7.observedCore](proof/Portfolio7.lean#L112) · CQP
