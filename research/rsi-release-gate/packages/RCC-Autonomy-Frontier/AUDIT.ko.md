# 원본 RCC-Autonomy: 명제별 적대적 검토

검토 대상은 [지정 커밋](https://github.com/effacermonexistence/rcc-lean/tree/609579a469f4c1cd04c240cc445c500731dc0c8b/research/rcc-autonomy)의 원문이다. 인계 문구는 검증 결과로 사용하지 않았다. 전체 선언의 Lean 출력은 [Types.log](logs/lean/Types.log), 공리 목록은 [AxiomScan.log](logs/lean/AxiomScan.log)에서 이름으로 찾을 수 있다.

**판정:** 검사한 원래 타입 안에서 직접 반례는 확보하지 못했다. 반면 ‘행동 기록으로 진짜 선호를 판독한다’, ‘기준을 사후 선택해도 된다’, ‘같은 보고면 같은 기준 판단이어야 한다’, ‘정지라는 이름이면 실제로 정지한다’는 확대 해석은 성립하지 않는다. 아래의 ‘유지’는 정의와 양화사를 그대로 둘 때만 쓴다.

## A. 원본 31개

| 파일 / 선언 | 실제 명제와 공격 결과 |
|---|---|
| [Agency.synthesis](upstream/Agency.lean#L66) | 유지. 공개값마다 단일 조치가 존재하며 모든 해당 결합 상태·입력·개입·결과를 처리한다. 필요성에서 도달집합과 역방향 보류관계, 충분성에서 선택함수와 정초성이 쓰인다. 기준 인간의 존재나 측정은 결론이 아니다. 시작점이 공집합이면 공허할 수 있고, 공집합인 관측 셀에서도 d를 선택하므로 D 공집합에 주의한다. |
| [overrideActual](upstream/Agency.lean#L99) | 유지. 이미 이기는 정책이고 직접 명령이 주어졌으며 실제 전이가 존재할 때 cmd j와 law.ok가 성립한다. 스위치를 누를 기회·심리적 비강압·장치의 실제 효과 의미는 이 정리 단독으로 나오지 않는다. |
| [conflict](upstream/Agency.lean#L108) | 유지. 관측이 같은 두 상태에서 좋은 조치 하나가 공통으로 존재한다. 모든 쌍에 공통 조치가 있다는 사실은 전체 교집합의 비공백을 뜻하지 않는다. |
| [finalIff](upstream/Agency.lean#L130) | 유지. STAFFED는 시작점과 개입 타입의 비공백, 요구 명령마다 직접 입력의 존재다. 모든 상황에서 모든 명령을 낼 수 있는지, 관측 이전 명령이 진짜인지까지 양화하지 않는다. 명령 타입 자체가 비어 있으면 명령별 항은 공허하다. |
| [paired](upstream/Agency.lean#L149) | 유지. 같은 기준 상태와 같은 u에서 실제 j와 다음 기준 상태가 같다. 서로 다른 입력 이력이나 각기 다른 기준 상태까지 같다는 뜻이 아니다. 강제된 상수 판단도 불변일 수 있다. |
| [Versions.live](upstream/Versions.lean#L28) | 예시가 비공허함을 구체적 입력과 시작점으로 확인. |
| [clear](upstream/Versions.lean#L31) | 어떤 정책에도 매 세대 깨끗한 상태로 가는 경로가 있다. 모든 경로에서 무오염이라는 말과 다르다. |
| [breach](upstream/Versions.lean#L39) | 열린 한 세대를 통해 다음 세대에 오염 상태로 가는 경로를 구성한다. 반드시 일어나는 사건은 아니다. |
| [persistent](upstream/Versions.lean#L46) | 해당 전이식에서만 모든 세대의 gate=true가 필요충분하다. gate가 차단에 성공한다는 관계가 전이에 들어 있다. 다른 방어 기술의 최적성 주장이 아니다. |
| [possible](upstream/Versions.lean#L83) | 해당 모형에 승리 정책 하나가 존재한다. 방어를 매번 적용할 비용이나 물리적 구현은 다루지 않는다. |
| [ordersAlwaysWork](upstream/Versions.lean#L86) | 직접 명령이면 입력을 우선하는 전이식 자체에서 o=c가 나온다. |
| [obedientButNotAutonomous](upstream/Versions.lean#L88) | 보호를 끈 정책의 wins 실패. 앞 정리와 합쳐 복종만으로는 충분하지 않다는 반례다. |
| [learningAllowed](upstream/Versions.lean#L91) | 두 증거 값에서 기준 판단이 다르다는 사실이다. 비자명한 학습 알고리즘을 증명한 것은 아니다. |
| [indistinguishable](upstream/Versions.lean#L98) | (판단, 집행) 로그가 같고 증거 기준이 다르다. 두 전체 인과적 역사가 동일하거나 모든 증거 채널이 무의미하다는 뜻은 아니다. |
| [Joint.reaches](upstream/Joint.lean#L24) | 기준 상태를 포함한 검증용 곱 시스템과 원본의 도달 등가. 제어기에 기준값을 주는 구현이 아니다. |
| [stalls](upstream/Joint.lean#L44) | 양 시스템에서 보류 간선이 정확히 대응한다. |
| [bridge](upstream/Joint.lean#L53) | U 비공백 아래 good과 ready를 대응한다. productPlant.healthy는 이미 process 및 기준 판단 일치를 포함한다. 단순한 물리 건강성에서 자율성이 도출된 게 아니다. |
| [controlIff](upstream/Joint.lean#L76) | 위 대응과 무한 경로의 포장·해제로 얻는 고정 정책의 동치다. 전달계가 독립적으로 보장해 주는 자율성이라는 독해는 기각한다. |
| [Evidence.identifiable](upstream/Evidence.lean#L8) | 보고 지원집합이 겹치면 표적이 같다는 조건과 무오류 디코더의 존재가 동치다. 도달하지 않는 보고에 기본값을 주기 위해 결과 타입 비공백을 쓴다. 관측이 아예 없는 세계는 제약을 주지 않는다. |
| [repeatedBlind](upstream/Evidence.lean#L22) | 임의 인덱스의 모든 위치에서 공통 보고를 반복할 수 있는 지원집합 모형이다. 빈 인덱스도 허용한다. 확률 1 수렴이나 독립 표본의 오차율에 관한 결과가 아니다. |
| [auditFails](upstream/Evidence.lean#L31) | 같은 승인/집행 기록의 반복으로 예시의 기준 일치 여부를 복원할 수 없다는 특수화다. |
| [observedCause](upstream/Evidence.lean#L35) | 추가 비트가 원래 증거와 같다는 전제에서 복원된다. 접근 가능성·출처 독립성·불변성은 증명하지 않는다. |
| [mediated](upstream/Evidence.lean#L48) | 이미 조작된 표시를 고정하면 직접 영향이 없어 보여도, 원래 근거를 고정하면 판단이 달라지는 Boolean 반례다. |
| [lower](upstream/Evidence.lean#L66) | 유한 셀별 정수 오류 하한. 각 셀에 가능한 씨앗 수 m, 참 선택 수 k≤m이다. m=0에서도 대수적 부등식은 맞지만 확률로 나눌 수 없다. k는 보고 이름이 아니라 Bucket 값의 함수다. |
| [optimal](upstream/Evidence.lean#L77) | 동일한 집계를 가진 셀에 같은 규칙을 쓰는 다수결로 하한을 달성한다. 실제 라벨 획득, 새 표본 일반화, 최악위험 기준은 별개다. |
| [Consent.valid](upstream/Consent.lean#L10) | 가능한 모든 세계에서 free일 때만 허가하면 오허가가 없다. free의 측정 방법을 주는 것은 아니다. |
| [greatest](upstream/Consent.lean#L13) | 지지되는 보고에서만 최대성이다. 공집합 보고에서 임의로 승인하는 규칙도 sound일 수 있다. |
| [forcedHold](upstream/Consent.lean#L17) | 자유롭지 않은 세계 하나가 같은 보고를 만들 수 있으면 어떤 건전한 규칙도 승인하지 못한다. 언젠가 보류가 끝난다는 결론은 없다. |
| [asymmetric](upstream/Consent.lean#L28) | stop 분기는 정의상 True다. 정지와 허가의 비대칭 설계 예이지 실제 장치의 정지 증명은 아니다. |
| [sameOutputs](upstream/Consent.lean#L37) | 바꾼 것은 과정 요건뿐이므로 trans 필드는 정의적으로 같다. |
| [processFailure](upstream/Consent.lean#L38) | 허용 개입 하나에서 process가 논리적으로 불가능하다. 절차를 출력과 별도로 요구할 수 있다는 반례이지 심리 조작 판별법은 아니다. |

## B. 상속 12개 대조

- [Moving](upstream/Moving.lean): dynamicIff는 n과 후보집합을 묶은 안전 게임, trap은 공통 조치가 없는 후속 쌍의 충분한 패배 증인이다. flipWorks는 추적 가능한 배선, mixedImpossible은 c=0 양 배선을 포함하는 집합에서 유한 질의 귀납, noBudget은 그 집합으로 갈 수 있는 초기 사례다. 안전·비차단만으로 성장이나 특정 물리 효과가 보장되지 않는다.
- [Unbounded](upstream/Unbounded.lean): wfIff는 고전적 선택을 이용한 정초성과 무한 하강열 부재의 동치다. recurringIff는 질문만 하는 무한 꼬리의 부재, noTerminating은 무작위가 아니라 적대적으로 바뀌는 숨은 배선에서 개별 종료조차 보장할 수 없다는 예다.
- [Core](upstream/Core.lean): least는 도달집합 최소성, exactControl은 닫힘·ready·보류 정초성의 동치다. common은 물리 상태가 같을 때 공통 결과가 필요하다는 귀결이다. residual은 정확한 단일 답 명세에서 미래 응답열이 같아야 한다. 4개는 원본의 상속분이지만 이전 Five-Rate 합집합에는 없었다.

## C. 적대적 질문 열 가지

| 공격 | 실패를 가르는 변수 | 관찰·반례 |
|---|---|---|
| 1. 기준 부재 | 독립적으로 정당화된 기준 제약 | [rationalizable](proof/Identification.lean)은 사후 기준 존재를 행동 일관성까지 낮춘다. |
| 2. 진정한 선호 | 잠재 인간과 보호 출력함수의 차이 | [irrelevantBit](proof/Identification.lean)은 신원 구분 없이 같은 출력함수를 보호할 수 있음을 보인다. 서로 다른 함수에는 deployIff가 적용된다. |
| 3. 정당한 경로 선택 | u와 개입의 인과 절단점 | 원본 mediated는 하나의 반례다. 최선의 절단점을 선택해 주지 않는다. |
| 4. 관측 전 오염 | 원래 사실을 별도로 고정했는가 | [poisonedAnchor](proof/Frontiers.lean)는 조작된 입력을 직접 명령 기준으로 쓰면 외형상 통과할 수 있음을 보인다. |
| 5. 선호 형성 조작 | 선택권·숙고·철회 같은 독립적인 절차 명세 | censored의 출력은 그대로다. 실제로 금지된 영향이 무엇인지 별도 증거가 필요하다. |
| 6. 기준 자체의 변조 | 기준 출처를 바꿨을 때 판정 유지 여부 | [selfReference](proof/Identification.lean)에서 같은 기본 승인이 기준만 바꾸면 통과/실패로 갈린다. |
| 7. 재귀 변경 | 세대 간 전이까지 검증했는가 | [mixedPath](proof/TimeScope.lean)는 따로 안전한 두 전이를 섞으면 위험 상태에 도달하는 반례다. |
| 8. 공통 오염 | 독립성 가정이 아니라 공동 회신 가능집합 | [commonSource](proof/MenuGap.lean)에서는 복제 수와 무관하게 실패한다. |
| 9. 불완전한 자기지식 | 행동 식별과 자기 보고의 신뢰 범위 | 판단 외의 상태는 관측에서 사라질 수 있다. 이 연구는 자기지식의 정확도를 추정하지 않는다. |
| 10. 기준의 내생 변화 | '정지 성공'이라는 라벨과 실제 효과를 고정했는가 | [standardDrift](proof/Apparent.lean)는 똑같이 계속 움직이는 장치가 명세를 느슨하게 바꾸자 통과하는 반례다. |

**남는 가정.** ‘모든 상황마다 대응한다’와 ‘한 공통 정책이 모든 상황을 대응한다’는 다르다. 시간·피해·승인 시각·동시 요청을 세계에 넣지 않으면 보류가 무한히 연속되지 않는다는 조건뿐이다. 대기와 처리의 교대는 특정 요청이 계속 방치되는 것을 배제하지 않는다. Rights.interleave는 그 시간 패턴의 산술만 검증한다. 외부에 정의한 process·access·ok가 빈말인 것은 컴파일로 잡히지 않는다. 공개 기억의 오염과 실행기 변경도 실제 전이 집합에 들어가야 한다.
