# 기존 RCC와의 대응표

[공개 연구 목록 및 이전 10개 릴리스](https://github.com/effacermonexistence/rcc-lean/blob/df4c0da5035649acfb2648811b7a47f00e516343/research/review-handoff/CATALOG.md) · [기존 통합본의 원문 대조](https://github.com/effacermonexistence/rcc-lean/blob/a52e595d6d7c5ca804bcbeb5b8377018a5920dd1/research/action-dependent-control/RCC-Action-Dependent-Control-20261230/archive/FINDINGS.ko.md) · [이번에 실제로 가져온 의존성 62개](inherited/inputs.json)

이번 비교 단위는 버전 숫자가 아니라 **가정·양화 순서·출력**이다. 기존 논문을 모두 다시 빌드했다는 의미가 아니다. 같은 이름의 모듈이 다른 연구에 있을 수 있으므로 직접 사용한 원본은 파일 해시로 고정했다. 비공개 연구를 공개한 자료가 아니다.

| 앞선 연구·원문 표지 | 관계 | 이번 판단 |
|---|---|---|
| 초기 Lean assumption audit, Four-Only, semantic fidelity, Observer | 전제 교정 | 정보가 없다는 사실만으로 특정 판단 불능이나 무한 실패는 따라오지 않는다. `blindConflict`는 공통 행동 부재를 더 요구한다. |
| Contribution Study, Alphabet, Battery, Active | 구별 | 정답을 해치지 않는 채택, 증거를 찾는 질의 수와 물리 복구 단계는 다르다. 여기의 감사 가격은 개별 모듈의 최악 비용이며 다음 단계 시간으로 자동 변환되지 않는다. |
| Embedding, Sync, v1.3.x | 보완 | 동기화·접근 시점이 관측 자체를 바꾼다. 현재 설계기의 공개 상태와 가려진 상황을 합치면 비용 하한이 왜곡된다. |
| v1.4–1.6, adversarial audit, cross-verification 1837 | 비동일 | 타임라인, 선행 정보 및 비단조 마감 문제다. 현재 행을 아는 것은 미래 경로를 아는 것과 다르다. 과거 답을 하나의 비트로 합하지 않았다. |
| v1.7 Endogenous · EChoice, EProbe | 중복·제약 추가 | 이력별 선택과 적응 질의에는 선례가 있다. 현재 송신자가 실제로 볼 수 있는 값에 규칙을 묶었다. |
| v1.8 Sustainable · VResource, VFeedback, VEnd | 별도 목표 | 누적 처리율과 검증기 성장률은 0.7 위험 단계나 유지 비용의 다른 명칭이 아니다. 최악 사건별 진행과 실제 시간당 성장도 다르다. |
| [Observer frameworks](https://github.com/effacermonexistence/rcc-lean/tree/9a750ac6af178bf71beda831a903d22b804ea419/research/lua-observers), 팀·승계·연합의 별도 검토 | 보완 | 여러 참여자의 관측을 한 송신자에게 합칠 수 없다. 팀의 정초성은 [Team](inherited/Team.lean)·[Growth](inherited/Growth.lean), 통제권 이전은 [Succession](inherited/Succession.lean)에 남는다. 유한 표에서는 무진전 순환을 제거한다. |
| [Joint Control 및 Minimum Trust](https://github.com/effacermonexistence/rcc-lean/tree/d3f335cf3f722c3271394fcd1af68624af1da470/research/control-trust), 2c4a9af 검토 | 구별 | 투표·집행 채널의 신뢰 하한은 구조적 고장 모형을 가정한다. [Ground](original/Foundations.lean)의 출발점 비용은 임의 논리 규칙의 가격이다. 하나로 대체할 수 없다. |
| RSI-Control d3f335c, DesignCut, Mutable Trust | 앞선 조합의 재사용 | 신뢰와 물리 경로의 동시 선택 및 검증기 교체는 이미 연구했다. 기존 Mutable.exact 계열과 달리 이 설계기는 고정 구매 후 상태별 가용성이 달라진다. 자가 변경 시 재구매는 무료가 아니다. |
| Cross-Authority, coverage 및 잔여 효과 분석 | 필요하지만 외생적 | [Coverage.Covers](inherited/Coverage.lean)는 실행 사상, [Residual](inherited/Residual.lean)은 동일 기록과 다른 실제 종료의 분리를 다룬다. 대응 사상은 JSON이 증명하지 않는다. |
| Observer obligations, RSI-Endogenous 및 Fault-Invariant | 보완 | [Tracking](inherited/Tracking.lean)·[Splice](inherited/Splice.lean)는 틀린 예측과 피해 잔액의 관계를 유지한다. 현재 사례는 수리 중간 상태를 표시할 수 있으나 임의 고장 생성률이나 이주량을 추정하지 않는다. |
| Quiescence, Revelation, Quiescence-Cover | 기존 정리의 직접 사용/비교 | [Operational](inherited/Operational.lean)의 접두 경로 의미를 사용한다. 일반 행동별 관측은 이미 가능했다. 고정 정보 나무 교환이나 복수 경로 덮개 공식을 모든 행동에 적용하지 않았다. |
| [Control Lab](https://github.com/effacermonexistence/rcc-lean/tree/0a03f0c3df8f9941e54170b0c5c7c3d52c7b1fd8), Gap·Info | 중복과 엄밀한 연결 | [Info.coverIff](inherited/Info.lean)는 이미 제한 송신자와 수신자 부가정보를 갖는다. 이를 0.7의 신뢰 증명·위험 단계·후속 영역과 연결했다. 새로운 부호화 이론으로 세지 않았다. |
| [Action-Dependent Control](https://github.com/effacermonexistence/rcc-lean/tree/a52e595d6d7c5ca804bcbeb5b8377018a5920dd1/research/action-dependent-control) | 직접 확장 | [JointUniversal](inherited/Universal.lean)의 단일 보고 체계 이전을 결정론적 분리기로 실현하고, 구매·불변영역을 선택할 수 있는 설계군 전체의 비용과 필요한 양성 시험 개수로 확장했다. 이전의 slope 2/3은 별도 대기열 모형이다. |
| SAT 미니 비교, Matched Control, Condition Discovery | 용도 구분 | 기존 비교는 조건이 주어졌거나 기준 행동과 고정 문법이 제공된 경우다. 현재의 가격 이전 기저에 대한 Z3·TLC 우월성 실험이 아니다. 조건 후보를 자동으로 만드는 일은 어떤 권리를 보장해야 하는지 결정하는 일과 다르다. |
| [RCC control 0.7](RCC-0.7-HANDOFF.md) | 감사 대상 | 원본 30개 정리와 무응답·회복·효력·가격에 관한 분석은 [개별 검토표](CLAIMS.ko.md)와 [구현 감사](SOFTWARE.md)를 참고한다. |

상속 경로: [예전 통합본 ZIP](https://raw.githubusercontent.com/effacermonexistence/rcc-lean/a52e595d6d7c5ca804bcbeb5b8377018a5920dd1/research/action-dependent-control/RCC-Action-Dependent-Control-20261230.zip)에서 JointUniversal까지의 60개와 기존 Lab의 Gap·Info 2개다. 선행 결과의 중복을 제외하는 단위는 이 빌드 안의 정규화된 한정명과 원문 파일이다. 전 연구의 의미상 서로 다른 정리 총수로 해석하지 않는다.
