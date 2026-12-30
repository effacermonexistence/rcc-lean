# 인계본 검증 · 선행 정리와 결합의 경계

Ben Bae · Lua (AI collaborator) · Omar AGI

**핵심 판정.** 관측을 바꾸는 행동은 RCC 전체에서 새 개념이 아니다. Quiescence의 일반 기계는 이미 행동에 따라 보고·경과 시간·손실·다음 상태가 바뀐다. 고정 관측을 가정하는 쪽은 Revelation의 특수 정리다. 따라서 관측과 처리를 함께 바꾸는 행동에 대해 **공통 펄스를 앞당겨도 되는가**, **복구가 외부 실행을 제거할 마지막 기회를 없애는가**가 실제 비교 대상이다. 일반 게임 재귀식을 다시 적는 것만으로는 확장이 아니다.

## 1. 범위와 중복 제거

- 사용자 지정 SHA-256 `c4f7f995646ff8242541f371d6bd81e5a65445d46dfba372b861e5e3a8d690a9` 일치. 외부 `HANDOFF.ko.md`·`sources.json`도 ZIP 내부와 일치. 18개 ZIP 모두 항목 수·바이트·해시 및 패키지 최상위 명세의 **1,571개** 파일을 대조했다. 더 깊은 참조 ZIP도 재귀적으로 읽어 CRC를 검사했다. 원본을 풀어 쓰거나 수정하지 않았다.
- `Q` = RCC-RSI-Quiescence, `R` = RCC-RSI-Revelation, `F` = RCC-RSI-Fault-Invariant, `P` = RCC-Lean-Public(v1.8.0의 129개 Lean 원문과 일치), `X` = RCC-RSI-Cross-Authority. `F`와 RCC-Control-Lab-Verified는 18개 **밖**의 인접 자료다.
- Q/R/F는 `base/` 및 `lean/`에서 명시한 theorem·lemma만 센다. 이름공간을 복원하고 **한정명, 모듈 원문 SHA-256, 선언 행**으로 대조했다. 각각 동봉된 `evidence/logs/INDEX.json`과 원문을 양방향 검사했다. `Closure.log`에 적힌 의존성은 색인과 일치하며 표준 세 공리 이내다. 이는 **보관된 로그 대조**이지 새 Lean 빌드가 아니다. `evidence/logs/Results.lean` 등 자동 생성 검사용 파일은 제외했다.

| 범위 | 상속 모듈 / 정리 | 추가 모듈 / 정리 | 합집합 모듈 / 정리 |
|---|---:|---:|---:|
| Q | 37 / 280 | 13 / 63 | 50 / 343 |
| R | 50 / 343 | 7 / 55 | 57 / 398 |
| F (별도) | 80 / 537 | 10 / 71 | 90 / 608 |
| R ∪ F | 교집합 36 / 271 | — | **111 / 735** |

R이 Q 전부를 바이트 그대로 상속한다. 따라서 신작 두 개의 순증은 **118**, Q ∪ R은 **398**이다. 735는 R과 F의 원본 소스 합집합이고, 이 프로젝트의 새 정리 수나 하나의 Lean 환경에서 재빌드한 수가 아니다.

18개 내포 자료 전체에서는 `evidence/`를 제외한 Lean 파일의 서로 다른 해시가 332개다. **한정명만으로 전체 고유 정리 수를 단정하지 않았다.** 예: `Mutable.exact`는 `RCC-RSI-Control-d3f335c/lean/Mutable.lean:133`에서 덮개 문제, `RCC-RSI-Mutable-Trust/lean/Maximal.lean:42`에서 실제 갱신법 문제다. 반대로 같은 내용을 다른 버전으로 옮긴 모듈도 있다. 공개 v1.0.0–v1.8.0 열 개 소스 릴리스의 직접 Lean 항목이 모두 v1.8.0의 같은 경로에 같은 바이트로 들어 있다. 이전 릴리스를 더하지 않았다.

## 2. 두 신작의 정확한 전제

행 번호는 **해당 원본 폴더** 기준이다. Q/R은 `lean/` 아래 파일이다.

| 모듈·원문 행 | 확인한 명제 및 적용 한계 |
|---|---|
| Q Drain:6–53, Operational:6–11,69–87 | `Drain.Machine.exact`와 `Drain.Machine.operational`: 이력 정책의 존재 ⇔ 남은 시간·피해를 각각의 숨은 상태와 묶은 게임. 살아 있으면 전이가 하나 이상, 모든 전이는 허가·양의 시간·경로별 한도 충족. 종료 뒤에도 유휴 전이가 안전해야 한다. 행동별 보고가 이미 가능하다. |
| Q Splice:10–32,65–76, Response:22–29,45–49 | `Drain.splice`, `Drain.interfaceIff`, `Drain.jointAccount`: 정상 경로의 어떤 시점에서든 한 번 지속되는 중단 요청. 정상부의 하향 조건·잔여 가족의 포함관계·예산 단조성 아래, 달성 가능한 영역과 **각 신호에서 공통인 후속 정책**을 동시에 요구한다. 앞·뒤 손실은 같은 한도에서 차감된다. |
| Q Response:54–69,78,96,112,121 | `Drain.required/bad/short/twoTicks`: 두 후보가 있고 틀린 단독 해제가 불가능한 예. 먼저 탐지해야 하며, 구별 없는 센서는 어떤 유한 기한에도 실패한다. 참 센서도 1틱은 부족하고 2틱이면 된다. 이미 **시간을 쓰는 관측 행동** 반례다. |
| Q ScheduleTail:4–11, Actuation:5–15,113–114, FrontierQ:4–9,34–41 | `Drain.Queue.machineLaw`, `frontier`: 보고가 Unit인 특수 기계의 물리 게임 ⇔ 공통 명령열. 공통 처리 비용 1, 개별 비용 0. 끝난 경로는 이후 명령의 비용도 무시한다. 일반 기계 전체의 닫힌식이 아니다. |
| Q Obstructions:19–20,75–77, Tight:11–13 | `Drain.Queue.finiteCore/tight`: 중복 없는 경로 목록에서 경로별 한 사례씩 고른 부분가족으로 충분하다. 길이 N에서 N−1틱 반례가 날카롭다. N=3이면 모든 쌍은 가능해도 전체는 불가능하다. |
| Q Rate:21–31, ReleaseQ:46–64 | `Drain.Rate.certified`: 이 두 경로 예제에서 모든 g에 대해 4(g+1)≤T(g), r≥3, D≥3, (태그 또는 D+H≥6)이 동시에 필요충분하다. r·g는 잔여 의무를 만들지 않는 누적 허용량이지 일반 수리 속도가 아니다. |
| Q Codebook:6–10,26–29,42–56,121–122 | `Drain.Code.optimal`: 서로 다른 N>0개 중 한 경로만 수요 B, 최대 K>0개 코드워드를 처음부터 선택 가능. 최소 시간은 ⌈N/K⌉·[B−H]₊+min(B,H). N=8, B=3, H=1이고 K=1,2,4,8이면 17,9,5,3이다. |
| R Revelation:2–10,18–47,68–69,81–82 | `Reveal.Tree.swap/leading/normalize`: 고정된 **같은** 후속 트리에서 개별 처리를 공통 처리로 앞당길 수 있다. 교환 자체에는 단순 잎 가정이 없다. `normalize`는 경로마다 충분한 틱을 요구한다. |
| R Execution:4–24,71–72, Debt:61,84–86,105–107, CutsR:8–24,37,73–81 | `Reveal.Tree.physical/optimum/obstruction`: 관측 이력 정책 ⇔ 재귀 승리. 균일 수요·각 잎 식별자 최대 1회일 때 최소 경로 길이와 공통 처리 후 모든 컷의 비양수 초과량으로 판정. 반복 잎이면 필요성이 깨진다(`repeated`). |
| R Delay:4–15,67–70,85–87, Balance:89–96, Results:5–20,27–34 | `Reveal.Delay.exactCode`: 1≤K≤N, w틱 뒤 단일 기호, 이후 p틱인 모형에서 균형 묶음이 최적. `exampleLate`는 5+6=11, `lateEight`는 5+2=7, `spread`는 특정 1·3·5 분기 트리에서 5+1=6. **모든 비동시 전송 중 6이 최적**이라고 말한 것은 아니다. |

## 3. 요청한 열 가지 접점과 중복 판정

| 항목 | 기존 Lean 근거 | 결합 시 남는 구별 |
|---|---|---|
| ① 재귀 고장 생성·이동 | F `lean/Load.lean:35–56,87–89`의 `DriftGuard.Pulse.peakEq/exactTest`; `lean/Refute.lean:8,28`의 `rectangle/copies` | 이동 후 신규 고장, 이후 포화 차감이다. 부분집합 질량은 역상 등식이 있어야 한다. 임의 복제나 센서별 상관관계까지 자동 보존하지 않는다. |
| ② 복구·불변식 | F `lean/Profile.lean:35–55,130–139`의 `DriftGuard.Game.fixed/design`; `lean/ClosureLaw.lean:75–85,104–115`의 `Design.law/main/sharp`; `lean/Refute.lean:44–48`의 `surge` | 수리 직전 최대치와 안정상태를 모두 검사하는 것은 이미 증명했다. 새 비교는 **정지·복구 순서가 바뀔 때** 남은 서비스 기회까지 달라지는지다. |
| ③ 검증 인프라 교체 | F `base/AuthorityFree.lean:43–59,104–107`의 `Replace.Plant.characterization/halt`, `base/Swap.lean:69,97`의 `Replace.Swap.rotating/tight`; Mutable-Trust `lean/Handoff.lean:70–72`의 `Mutable.Window.frontier` | 각 부품의 퇴역과 명령 효력은 공존할 수 있다. 교체 지연별 보유 폭은 별도 제약이다. 종료 뒤 신호가 남는지는 이와 독립적으로 모델링해야 한다. |
| ④ 인간 최종 권한 | Q `base/Control.lean:40–45,56,100–102`의 `Human.Plant.law/stops`, `base/Stop.lean:51–52,80–83`의 `Human.exactBudget/byDeadline` | 정지 명령이 실제로 주어진 상태의 시간·손실 상계와 사람 의도 전달·승인 주체의 진정성은 다르다. |
| ⑤ 물리 실행 경계 | Q `base/Coverage.lean:16–29,73–74`의 `Coverage.Covers.transfer`; F `base/JointShield.lean:91–93`의 `Shield.Demo.stateOnlyFails` | 도착 상태가 같아도 전이 중 금지 효과가 다를 수 있다. 실물로 옮기려면 경로·중단·권한·손실·시계 대응이 필요하다. |
| ⑥ 적대 연합·공동 거부 | Q `base/Coalition.lean:18,34,56`의 `Team.Coalition.reliable/rotatingOne/allCollude`; F `base/Refusal.lean:36–54,105–109`의 `Refusal.Game.exactLaw/trap`; `base/Engine.lean:92`의 `Refusal.Engine.iffBackup` | 가용성은 정확도와 별개다. 거부가 모든 행동에서 제자리 전이를 강제할 수 있으면 관측 비트만 늘려서는 진전을 복구하지 못한다. |
| ⑦ 내생 불안정 | Endogenous `lean/Linear.lean:13–23,43–53`의 `Endo.Params.blackout/progress`, `lean/Intervention.lean:14–27`의 `Endo.Robust.mainIff` | 이 선형 규칙에서는 d>0이면 miss·d<cost가 진전 기준이다. 공동 디코더·실행·사후 충격도 이미 결합됐다. 외부 실행 정리 때 행동이 미래 관측을 바꾸는지와는 별개다. |
| ⑧ 잔여 실행 | Q `base/Residual.lean:66–67,104–120`의 `Residual.sameTraces/arbitrarilyLate/exact/hidden`, `lean/ReleaseQ.lean:37–41`의 `Drain.Queue.noBoundInGeneral` | 같은 사영 이력과 내부 종료가 외부 종료를 함의하지 않는다는 반례가 이미 있다. |
| ⑨ 부분 관측 | P `fidelity/lean/RCCAlignment.lean:44–54,69–70,94–96`의 `RCC.Fidelity.validityBoundary/pairwiseNotEnough`; X `proof/Observable.lean:12–19`의 `Cross.observationIff`, `proof/Hidden.lean:51–57`의 `Cross.Hidden.incompatible` | 구별 불가능한 상태에서 필요한 것은 동일한 정답이 아니라 **공통 유효 선택**이다. 동적 결합이면 후속 정책 전체가 그 선택이다. |
| ⑩ 재귀 자기수정 | Mutable-Trust `lean/Amend.lean:43–46`의 `Mutable.allEdits`, `lean/Maximal.lean:7–11,24–26,42–44`의 `Mutable.unfoldCore/criterion/exact`; P `endogenous/lean/EOrigin.lean:20–34`의 `RCC17.Origin.noNew/recursiveClosure` | 설치된 수정 규칙이 허용하는 **모든** 갱신이 안전해야 한다. 같은 관측·같은 난수의 재계산은 구별을 늘리지 않는다. 행동으로 실제 관측 관계가 바뀌면 이 결론의 전제가 달라진다. |

## 4. 결합을 검증할 때 먼저 빼야 할 것

1. **정보 경계의 직접 환원.** Q의 `W,k`를 고정하고 세계를 `(z,s,h)` 중 `Drain.worlds`를 만족하는 것으로 잡는다. 관측은 z, 선택은 **정책 전체** p, 유효성은 `R.good p s h`다. 그러면 `Drain.splice` 우변 후반부는 `RCC.Fidelity.validityBoundary`의 정책 존재 조건과 동치다. 즉 모든 허용 영역마다 어떤 신호의 공통 후속 정책이 없다면 불가능하다. 허용 영역 자체가 없는 경우도 별도로 구별한다. 첫 행동별로 각 세계에 서로 다른 미래 계획을 허용하면 충분조건이 되지 않는다. 이는 **수기 환원**으로, 별도의 우선권 주장이 아니다.
2. **행동에 따른 정보 변화.** P `endogenous/lean/EProbe.lean:7–27`의 `RCC17.Probe.bellman`은 고정 세계에서 비파괴 질의, `EChoice.lean:6–20,51–52`의 `RCC17.Game.finiteMenu`는 행동에 따른 후속 정보 상태를 포함한다. Q `base/Causal.lean:4–8,24–35,82,123–126`의 `RCCGeneral.causalIff/commonAction`도 이미 행동 뒤에 분기한다. 그러나 R의 `swap`은 비교하는 두 행동 뒤에 **같은 t**를 받는다. 서로 다른 t₁,t₂로 바꾸면 그 증명은 바로 적용되지 않는다. 이것만으로 반례가 되는 것은 아니며, 공통 처리 뒤에 잃은 정보 때문에 실제로 이길 수 없음을 추가로 보여야 한다.
3. **공동 인증.** X `proof/Unified.lean:12–30,62–64,103–106`의 `Cross.Unified.joint/transfer`는 중첩 조건 및 참조계 분기 조건 아래 갱신·거부 게임·실행 추적을 동일한 선택자로 묶었다. `proof/Stress.lean:69–71`의 `combined`는 백업 유무로 성패가 갈린다. 서로 다른 정책으로 각각 가능한 계약을 논리곱만 하거나, 기존 세 계약을 다시 적는 것은 충분하지 않다.
4. **수리율과 지속 가능 속도.** F `lean/ExamplePlant.lean:24–43`, `lean/Repair.lean:47–53`의 `DriftGuard.Alternating.Param.optimum`은 이미 교대 모형에서 a≤수리량, 2a+1≤상시 폭, 2(a+일시 고장)+1≤인계 폭, 6+2a≤성장 기울기, 비용=0, 모든 g에서 4(g+1)≤기한을 묶었다. X `artifacts/RCC-Lua-Handoff.zip!src/Capability/Delay.lean:23,42,49,57`의 `Human.Boundary.maxFlow` 등도 t+1≤d, q≤m 아래 r≤min(v,⌊(m−q)/(t+1)⌋)와 초과 시점까지 다룬다. 이는 해당 상수 흐름 모형의 식이다.
5. **자기개선 인프라.** P `sustainable/lean/VResource.lean:3–6,117–123`, `VEnd.lean:7–14,23–27`의 `RCC18.EndToEnd.frontier`는 완전 경로 등의 가정 아래 힌트, 비트·기회 공급의 지속 하한률, Lp≤qP를 요구한다. `VFeedback.lean:5–15,98–111,143–164,172–196`의 `RCC18.Feedback.frontier/unlimited/exponential/obstruction/greedyFails`는 증가하는 다음 틱 서비스에서 무제한 가속 가능성, 독립 선형 공급 제약, 단조성 없는 탐욕의 실패까지 다룬다. 관측 또는 수리로 **같은 틱을 소비**할 때의 도달 가능 영역과, 최악의 중간 정지 의무를 추가한 속도는 이 정리의 자동 결론이 아니다.

## 5. 그 밖의 선행 자료 대조

위 표와 다음 항목을 합쳐 인계된 18종을 모두 다룬다. 중첩 원본과 릴리스를 새 패키지로 올리지 않는다.

- RCC-Lean-Assumption-Audit `rcc-lean/RCCPremises.lean:78`의 `RCC.Audit.fourDoNotForceFailure`, RCC-Four-Only `MenuCriterion.lean:19`·`ChangingViews.lean:122`의 `RCC.FourCheck.menuCriterion`·`RCC.FourCheck.Menu.orderSeparation`: 네 조건의 존재만으로 개별 과제 실패가 나오지 않는다. 질의와 관측 선택 순서를 명시해야 한다.
- RCC-Contribution-Study `rcc-contribution-study/RCCAdoption.lean:123`의 `RCC.REVAS.fullRepair_iff`는 이득과 위해의 관측 분리 문제다. 여기의 repair는 **출력 채택 복구**이지 물리적 센서 수리가 아니다. RCC-Observer `Observer.lean:86`의 `RCC.Observer.obstructionIff`는 정보 부재와 실행 용량 부족을 분리한다.
- RCC-Embedding `Feedback.lean:166`의 `RCC.Embedding.Feedback.cutMatters`와 RCC-Sync `PhysicalBoundary.lean:116–122`의 `RCC.Sync.Physical.sideThreshold`: 관측 시점과 보조 라벨의 개수는 서로 다르다. 라벨을 구성했다고 제시간에 전송 가능한 것은 아니다.
- RCC-Adversarial-v1.0-v1.8 `lean/Causality.lean:103`의 `Challenge.Clock.scalarSumNotEnough` 및 RCC-CrossVerification-1837 `lean/EndToEnd.lean:28–39`의 `Cross.Final.selector`: 총량 부등식과 인과적 구현의 차이, 여유분과 부호화 가정이 있는 구성은 선행한다.
- RCC-Minimum-Trust-2c4a9af `lean/Drain.lean:103`의 `Drain.deadline`은 임대 만료·잔량 정리 시간이다. 같은 파일명인 Q의 `Drain.lean`과 혼합하면 안 된다. `lean/Adaptive.lean:156`의 `Trust.Feedback.noGain`은 그 프로토콜에서만 적응의 무이득이다.
- RCC-Observers-Review-9a750ac `lean/Fusion.lean:199`의 `Joint.Arena.growthAuditLaw`, RCC-RSI-Control-d3f335c `lean/DesignCut.lean:125`의 `Lifecycle.Plant.jointCut`은 관측·효과와 같은 설계 선택의 비용을 연결한다. RCC-RSI-Coverage-01feeaf `Coverage.lean:73`·`Residual.lean:116`은 Q의 해당 base와 같다.
- RCC-RSI-Observer-Obligations `lean/Frontier.lean:73`·`lean/Interlock.lean:195`의 `Drift.joint`·`Drift.Loop.boundary`는 진전 여유·피해 잔액에 관측 분리·실행 가능성을 결합한다.
- 인접 자료: RCC-Control-Lab-Review `proof/Algorithm.lean:83`·`proof/Minimum.lean:101`의 `Audit.Table.correct/bitPrice`는 유한 정보 게임의 결정과 비트 가격을 다룬다. RCC-Matched-Control-20261230 `Shutdown.tla:6–23`은 본체·위임 정지·전이 효과를 별도로 검사한다. RCC-RSI-Quiescence-Cover `lean/Cover.lean:79,130,334`의 `Drain.Cover.reduce/whole/next`는 최대 t개 동시 활성인 **초기 신뢰 코드**의 덮개 환원, K≤t 무이득과 K=t+1 경계를 다룬다. 단일 활성 가정을 푸는 것만으로도 신규라는 주장은 성립하지 않는다.

## 재현

아래 첫 명령은 ZIP 하나만 필요하다. 두 번째 명령은 인계 폴더 옆의 전체 로컬 연구 트리가 있어야 한다. 기본 Python 3.9+ 이외에 필요한 패키지가 없다. `evidence.json`은 첫 실행 결과, `evidence.local.json`은 둘째 결과다.

```sh
python3 verify_archive.py /path/to/research.zip
python3 verify_archive.py /path/to/research.zip --siblings /path/to/shared-root
```

이 문서는 원문 대조 및 선행 범위 감사다. 정리의 의미가 같다는 자동 판정, 실물 관측 경로의 신뢰성, 외부 문헌 최초성은 검증 대상이 아니다.
