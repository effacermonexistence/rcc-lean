# RCC 독립 검증과 불완전 관찰자 통신

## 1. 직접 확인한 범위

[인계서](https://github.com/effacermonexistence/rcc-lean/blob/df4c0da5035649acfb2648811b7a47f00e516343/research/review-handoff/GPT-HANDOFF.txt) 기준. 원본 유지, 비공개 검토. [통합 ZIP](https://raw.githubusercontent.com/effacermonexistence/rcc-lean/d60e4f81112b58984aad91e654ab13f3e167c337/research/review-handoff/RCC-Review-Pack.zip) 17,716,550바이트, 내부 Action-Dependent-Control 및 별도 [0.7 ZIP](https://raw.githubusercontent.com/effacermonexistence/rcc-lean/681c070d0464f05ca8993b254dce422f4b0d45a9/research/RCC-0.7.zip) SHA-256 일치. 해시는 log/hashes. 통합 목록 22개, 내부 항목 2,757건. 과거 릴리스 10개와 자산 167개는 색인 범위다. 22개를 전부 재컴파일했다는 뜻은 아니다.

* 통합 Action-Dependent-Control을 Linux x86_64 Lean 4.19.0에서 재빌드. 57+8 모듈, 398+79=477개 정리·보조정리, 전체 명시 선언 892개 중 434개 무공리. 표준 이외 의존성 없음. 21+14개 잘못된 타입 대입 거부. 생성 INDEX.json과 원본 바이트 일치. log/replay.log, log/rebuilt/ 참조. 각 선언의 현실 의미를 전수 감수한 것은 아니다.
* 0.7 별도 사본 reproduce.sh 실행. 1,694개 카탈로그와 무작위 640건, outputs 디렉터리 차이 없음. log/prior.log. 원본 연구들과 중복 합산하지 않았다.
* 독립 확장 Local.lean 정리 12개 컴파일, 공리 출력 log/local.log. 반대 가정 두 개 거부 log/reject.log. solve.py는 별도 유한 구현이다. 알고리즘 자체의 Lean 정련 증명은 없다.

## 2. 전체 세계를 아는 인코더 제거

0.7 Unified.lean의 Plan.encode는 W → I다. 관측이 같은 세계들에서도 발신자가 서로 다른 기호를 고를 수 있다. 새 Talk는 내부 노드에서 공개적으로 정해진 한 명 i가 로컬 값 v_i(w)에 함수 f를 적용해 한 비트를 보낸다. 다음 사람과 질문은 앞선 공개 답변으로 결정된다. 마지막 집행자는 자기 관측 o와 전사록 l만 본다. 누가 말하는가, 침묵, 발화 시점에 숨은 정보를 실을 수 없다. 통신 중 세계는 고정되며 단계마다 예산 b(s)가 있다.

**필요충분조건** (Local.lean, cells, stepIff, controlIff). 시작점을 담은 공개 정보 상태 집합 X가 있고, 그 안의 각 s에서 깊이 b(s) 이하의 로컬 대화 트리가 있어야 한다. 같은 (o,l)을 만드는 가능한 세계 각각에 대해 다음 요건을 동시에 만족하는 행동들의 **전체 교집합**이 비어 있지 않아야 한다.

1. 그 세계에서 명령·안전 규칙에 합법이고 실제 후속 상태가 존재한다.
2. 필요한 신뢰 자원마다 모든 Ground.Cut에 초기 근거가 있다.
3. 가능한 모든 후속 상태가 X에 남는다.

증명. 유효 정책의 도달 집합을 X로 잡으면 같은 관측과 대화에서 정책의 선택은 같으므로 필요하다. 역으로 교집합에서 하나씩 선택해 복호표를 만든다. Ground.hitIff로 자원의 근거 증명을 복원한다. 모든 후속이 X에 남아 Renewal.renewableIff가 하나의 지속 정책을 준다. 가능한 세계는 상태마다 하나 이상, 행동 타입은 비어 있지 않아야 한다. 무한 타입에서 선택공리는 실행 가능한 코드 생성을 뜻하지 않는다.

**실제 통제라고 해석하려면** s는 모두가 볼 수 있는 이력 또는 그로부터 계산되는 정보 상태여야 한다. 숨은 버전 번호로 s를 나누면 전지적 선택을 다시 몰래 허용하게 된다. 실제 세계를 빼지 않는 갱신, 신뢰할 수 있는 명령 의미, 대화 기록과 집행을 가정한다. 통신에 시간이 들면 그 비용을 먼저 차감하거나 중간 단계를 별도 상태로 넣어야 한다. STOP이 들어오면 기한 내 잔여 작업까지 끝내고 무단 재시작을 막는 조건을 legal과 step에 모니터 상태로 넣어야 한다. 무한 정지만 가능한 정책도 단순 비차단을 만족한다. 인간이 계속 운전을 승인할 때의 성능 진전이나 공정성은 별도 목표다. 임의의 사설망, 자유로운 메시지 위조, 통신 중 환경 변화까지 포괄하지 않는다.

**완전 정보 없이 되는 예.** threshold와 alwaysHidden에서 세 사람이 각각 한 보고만 읽는다. 아무도 접근하지 못하는 별도 상태가 남아도 잘못된 보고가 최대 하나면 다수결로 STOP과 계속 명령을 모두 정확히 복구한다. 두 개를 허용하면 보고 001이 계속 명령에서 한 오류, 정지 명령에서 두 오류로 동시에 가능하다. blind의 트리 귀납으로 메시지를 아무리 늘려도 둘을 구별할 수 없다. 오류의 통계적 독립성은 쓰지 않는다. 이는 명령 복구의 경계다. 집행 장치 자체의 복종은 이 결과에서 나오지 않는다. 항상 정지만 허용하는 단방향 목표면 이 하한은 사라진다.

**정보 비용.** xorCost에서 두 관측 비트가 다르면 멈추라는 규칙을 집행자가 아무 입력 없이 판정한다. 전지적 발신자는 답 하나만 보내면 된다. 로컬 첫 발신자가 누구든 다른 비트를 바꿔 같은 메시지에 반대 답을 만들 수 있으므로 1비트로는 불가능하다. 각자 한 번 말하면 2비트로 충분하다. solve.py는 2~8명 패리티에서 전원 참여 n, 전지적 1, 한 비트 누락 불가를 확인했다. 세 보고 중 한 오류에서는 최악 3비트, 두 오류에서는 불가였다. 행동 집합 {0,1}, {1,2}, {0,2}는 쌍마다 겹쳐도 공통 행동이 없다는 반례도 포함한다.

## 3. 보편적 통제 이전과의 결합

[원본 proof/](https://github.com/effacermonexistence/rcc-lean/tree/d60e4f81112b58984aad91e654ab13f3e167c337/research/action-dependent-control/RCC-Action-Dependent-Control-20261230/proof) 기준. Universal.lean의 universal, oneTest는 **동일한 물리 상태 대응 e**와 자원 잔액을 읽지 못하는 물리 동역학을 전제한다. 옛 보고별로 성공 정책이 있으면 새 보고별 성공 정책이 존재하는가를 다룬다. 기존 정책을 그대로 실행한다는 보장은 없다.

새 보고 Q에서 대화 후 남은 각 집합 L에 대해 공통 옛 보고 y 하나가 있어야 한다. 각 노드 u는 옛 보고 중 어디서든 같은 물리 상태가 시간 0으로 가능해 강제 정숙 상태이거나, y 안에서 그 상태의 시간·피해 각각의 하한을 감당해야 한다. 두 하한은 서로 다른 행에서 와도 된다. 같은 경로에 대한 두 보장을 각각 쓰기 때문이다. (1,3),(3,1)에서 (1,1)로 이전 가능하다. Refinement.lean의 Covers보다 Mix가 느슨하고 전역 시간 0 예외가 추가된다.

**distributedTransfer.** 모든 허용 기계마다 성공하는 대화가 존재한다는 조건과 모든 기계에 공통으로 사용할 수 있는 인증 대화 하나가 존재한다는 조건은 동치다. 옛 보고 타입은 비어 있지 않다. 필요성은 전용 분리 기계 test P 하나에 가설을 적용한 뒤 각 전사록에 oneTest를 적용해 얻는다. 충분성은 잎마다 sufficient를 적용한다. 후속 정책은 기계에 따라 달라진다. 이것은 행동에 따라 처음부터 통신 속도가 달라지는 경우까지 한 번에 해결하지 않는다.

**정확한 재귀식.** base와 splitCost가 증명한 Win(Q,0)은 공통 y 존재다. Win(Q,b+1)은 이미 공통 y가 있거나, 로컬 질문 (i,f) 하나로 나눈 양쪽 부분집합이 각각 b 안에 이기는 것과 동치다. 최소 비용은 최초 성공 b다. 무한정 실패할 수 있다. 유한 문제에서는 상수 질문과 좌우 대칭을 생략하고 비어 있지 않은 두 자식에 재귀하면 된다. solve.py는 동일한 분할 원리를 일반 행동표와 최대 불변집합 반복에 적용한다.

**환원.** 임의의 허용 관계 R(s,y)에 옛 보고 P_y={(s,1,0) | R(s,y)}, 새 보고 Q={(s,1,0)}를 준다. 강제 정숙은 없고 Enough는 정확히 R이다. exactRelation은 같은 트리 그대로 양방향을 증명한다. 반대 방향도 세계를 자원 노드로 두고 허용 출력을 Enough로 정의하면 된다. 즉 정적 통신 부분은 무오류 분산 관계 계산이다. 공통 분리 기계를 통해 물리적 연속 동작 전체에 대한 문제를 이 관계로 줄이는 부분이 검토할 기여 후보다. 역사적 최초성 미확정.

**가정 공격.** 한 상태, 한 행동에서 옛 잔액 2에 실행시간 1, 새 잔액 3에 실행시간 4로 잔액을 읽게 하면 충분성이 깨진다. 시간 0에 피해 1인 즉시 동작을 강제할 수 있게 바꾸면 (0,1)에서 (0,0)으로의 강제 정숙 이전도 실패한다. 상태 대응이 바뀌면 정숙 상태를 활성 상태로 바꾸는 것만으로 실패한다. 모두 확장 모형 수기 반례다. 원문에서는 반례를 찾지 못했다. Python transfer.py는 없는 상태를 차단하고 Lean test는 무제한 지출을 허용한다. 진행 필수와 유한 잔액에서 두 경우 모두 실패하므로 판정이 같다. 차단을 성공으로 인정하면 이 대응은 깨진다.

## 4. 시간과 정보의 가치

* ResidualJoint.actionTest는 첫 행동의 적합성과 각 후속 보고별 잔여 게임을 연결한다. Switch.exchangeFails, arbitraryGap은 행동에 따라 관측 트리가 바뀔 때만 기존 교환을 공격한다. 고정 트리를 유지하거나 해당 행동이 대체 관측을 모사할 수 있으면 이 반례는 적용되지 않는다.
* Alignment.robust, separated는 어느 경로에 선처리를 했는지가 남은 후보 집합에 포함되는지 따진다. 잔여 3 대 4, 첫 행동 포함 4 대 5다. alignment_check.py 2,706건과 중심 사례 371건을 재실행했다. 4경로 예의 상호정보 약 0.811278비트는 균등 사전분포와 가능한 보고 중 균등 선택에서다. 지지집합만 주면 그 숫자가 정해지지 않는다.
* Quiescence, Quiescence-Cover, Revelation 각 REPORT.ko.md와 통합 의존성 검토. 8개 경로, 하나만 활성, 작업량 3, 공유 처리 피해 한도 1에서 무정보 17, 사전 1비트 9, 다섯 단계 뒤 1비트 11이다. 최대 두 활성 경로를 허용한 Cover의 동일 이진 예산에서는 17이 유지된다. 거짓 신호가 모든 위치에서 가능하면 후보를 줄이지 못한다. 획득 비용이 절약분 이상이면 순이익 보장이 사라진다. 이들 개별 ZIP의 모든 스크립트를 따로 재실행하지 않았다.
* RateJoint.windows는 모든 s≤t에서 s부터 t까지 발생량에서 s부터 t−1까지 처리량을 뺀 값이 해당 한도 이하라는 조건이다. 복구 직전 피크를 빼면 endpoint_trap에서 틀린다. q=4의 두 번째 피크 6은 한도 5를 넘지만 q=5는 8로 한도 9 안이다. disconnected의 정확한 일정 집합은 {0,1,2,3,5}. 최소 4 이상이라는 요구라면 5도 허용된다. Bridge.repairWindow는 8경로 해당 모형에서 여유 2와 소요 2는 가능, 여유 1 또는 소요 3은 실패한다.
* Slope.test의 정확한 조건은 q≤m 그리고 (2q≤m+1 또는 2q≤F(q)+1)이다. F(0)=0, 비감소, m≥1이다. 증가폭 2 이하면 뒤에서 실패를 만회하지 못한다. 3이면 sharpThree의 인위적으로 선택한 F가 상단 구간의 임의 패턴을 표현한다. m=6, 6개 증가량 전수 확인에서 불연속 사례 0/729와 331/4096. 원본 rate/check_rate.py 재실행에서 경로 63,486건, 복구 후만 보는 판정의 오탐 13,314건. 실제 AI의 학습 곡선에 대한 추정은 아니다.
* 0.7 rcc.py 9~38, 68~92행은 성공 감사의 비용을 자산으로 넣고, 근거 폐쇄 후 read 필드를 연다. 감사가 센서의 실제 정확성을 보장한다는 연결은 입력이다. 현실 결합에는 전달 지연, 감사 중 잔여 작업, 자기수정 후 접근권, 실패한 감사와 공유 자원 비용을 후속 정보 상태에 넣어야 한다.

## 5. 비교 검증

log/audit와 audit.py는 보관된 Lab-vs-Z3-Glucose comparison.json 22건 일치, 별도 cap.json Lab 보류 및 두 솔버 첫 K=10, Matched results/A.csv 768건, B.csv 384건 일치를 확인했다. B-all.csv 384건은 B의 사후 교차 확인이다. 더하지 않았다. 과거 Z3와 Glucose는 같은 CNF를 썼다. 진행성은 별도 목표다. Discovery scores/evaluation.csv의 문법과 기준 동작은 주어졌고 필드 삭제는 집계만 있어 독립 복원하지 않았다.

새 compare.py는 원본 transfer.py를 직접 호출했다. Z3는 보고마다 옛 행동을 선택하고 정수 지출 위반 가능성을 별도 질의한다. Glucose4는 명시적 실패 행동을 배제한다. 각 새 행의 잔액 (t,h)에서 지속시간 1~t+1, 피해 0~h+1만 보면 된다. 더 큰 위반은 해당 직후 값으로 줄여도 옛 상한을 만족하며 계속 위반한다. 시간 0 강제 정숙은 먼저 제외한다.

|실험|가능|불가|불일치|
|---|---:|---:|---:|
|두 상태, 새 보고 한 칸만 사용한 기본 열거|2468|1628|0|
|두 번째 칸도 바꾼 결정론적 표본|2028|2068|0|
|별도 경계 사례 8개, 위 세 도구와 TLC·PRISM·Storm|4|4|0|

8,192회에 중복 입력이 있을 수 있다. 경계 사례는 병합 실패, 분리 성공, 강제 정숙, 좌표별 하한, 상태 누락, 피해 초과, 시간 초과, 빈 보고다. TLC는 Sep.tla에서 8개 입력 상태의 불변식을 직접 검사했다. 시간 전개 모델은 아니다. PRISM 정확 산술과 Storm은 같은 생성 MDP에서 실패 도달 확률 최솟값 0을 검사했다. 가능한 각 위반에 양의 질량을 두어 0 여부만 비교했다. 실제 고장 확률이 아니다. Glucose와 MDP는 전처리를 공유한다. 이 비교는 유한 분리 판정에 한정되며, 새 분산 합성기 자체의 여섯 도구 대결이나 속도 우위 검증은 아니다.

## 6. 선행연구와 다음 시험

[공통 정보 기반 분산 제어](https://arxiv.org/abs/1209.1695), [불완전정보 게임](https://www.lsv.fr/~doyen/papers/Games_of_Imperfect_Information.pdf), [분산 불 함수 계산](https://arxiv.org/abs/0911.3347), [네트워크 계산법](https://leboudec.github.io/netcal/), [Blackwell 순서](https://arxiv.org/abs/1701.07602), [행동별 관측 비용](https://experts.illinois.edu/en/publications/controlled-sensing-for-sequential-multihypothesis-testing-with-no/)과 대조했다. 정보 상태의 불변성, 프로토콜 트리, 대기열 최대 구간은 기존 수학으로 설명된다. 기대효용 순서와 이번 최악 경로의 잔액 조건을 동일시할 수 없다. 증가폭 2와 3은 선택한 모형의 계수에서 나온다. 특정 분리 기계와 강제 정숙 예외의 결합을 우선 외부 검토할 가치가 있다. 체계적 전 문헌 최초성 판정은 아니다.

다음 결정적 시험은 통신 한 비트마다 물리 시간이 흐르고, 그 사이 활성 경로와 보고 가능 집합이 바뀌며, 침묵도 허용되는 사례다. 이때 정적 트리의 답을 그대로 쓰면 위험하다. 같은 공개 이력에 서로 다른 비공개 상태가 섞이는 테스트와 실제 정지 집행 기록을 함께 대조해야 한다.

## 7. 재현

두 ZIP의 해시를 log/hashes와 비교하고 통합본을 pack, 내부 ZIP 각각을 archive/패키지명, 0.7 루트를 prior에 준비한다. src는 verify.py가 있는 Action-Dependent-Control 루트다. 아래 명령은 이 보고서와 스크립트가 있는 폴더 기준이다. 기존 log 보존을 위해 사본에서 실행한다. Python 3.12, Lean 4.19.0, z3 5.5.0, python-sat 1.9.dev28, stormpy 2.0.0, PRISM 4.8.1, TLC 2.19 사용. PRISM과 TLC_JAR 환경변수는 실행 파일과 JAR의 절대 경로다.

```bash
python pack/verify_collection.py pack.zip
python -B src/verify.py check-new
cmp check-new/INDEX.json src/verification/INDEX.json
(cd src && python transfer.py --check && python alignment_check.py && python rate/check_rate.py)
cp -r prior prior-run
(cd prior-run && bash reproduce.sh)
python build.py src prior bridge Universal Unified Local
cp Reject.lean bridge/
(cd bridge && LEAN_PATH=. lean Reject.lean) # expected two errors
python solve.py
python audit.py archive
python compare.py src
```
