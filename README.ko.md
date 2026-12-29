# RCC (Recursive Collapse Constraint)

[English](README.md) · **한국어** · [简体中文](README.zh-CN.md) · [日本語](README.ja.md) · [Français](README.fr.md)

**자신이 속한 시스템을 그 안에서 관찰하는 사람이나 AI는 어디까지 알 수 있을까?** RCC는 이런 관찰자의 추론에 어떤 한계가 생기는지 다루는 이론이다.

> 판단 시점에 쓸 수 있는 모든 정보를 합쳐도 두 상황이 똑같이 보이는데 정답은 서로 다르다면, 그 정보만으로 두 상황에서 모두 정답을 보장할 수는 없다.

**Ben Bae** (OmarAGI) · **Lua** (AI 협업자) · [기술 보고서 v1.4.0 · 영문 PDF](paper/rcc.pdf) · [이론 해설](RCC.ko.md) · [검증 방법](REPRODUCE.md)

## v1.8.0 · 검증된 자기개선의 최대 지속 속도

고정된 트리에서는 매 틱마다 한 번씩 판정하기는 불가능해도, 장기 평균은 한 틱당 한 번에 도달할 수 있다. 수신기 상태 수나 선행 읽기 길이를 설계별로 유한하게 제한하면 그 값에 접근할 수 있지만 도달할 수는 없다. 정보원·통신·작업 기회·처리 슬롯의 조건을 명시하고 정확한 최댓값을 구했다.

[Paper · PDF](paper/sustainable.pdf) · [English · A–R](sustainable/README.md) · [한국어](sustainable/KOREAN.md) · [Formal results](sustainable/STATUS.md) · [Prior work](sustainable/PRIOR.md) · [Rebuild](sustainable/BUILD.md) · [Release](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.8.0)

## v1.7.0 · 스스로 개선하고 끝없이 검증할 수 있는가?

외부 정보 없이도 매번 개선을 증명하는 시스템이 있다. 하지만 같은 관측에서 서로 다른 답이 필요한 두 상황을 내부 계산만으로 구별할 수는 없다. 고정된 트리에서 단 하나의 통신 규칙이 모든 마감을 지킬 필요충분조건을, 정답을 구별할 정보와 전달 용량으로 나누어 증명했다.

[English paper](paper/endogenous.pdf) · [한국어 보고서](endogenous/KOREAN.md) · [A–H](endogenous/README.md) · [Lean](endogenous/Joint.lean) · [Review](endogenous/PRIOR.md) · [Counterexamples](endogenous/FALSIFY.md) · [Build](endogenous/BUILD.md) · [v1.7.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.7.0)

## v1.6.0 · 제때 검증하려면 정보가 얼마나 필요한가?

고정 분기 일정에 대한 가중 점근식과 급수 수렴 조건을 Lean 4.37.1에서 Matveev 정리까지 연결해 검증한다. 4.19.0 기본 경로는 이와 별도로 정수 부등식의 유도를 검증한다. 1,000개 원시값의 이진 시험 수는 **20~29개**로 좁혔다. 정확한 최솟값과 역사적 최초성은 미확정이다.

[Paper · PDF](paper/rate.pdf) · [한국어](rate/KOREAN.md) · [Lean](rate/math/VerifiedRate.lean) · [Compiler output](rate/evidence/analytic.txt) · [Build](rate/BUILD.md) · [Priority](rate/PRIOR.md) · [Noise](rate/CHANNELS.md) · [20–29](rate/CUBE.md) · [Release](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.6.0)

관련 증명: [Nairne 수열과 추가 비트가 없는 경우](nairne/Nairne-RCC.ko.md). 가중합 정리는 이 트리에서 추가 비트의 누적량이 감소하지 않는 모든 일정을 다룬다.

## v1.5.0 · 기존 수학으로 환원하고도 무엇이 남았나?

트리 임베딩 문헌에 같은 정수 연산이 있었다. Nairne이 논문에서 물은 초기값 문제는 양의 정수에서는 유계성이 달라지지 않는다고 Lean으로 증명했다. 특정 마감 트리에 필요한 초기 신호 종류 수가 기간에 비례한다는 결과는 손증명이다. 실제 로컬 모델은 전부 보류했다. 최초성은 미확정이다.

[Paper · PDF](paper/stream.pdf) · [한국어](stream/KOREAN.md) · [Prior art](stream/PRIOR.md) · [Proof status](stream/README.md) · [Code](stream/lean/) · [Local experiment](experiments/deadlines/README.md) · [Release](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.5.0)

## v1.4.0 · 개선 속도가 검증 속도보다 빨라질 수 있나?

그럴 수 있다. 한 번의 변경을 검증하는 데 보호 대상 전체를 검사해야 하는 경우가 있다. 정보 전달에도 별도 한계가 있다. 최종 판정 이력 27가지는 5비트로 표현할 수 있지만, 네 번째 마감에 필요한 신호 이력이 18가지라면 4비트의 16가지로는 부족하다. 모든 지능에 병목이 온다는 뜻은 아니다.

[RSI · PDF](paper/rsi.pdf) · [한국어 해설](REPORT.ko.md) · [Theorems 2 & 5](reductions/README.md) · [V(m,d,k)](verification-complexity/README.md) · [Partition costs](partition-separation/README.md) · [RSI model](self-modification/README.md) · [Prior art](prior-art/README.md) · [Falsification](counterexamples/README.md)

## 왜 ‘재귀적 붕괴 제약’인가?

AI가 ‘결제 요청 접수’만 확인했다고 하자. 실제 결제는 성공했을 수도, 실패했을 수도 있다. 그런데 AI가 ‘결제 완료’라고 메모하고 나중에 그 메모를 결제 성공의 증거로 제시한다.

- **재귀(Recursive)**: 이전 답이 다음 판단의 입력으로 돌아온다.
- **붕괴(Collapse)**: 이 사례에서는 근거 없는 추측을 확인된 사실로 채택했다. 우연히 결제가 성공했어도 추론 과정의 문제는 남는다.
- **제약(Constraint)**: 같은 메모를 다시 읽어도 결제 성공과 실패를 구별할 수 없다. 실제 결제 결과를 담은 기록이 들어오면 구별할 수 있다.

그래서 RCC는 최종 답이 맞았는지와 그 답을 채택할 근거가 있었는지를 구분한다.

## 네 가지 기본 조건

| 조건 | 관찰자에게 어떤 의미인가 |
|---|---|
| **내부 불투명성** | 자신이 어떻게 그 답에 도달했는지 내부 작동을 전부 들여다볼 수 없다. |
| **외부 관측의 한계** | 사용 가능한 채널을 통해서도 주변 시스템의 일부만 관측한다. |
| **국소적 관점** | 모든 상황에서 완전하고 안정적이며 신뢰할 수 있는 하나의 전역 관점이 없다. |
| **불확실성 속의 예측 압력** | 증거가 부족해도 판단을 요구받는다. |

[수학적 모형](audit/RCCPremises.lean)에서는 이 조건들을 더 좁게 정의한다. 예를 들어 답변을 요구받아도 ‘모르겠다’고 할 수 있다. 답을 반드시 확정해야 하는 정리에서는 보류가 허용되지 않는다는 전제를 명시한다.

## 하나의 경계 공리

기억, 감각, 도구, 외부 기록 등 관찰자가 **판단 시점까지** 쓸 수 있는 정보를 전부 합친다. 제안하는 단일 공리는 연구 대상인 각 관찰자에 대해 **모든 채널에서 공통으로 구별되지 않는 서로 다른 두 상태**가 존재한다는 것이다. 관찰자마다 그 두 상태는 달라도 된다.

$$
\forall O \in \mathcal{E}\;\; \exists s,t\in S_O:\quad s\ne t\quad\land\quad
\forall i\in I_O,\; V_{O,i}(s)=V_{O,i}(t).
$$

*O*는 관찰자, *I*는 그 관찰자의 채널 집합, *V*는 각 채널의 관측값이다. 두 상태 *s*와 *t*가 구별되지 않을 때 “지금 상태가 *s*인가?”라고 물으면 정답은 다르지만 관찰자가 받는 정보는 같다.

관측 방식을 고정하고 모든 예·아니요 질문과 계산 제한이 없는 수학적 규칙을 허용하면, 이 공리는 전역적 무오류 보장이 불가능하기 위한 [필요충분조건](boundary/lean/Compression.lean#L173)이다. [기존 네 조건에서 이 공리가 따라오지만](boundary/lean/Compression.lean#L165) [역은 성립하지 않는다](boundary/lean/Compression.lean#L116). 정보만으로는 답을 강제로 확정하게 할 수 없기 때문이다. 네 개념을 같은 뜻으로 바꾼 게 아니라, 한 결론을 도출하는 데 필요한 조건을 압축한 것이다.

## v1.3.1 · 실패할 가능성이 계속 남아 있어도 한 번도 틀리지 않을 수 있나?

**그렇다.** 영구적인 면역을 보장할 수 없다는 것과 실제로 실패했다는 것은 다르다. 근본 명제는 네 조건 아래의 구조적 불완전성과 보장의 한계를 다룬다. 붕괴는 정보 제약에서 발생한 구조적 추론 실패의 상위 범주다.

- **Q1**은 어떤 상태를 구별하지 못하는지, **Q2**는 항상 정답을 보장할 수 있는지, **Q3**는 구조적 실패 가능성이 계속 남는지를 묻는다.
- **Q4**는 임의로 늦은 시점의 실패마다 다른 경로를 허용한다. **Q5**는 정책을 고정하고 한 경로에서 무한히 실패하는지 묻는다. **Q6**은 모든 무한 경로에서의 무한 실패다. Q6은 근본 주장이 아니다.
- **Q7**은 명시된 확률법칙에서의 확률 1을 뜻한다. 예외 경로가 존재할 수 있다.

Part 1C §3의 원문 “over open-ended operation, collapse signatures recur”는 징후의 재발에 관한 별도 주장이다. 어떤 실행 범위·탐지기·빈도·확률법칙을 뜻하는지 하나로 확정할 수 없어 원문을 보존하고 해석별로 검증했다.

실제 과거를 전부 보는 이진 예측 모형에서 모든 이진열을 허용하면 같은 ‘항상 0’ 정책으로도 실패가 0회, 임의의 유한 횟수, 무한 횟수인 실행이 모두 가능하다. 모든 결정론적 이력 함수를 허용할 때 **정책마다 무한 실패 경로가 존재할 필요충분조건은 허용 경로 집합이 비가산이라는 것**이다. 개별 경로가 측정 가능한 하나의 고정 확률법칙에서는 **각 정책에서 거의 확실한 재발의 필요충분조건은 개별 경로의 확률이 모두 0이라는 것**이다. Lean으로 증명한 영집합 정리와 확률측도 해석은 구분한다.

[일곱 명제별 판정](scope/README.ko.md) · [영문 분석](scope/README.md) · [실패 횟수](scope/lean/RCCCounts.lean) · [결정론적 조건](scope/lean/RCCRunSize.lean) · [영집합](scope/lean/RCCNullRecurrence.lean) · [85개 사례·대조 항목](scope/COUNTERMODELS.md)

감사한 자료에서 근본 명제의 직접 반례는 확인되지 않았다. 더 강한 해석을 깨는 반례는 실제로 있다. 이 판정이 이론 전체를 증명한 것은 아니다.

## 수학적 결과

### 관찰자가 현재를 완전히 복원할 수 있을까?

가역적인 격자의 각 지점에 두 비트가 있다. 시각 *T*에 바로 옆 지점의 비트 하나를 묻는다. 그때까지 영향을 미칠 수 있었던 과거 정보를 전부 줘도 답을 항상 알아낼 수는 없다. 그런데 *T* ≥ 1이면 **한 단계 뒤에** 관찰자 위치에서 얻은 두 값으로 그때의 비트를 정확히 복원할 수 있다. 하지만 새 시점의 현재 값까지 항상 알아낼 수 있는 것은 아니다. [한 단계 지연 정리](boundary/lean/Neighbor.lean#L86) · [한국어 해설](boundary/README.ko.md)

| 질문 | 명시한 조건에서의 결과 | Lean |
|---|---|---|
| 시스템 안에 있다는 사실만으로 사각지대가 생기나? | 아니다. 환경과 피드백을 주고받는 장치가 동기화된 네 상태를 모두 구별할 수 있다. | [§10](boundary/lean/Feedback.lean#L139) |
| 언제 전파 법칙으로 사각지대를 증명할 수 있나? | 인과 반경 밖의 초기 상태가 독립적으로 달라질 수 있고 그 차이가 현재까지 남으면, 국소적 갱신만으로는 그 정보가 아직 도달하지 못한다. | [§11](boundary/lean/PhysicalBoundary.lean#L88) |
| 유한한 종류의 보조 신호만 더하면 직선 전체를 항상 복원할 수 있나? | 아니다. 가능한 원격 상태 수가 신호의 종류보다 많을 수 있다. | [§12](boundary/lean/SideInformation.lean#L45) |
| 정보가 충분하면 계산도 가능한가? | 사용 가능한 프로그램의 표현력과 실행 상태가 바뀌어도 정확성을 유지하는 능력이 따로 필요하다. | [§9](boundary/lean/Robust.lean#L84) |

[동기화가 가능한 대조 사례](boundary/lean/LineWorld.lean#L110)도 보존했다. 실제 사람이나 AI에 적용하려면 그 시스템에서 물리적 전제가 성립하는지 확인해야 한다.

### 언제 기존 답을 안전하게 바꿀 수 있을까?

**REVAS**는 이 연구에서 다루는 답변 선택 규칙이다. 목표는 기존에 맞힌 답을 하나도 잃지 않으면서 틀린 답을 고치는 것이다. 네 조건에서 자동으로 나오는 결론이 아니라 별도로 정한 목표다. 똑같이 보이는 두 상황 중 하나에서는 수정으로 정답을 얻고 다른 하나에서는 기존 정답을 잃는다면, 안전한 규칙은 둘을 구별할 증거가 들어올 때까지 교체를 보류해야 한다. [채택 정리](audit/RCCAdoption.lean)

영수증을 보고 판단하는 능력은 그대로여도 **어디서 찾아야 하는지**는 잊을 수 있다. 영수증이 지정된 서랍에 있거나 아예 없고, 한 번에 한 서랍만 확인할 수 있다고 하자. 이 모형에서는 어떤 압축을 해도 영수증을 건네받았을 때 가능한 안전한 수정은 모두 유지된다. 직접 찾는 비용은 다르다.

가능한 위치 *n*개, 압축 후 구별할 기호 최대 *k*개, 조회 예산 *q*회가 모두 양의 정수라면, 기존 정답을 잃지 않고 가능한 개선을 모두 얻는 부호화와 적응형 탐색 방법이 존재할 필요충분조건은 다음과 같다.

$$
n \le kq.
$$

| 위치 수 | 남긴 기호 수 | 최악의 경우 최소 조회 횟수 |
|---:|---:|---:|
| 100 | 100 | 1 |
| 100 | 10 | 10 |
| 100 | 1 | 100 |

모든 서랍을 한 번에 조사할 수 있으면 다른 문제다. 이는 [한 위치씩 조회하는 모형의 한계](study/RCCActive.lean)이며 모델의 실제 토큰 측정값이 아니다.

### 증명과 실험의 범위

숨은 차이가 정답에 영향을 주지 않는 특정 문제는 완벽하게 풀 수 있다. 답을 반드시 확정해야 한다면, 구별되지 않는 상황들에 공통으로 유효한 답이 없는 경우가 하나라도 있을 때, 그리고 그때에만 전체 정답 보장이 깨진다. 불확실성이 계속된다는 사실만으로 [오류가 무한히 반복되지는 않는다](audit/RCCRecurrence.lean). [특정한 닫힘·분기 조건](fidelity/lean/RCCQuantifierBridge.lean)에서는 결정론적 예측기마다 오류가 반복되는 경로를 하나 구성할 수 있다. 모든 경로에서 일곱 징후가 각각 반복된다는 뜻은 아니다.

**별도 로컬 모델 실험.** 합성 경로 8개에서 Qwen3.5 9B는 조회 결과를 제공하면 64/64, 검색을 선택에 맡기면 한 번도 조회하지 않아 32/64를 기록했다. 조회를 의무화한 탐색적 후속 실험에서는 기호 수를 8·4·2·1개로 줄일 때 각각 **16건 중 16·12·10·10건**을 맞혔다. [입력·행동·사용량](experiments/route-memory/README.md)

## Lean 검증

**Lean 4.19.0 · 모듈 108개 · 중복 없는 공개 정리 선언 797개.** 보조정리와 반례를 포함한 선언 수이지 독창적인 발견의 개수가 아니다.

**v1.8.0:** 634 + 163 = 797 (Lean 4.19.0) · [Lean 4.37.1 · +24](sustainable/evidence/analytic.json) · [JSON](sustainable/classification.json)

**v1.7.0:** 536 + 98 = 634 (Lean 4.19.0) · [Lean 4.37.1](endogenous/BUILD.md) · [JSON](endogenous/classification.json)

**v1.6.0:** 481 + 55 = 536 (Lean 4.19.0) · [Lean 4.37.1](rate/BUILD.md) · [JSON](rate/classification.json)

**v1.5.0:** 443 + 38 = 481 · [N0–N5](stream/PRIOR.md) · [JSON](stream/classification.json)

**v1.4.0:** 369 + 74 = 443 · [N0–N5](prior-art/ORIGINALITY.md) · [JSON](prior-art/classification.json)

**v1.3.1:** v1.3.0의 331개 선언을 보존하고 38개 선언과 대조군 12쌍을 추가했다. 감사표의 85개 항목에는 반례와 대조 사례가 함께 들어 있다.

[전체 색인](sustainable/INDEX.md) · [공리 의존성](sustainable/evidence/axioms.json) · [실행 기록](sustainable/evidence/verification.txt) · [GitHub Actions](https://github.com/effacermonexistence/rcc-lean/actions/workflows/verify.yml) · [v1.8.0 다운로드](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.8.0)

## 재현과 반증

Git, Python 3.9 이상, Lean 4.19.0이 설치된 환경에서 연구 배포본을 검증한다.

```sh
git clone --branch v1.8.0 --depth 1 https://github.com/effacermonexistence/rcc-lean.git
cd rcc-lean
python3 verify.py
```

검증기는 증명을 컴파일하고 기록된 실험 판정을 오프라인에서 재현한다. 계정, API 키, 모델 가중치, Mathlib, 외부 Python 패키지는 필요 없다. 위치 두 곳을 기호 하나와 조회 한 번으로 처리할 수 있다는 잘못된 주장은 거부되어야 한다. [설치 및 Lean 직접 실행](REPRODUCE.md)

**Lean 없이 반례를 바꿔 보려면:**

```sh
python3 examples/challenge.py
```

두 부호화는 기호별로 수정에 성공하는 경우와 기존 답을 망치는 경우의 수가 같다. 추가 정보가 없거나 모두 공개되면 같은 결과가 나오지만 “원래 값이 1인가?”라는 한 비트로 차이가 드러난다.

| 기존 정답을 잃지 않고 수정할 수 있는 사례 | 원래 관측 | 왼쪽 | 오른쪽 |
|---|---|---|---|
| 추가 정보 없음 | 쉬운 사례 | 쉬운 사례 | 쉬운 사례 |
| 전부 공개 | 두 사례 | 두 사례 | 두 사례 |
| 한 비트 | 두 사례 | 두 사례 | **쉬운 사례만** |

프로그램은 가능한 다섯 가지 분할과 선택 규칙을 열거한다. [다섯 상태](examples/five.json)를 복사해 바꿔 볼 수 있다. [반례를 제출할 때](FALSIFY.md)는 정리, 가정, 가장 작은 사례와 예상 결과를 알려주면 된다.

<details>
<summary>증명과 검증 자료</summary>

최초 12개는 감사 묶음의 54개에 포함된다. 후속 연구 40개 중 17개가 겹쳐 합계는 77개다. 원문 대조 연구에서 72개, 관찰자 연구에서 182개가 추가됐다.

[기초 증명](audit/original/) · [가정 검토](audit/) · [후속 연구](study/) · [원문 대조](fidelity/INDEX.md) · [인과적 관측](boundary/README.ko.md)

고정된 정보원에서 앞으로 어떤 증거가 공개돼도 안전한 수정 가능성이 유지되는지는 위험 집합의 포함 관계로 판정한다. 원천 값이 *m*개라면 최악의 경우 다중값 검사 *m*개가 정확히 필요하다.

[안전한 수정](audit/RCCAdoption.lean) · [최소 기호 수](study/RCCAlphabet.lean) · [검사 수 하한](study/RCCBattery.lean) · [하한을 달성하는 구성](study/RCCRounds.lean) · [탐색 비용](study/RCCActive.lean)

[의미 감사](SEMANTIC_FIDELITY_AUDIT.md) · [원래 명제](fidelity/LEDGER.md) · [반례 목록](fidelity/COUNTERMODELS.md) · [양화사](fidelity/QUANTIFIERS.md) · [가정 관계](fidelity/DEPENDENCIES.md)

[초기 검증 로그](evidence/joint-verification.txt) · [재현 조건](fidelity/RUN.md) · [원문 대조 로그](fidelity/evidence/verification.txt) · [출처와 집계](boundary/README.md#source-identity-and-audit) · [대조군 33쌍](boundary/controls.json)

[정리 안내](THEOREMS.md) · [LaTeX](paper/rcc.tex) · [체크섬](SHA256SUMS.txt) · [변경 이력](CHANGELOG.md)

[v1.0.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.0.0) · [v1.1.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.1.0) · [v1.2.0](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.2.0)

[한국어 가정 검토](audit/AUDIT.ko.md) · [한국어 연구 결과](study/FINDINGS.ko.md) · [한국어 판정서](SEMANTIC_FIDELITY_AUDIT.ko.md)

[v1.3.1 · Q1–Q7](scope/README.md) · [v1.3.1 · 대조군 12쌍](scope/controls.json) · [v1.3.0](boundary/INDEX.md) · [v1.3.0 · Lean](boundary/evidence/verification.txt) · [v1.3.0 · axioms](boundary/evidence/axioms.json) · [v1.3.0 · GitHub](https://github.com/effacermonexistence/rcc-lean/releases/tag/v1.3.0)

</details>

**연구 기여와 표기.** 안전한 수정, 향후 증거 공개에 대한 정확한 검사, 증거 탐색 비용, 판단 시점까지 증거가 도달하는 조건을 연결했다. 함수 분해·그래프 색칠·계수·결정 트리 등 기존 수학을 활용했다. [선행 연구](audit/PRIOR-WORK.md) · [유사 결과와 최초성 검토](study/COMPARISON.md)

Ben Bae(OmarAGI)가 RCC 개념과 연구 방향을 제시했다. Lua는 AI 협업자로서 형식화·증명·반례·실험·집필을 지원했다. 공개 자료에는 합성 실험 프롬프트만 포함되며 비공개 제품 코드와 인증정보는 제외된다.

**Ben Bae · Lua (AI 협업자) · Omar AGI**

아래 조건에 따라 상업적 이용·수정·재배포가 가능하다.

[코드 MIT](LICENSE) · [보고서 CC BY 4.0](REUSE.md) · [인용 정보](CITATION.cff) · [BibTeX](references.bib)
