# RCC 경계 명제의 Lean 검증

**대상**: OMAR / LUA / RCC Engine v27.1, Part 1C §§2–3.
로컬 원문 파일명은 `OMAR_LUA_RCC_ENGINE_v27_1_FULL_SYSTEM_UPDATE_20261009.txt`이며,
경계 명제는 2376행부터다. 원문 SHA-256:
`ddebcc0371b12134cfbe7faba9e2f10f0864b8c8fc8f0e28b415548a88434c8a`.
원문은 변경하거나 재배포하지 않았다.

## 1. 정확히 무엇을 증명했나

가능한 상태를 s, 허용된 질문을 q, 답하기 직전까지 얻은 모든 정보를 V(q,s),
유일한 정답을 A(q,s)라고 하자. 답변 규칙 f는 질문과 관측만 받으며 매번 답해야 한다.
정답의 타입은 비어 있지 않다고 가정한다.

**정확한 경계** (`RCC.familyCriterion`):

```text
(∃ f, ∀ q s, f(q, V(q,s)) = A(q,s))
  ↔
(∀ q a b, V(q,a) = V(q,b) → A(q,a) = A(q,b))
```

같은 질문에서 두 상태가 관찰자에게 똑같이 보인다면, 답변 규칙은 같은 답을 낸다.
정답이 다르면 둘 중 적어도 하나를 놓친다. 반대로 같은 관측마다 답이 하나로 정해지면
그 값을 고르는 함수가 존재한다. 이는 수학적 존재다. 주어진 모델이 그 함수를
계산할 수 있는지, 비용이 얼마인지까지 보장하지 않는다.

## 2. RCC 원문과 형식 모델의 대응

| 원문 | 형식화의 범위 |
|---|---|
| Internal Opacity | 예시에서 내부 비트만 달라져도 관측은 같을 수 있다. |
| External Blindness | 예시에서 외부 비트만 달라져도 관측은 같을 수 있다. |
| Local Frames Only | 답변 함수에 원래 상태가 아니라 질문과 국소 관측만 준다. |
| Forced Prediction | 보류할 수 없는 결정론적 전함수로 모델링했다. 보류가 가능한 경우는 별도 정리다. |

네 문구를 각각 독립적이고 최소인 공리로 놓지 않았다. 앞의 두 조건은 예시에서
각각 관측 손실을 보여 준다. 경계 정리 자체에는 정답에 영향을 주는 관측 충돌 하나면 충분하다.
허용 질문이 모든 불리언 판별 문제를 포함하면 관측이 서로 다른 두 상태를 합치는 순간
보장 불가능한 문제가 적어도 하나 존재한다. 반면 허용 질문이 제한되면 누락된 정보가
답에 전혀 필요하지 않을 수 있다. 이는 원문이 허용한 국소적 정확성의 예다.

## 3. 정리별 읽는 법

| 파일 | 정리 | 검증하는 명제 |
|---|---|---|
| RCCBoundary.lean | noUniformGuarantee | 같은 관측, 다른 정답이면 전 상태에서 정답인 규칙은 없다. |
| | someTaskCannotBeGuaranteed | 동일하게 보이는 구별된 두 상태가 있으면 어떤 불리언 과제는 보장 불가능하다. |
| | exactCriterion | 단일 과제의 정답 함수 존재에 대한 필요충분조건. |
| | partialAccessCanStillBeExact | 내부와 외부가 모두 일부 가려져도 공개 비트는 항상 맞힐 수 있다. |
| | hiddenTargetCannotBeGuaranteed | 같은 관측에서 숨은 외부 비트를 묻는 순간 보장이 불가능하다. |
| RCCScope.lean | familyCriterion | 질문별로 관측이 달라져도 성립하는 위 필요충분조건. |
| | separatingFamilyBarrier | 관측은 고정되고 질문 집합이 모든 서로 다른 상태를 구분하면 관측 손실은 전역 보장을 막는다. |
| | restrictedFamilyExact | 공개 비트와 그 부정만 묻는 두 질문은 모두 풀린다. |
| | soundGateMustHold | 어떤 상태에서도 오답을 채택하지 않는 동일 관측 기반 검증기는 충돌 관측에서는 보류해야 한다. |
| RCCDynamics.lean | possiblePersistentFailure | 각 정책에 대해 매번 틀리는 하나의 무한 입력열이 존재한다. |
| | possiblePersistentSuccess | 같은 정책에 대해 매번 맞는 하나의 무한 입력열도 존재한다. |
| | recurrenceBoundary | 반복 실패가 가능한 것과 모든 진행에서 반복 실패가 강제되는 것은 다르다. |

## 4. 반복 실패의 범위

동적 모델은 다음 비트를 예측할 때 과거의 실제 정답을 전부 볼 수 있게 한다.
모든 무한 이진열을 허용하며, 고정한 예측 규칙마다 그 예측의 반대 비트를 이어 붙이는 열과
예측 그대로 이어 붙이는 열을 각각 구성한다. **정책마다 열이 달라질 수 있다.**
실제 LLM의 실패율, 특정 입력 분포에서의 거의 확실한 재발, 일곱 가지 붕괴 행동 전체,
RCC 적용 후 벤치마크 향상은 이 정리의 결론이 아니다.

## 5. 재검증

Lean 4.19.0과 Python 3.9 이상이 있으면 이 폴더에서 `python3 verify.py`를 실행한다.
Lean이 PATH에 없으면 `python3 verify.py --lean /path/to/lean`을 사용한다.
기본 라이브러리만 사용한다. 빌드 결과는 임시 디렉터리에 생성한다.
독립 파일인 `RCCBoundary.lean`은 `lean RCCBoundary.lean`만으로 검사할 수 있다.

`verification.txt`에 실행 버전, 원본별 크기와 SHA-256, 종료 코드, 각 공개 정리의
`#print axioms` 결과가 있다. 보조 정리의 공리 의존성도 이를 사용하는 공개 정리에 전파된다.
허용 목록은 Lean의 표준 공리 `propext`, `Classical.choice`, `Quot.sound`이다.
참고: [Lean 공식 문서 — Axioms and Computation](https://lean-lang.org/theorem_proving_in_lean4/Axioms-and-Computation/).
