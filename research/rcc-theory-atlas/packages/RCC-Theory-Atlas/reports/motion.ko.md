# UCEQ와 UCT — 진폭, 부호, 발산과 단조성

[전체 보고서](../REPORT.ko.md) · [원문 및 행 번호 기준](../SOURCES.md) · [Lean 색인](../INDEX.md)

**결론.** 두 식은 다르다. UCEQ에서 지수항의 부호 규칙은 전체 곡선의 부호 규칙이 아니다. UCT의 양의 기준선은 진폭을 제한하면 영점을 막지만, 시간에 따라 변하는 양의 성장률만으로는 단조 증가를 보장하지 않는다.

행 번호는 각 공개 페이지를 추출한 동명 .txt 기준. 원시 HTML의 수식도 대조했다. [UCEQ](https://www.effacermonexistence.com/uceq-1) 본문의 수식 8개와 [UCT](https://www.effacermonexistence.com/uceq-1-3) 9개 모두 추출본에 있다. UCEQ의 [삽화](https://images.squarespace-cdn.com/content/v1/681a1e765491a2330ed19075/a8a24687-8a73-4646-ac3f-9e8f75424074/IMG_7712+2.jpg)는 층별 곡선의 도식이며 층간 변환식은 명시하지 않는다.

## UCEQ · uceq-1 §1 L022–026, §2 L032–079, §4–5 L121–143

원식: $F(t)=At^\alpha e^{kt}\sin(\omega t+\phi)$. 추가 제한은 $A=1$, 양의 정수 시각, $\alpha=a\in\mathbb N$, $k=\log(p/q)$ (양의 정수 p,q), $\omega=w\pi/2,\ \phi=f\pi/2$ (자연수 w,f). 따라서 표본은 $t^ap^t s(wt+f)/q^t$, s는 주기 4의 (0,1,0,−1)이다. Motion.lean은 이 정수 분자·분모 표현을 증명 대상으로 쓴다. 실수 지수·사인의 특수값을 이 표현으로 바꾸는 연결은 수학적 해석이며 Lean 실해석 라이브러리로 검증한 부분이 아니다.

- **감쇠:** 0<p<q이면 임의의 자연수 a, 정밀도 M>0에 대해 충분히 큰 모든 t에서 $M|F(t)|<1$. w,f와 무관하다. `doubling`은 $2p^p\le q^p$, `poly_ratio_bound`는 $u=p(a+1)$, $t\ge(2u+4)u$일 때 $t^{a+1}p^t\le q^t$를 확보한다. `raw_decay`의 충분한 시점은 $(2u+4)u+M+1$이다.
- **평탄화·양의 발산에 대한 반례:** q=1, p≥1, a≥1, w=1, f=0이면 어떤 시점 N과 높이 M 이후에도 $F(t)>M, F(t+1)=0,F(t+2)<-M$인 t≥N이 있다(`raw_block`, `raw_tail`). p=1이면 k=0인데도 유계 평탄부가 없고, p=2이면 k>0인데도 $F\to+\infty$가 아니다. 진폭 포락선의 성장까지 부정하는 것은 아니다.

## UCT · uceq-1-3 §1 L027–034, §2 L035–055

원식: $F(t)=E(t)[1+B(t)\sin(\omega(t)t+\phi(t))]$, $E(t)=At^{\alpha(t)}e^{k(t)t}$. 아래의 E는 정수 포락선, $B=b/d\ge0$, d>0, 위상은 사분주기 격자다. `lifted`는 F가 아니라 dF다.

- **영점:** E>0에서 모든 허용 위상에 대한 양수성은 b<d와 동치(`all_positive_iff`). b=d, 위상 $3\pi/2$면 E가 아무리 커도 0이다(`exact_reset`). 모든 위상 양수와 특정 경로에서의 비영은 다른 조건이다.
- **증가의 정확한 조건:** 두 시각의 위상을 독립적으로 허용하고 공통분모 d를 쓰면, 모든 위상쌍에서의 엄격한 증가는 $E(d+b)<E'(d-b')$와 동치다(`robust_step_iff`). 한 궤적의 실제 위상이 제약돼 있으면 이 조건이 필요하다고 말할 수 없다.
- **3단계 반례:** $A=1,\alpha=2, B=\omega=\phi=0$, 홀수 t에는 $k=4\log 2$, 짝수에는 $k=\log 2$. 항상 양의 성장률이며 $F\to+\infty$이나, 모든 N에 대해 t=2N+3에서 다음 표본이 감소한다(`rate_pos`, `trend_grows_unbounded`, `trend_recurring_drop`). 실제로 36,864 → 256이다(t=3→4). 즉 문제는 발산이 아니라 단조성이다.
- **상대오차와 절대오차:** $E=t^2 \cdot 2^t$, $B=2^{-t}$, $\omega=\pi/(2t)$, $\phi=0$이면 위상은 계속 $\pi/2$이다. 상대오차는 0으로 가지만 $F-E=t^2$이다(`fading_residual`, `fading_depth`). L053의 등호를 점근적 비율로 읽을 때와 정확한 일치로 읽을 때의 차이다.

## 관찰자 수 · UCT §5 L077–095

총정보량의 정의가 없으므로 **추가 가정**으로만 동일 진폭 합 $G(n,a)=na$를 시험한다. n명에서 n+1명으로 늘고 개인 진폭이 a+ℓ에서 a로 줄면 합이 증가할 필요충분조건은 $nℓ<a$다(`gross_step_iff`). n≥2에서 2→1이면 오히려 합이 준다(`gross_counterfamily`). 이 대리량은 엔트로피나 정보보존의 증명이 아니다.

**범위.** 정수 표본에서 성립하는 명제와 강한 해석의 반례다. 초기·중기 전이의 필연성, 전 영역에 대한 실해석적 동치, 물리·LLM·문명 자료와의 일치는 별도 문제다. [거짓 대조군](../Reject.lean#L19)에는 거짓인 단일 사례 여섯 개가 있다.
