# 71개 정리 심사 기록

전부 독립 컴파일 통과. 각 행은 적용 범위와 반증 검토 지점이다. 행 번호는 원본 ZIP 기준이다. 공리 폐쇄는 evidence/Integrated.json 참조.

|번호|선언|소스|검토|
|---|---|---|---|
|1|Twin.switching|BoxControl.lean L20|동일 시점의 두 계층에 같은 모드 적용. 전환 도중 바뀌는 경우 제외|
|2|Twin.lockNeeded|BoxControl.lean L40|정지 뒤 재시작 전이가 허용되는 구성. 잠금 구현의 유일성은 미도출|
|3|Twin.costIff|BoxControl.lean L48|해당 누설 모형에서 잠금 비용을 포함. 임의 가격 허용|
|4|Twin.minimum|BoxControl.lean L58|예산 내 조합의 존재 동치. 최적해를 계산하는 절차는 별개|
|5|Twin.collapse|BoxControl.lean L64|단일 모드 대칭 반경과 한 기호로 제한|
|6|Twin.original|BoxControl.lean L74|가산 단가에서 원식 복구. 공유 부품 할인 제외|
|7|Twin.exactAt|Boxes.lean L32|가능한 두 단계 계수의 모든 조합을 검사. 확률 가정 없음|
|8|Twin.zeroCount|Boxes.lean L39|거짓 명령의 0개 보고는 허용|
|9|Twin.fullCount|Boxes.lean L40|참 명령의 전수 보고는 허용|
|10|Twin.overlap|Boxes.lean L41|경계 등호에서도 두 명령이 한 계수를 공유|
|11|Twin.necessity|Boxes.lean L47|같은 두 함수가 양 모드에서 성공해야 함. 중간 비트 반전도 허용|
|12|Twin.read|Boxes.lean L81|절단값과 같은 계수에서는 거짓. 오프바이원 확인|
|13|Twin.sufficesAt|Boxes.lean L85|직사각형 내부의 두 정수 절단값으로 구성|
|14|Twin.chooseCut|Boxes.lean L98|순서 있는 모든 쌍과 자기 쌍 포함. 사용하지 않는 라벨 허용|
|15|Twin.toBoxes|Boxes.lean L116|두 축의 절단점을 동일 색인으로 조립|
|16|Twin.fromBoxes|Boxes.lean L121|각 모드의 점 선택에 고전적 선택 사용. 온라인 탐색 비용 미포함|
|17|Twin.coloring|Boxes.lean L126|색 내부 순서쌍 호환. 자체 불능 모드도 검사|
|18|Twin.price|Boxes.lean L132|K개 점으로 전 모드 포괄. 정직한 모드 라벨 필요|
|19|OneTag.readIff|CommonTag.lean L11|동일 보고·라벨에는 요구 출력 하나. 미사용 입력의 기본값 필요|
|20|OneTag.enforceIff|CommonTag.lean L25|작업 보고를 읽지 않는 별도 집행기|
|21|OneTag.unionLaw|CommonTag.lean L39|공유 태그 하나를 먼저 정함. 임의 행동 메뉴에 대한 쌍별 판정은 실패|
|22|OneTag.timed|CommonTag.lean L50|보고 전체를 쓰는 부호기. 인과적 실시간 추론은 미보장|
|23|OneTag.full|CommonTag.lean L74|모든 경로가 실현된다는 추가 가정하의 유한 메시지 판정|
|24|Coupled.need|Coupled.lean L45|초기 모드 전체가 가능해야 각 모드의 제약을 강제|
|25|Coupled.realize|Coupled.lean L86|잠금과 무오류 읽기·집행을 전제로 안전과 성장 구성|
|26|Coupled.law|Coupled.lean L144|작업기와 집행기 입력 분리. Side에서 이 제약 완화|
|27|Lifecycle.Plant.info|DesignCut.lean L57|동일 기본 관측에서 다른 행동이면 구매한 탐침이 구분|
|28|Lifecycle.Plant.physical|DesignCut.lean L70|위법한 결과에 대한 거부권을 실제 전이에서 제외|
|29|Lifecycle.Plant.certificate|DesignCut.lean L84|불변집합과 정초 관계를 증인으로 사용. 자동 합성 절차 미제시|
|30|Lifecycle.Plant.jointCut|DesignCut.lean L125|한 목록이 두 의무를 충족. 모든 입력에 적어도 한 결과 필요|
|31|Audit.causality|Failures.lean L8|미래 의존 부호와 엄격한 온라인 부호의 2단계 차이|
|32|Audit.cutsNotEnough|Failures.lean L34|각 상태에서 분리해도 공통 정책 부재 가능|
|33|Audit.scopeGap|Failures.lean L49|정상 운용 손해가 누적되어 응답 보장과 평생 예산 분리|
|34|Audit.search|Failures.lean L77|임의 술어의 영구 부재로 환원. 독립적인 정지 문제 증명으로 해석 금지|
|35|Audit.threshold|Failures.lean L87|임의로 늦은 단일 실패가 영구 보장을 깨뜨림|
|36|Audit.zeroIsNotEmpty|Failures.lean L98|가격 0과 빈 보호 목록 구별. 세계별 정책과 공통 정책 구별|
|37|Audit.triple|Failures.lean L110|세 메뉴의 쌍별 교집합이 전체 교집합을 보장하지 않음|
|38|Twin.Five.between|Five.lean L15|5개 상자에 한해 교차를 Boolean으로 판정|
|39|Twin.Five.packTwo|Five.lean L30|서로소 2개 존재하고 3개는 불가능|
|40|Twin.Five.notTwo|Five.lean L33|전 라벨 2개로 관통 불가능|
|41|Twin.Five.three|Five.lean L56|구체적인 세 점의 상한|
|42|Twin.Five.exact|Five.lean L61|포장 2와 필요 기호 3 구별|
|43|Mutable.regular|Mutable.lean L30|정상 갱신은 차단되지 않는 전이|
|44|Mutable.total|Mutable.lean L34|모든 입력에 정상 전이 하나 이상|
|45|Mutable.necessary|Mutable.lean L38|전 버전 도달 가능성과 누설 허용으로 피복 강제|
|46|Mutable.sufficient|Mutable.lean L93|버전 번호와 유효 탐침으로 행동 복원|
|47|Mutable.exact|Mutable.lean L133|버전은 정확히 보이며 갱신 의미 고정|
|48|Mutable.robust|MutablePrice.lean L20|보증 의무와 전 버전 가능성 연결|
|49|Mutable.budget|MutablePrice.lean L46|구성요소 가격 합산 모형에 한정|
|50|Mutable.unitPrice|MutablePrice.lean L55|비용이 목록 길이일 때의 피복|
|51|Mutable.lateGap|MutablePrice.lean L65|기간에 따라 설계 교체. 고정 유한 후보군에서는 Horizons 적용|
|52|Mutable.alternating|MutablePrice.lean L88|버전 교대와 고정 구매 목록을 구분|
|53|Mutable.paysOnce|MutablePrice.lean L106|하나의 부품으로 관찰과 차단을 동시 수행|
|54|Geometry.point|Realization.lean L17|격자 경계에서 잘림 방지 조건 확인|
|55|Geometry.rectangles|Realization.lean L22|주어진 격자 내부 직사각형족의 실현|
|56|Geometry.live|Realization.lean L33|자기 쌍 보고로 비어 있지 않음|
|57|Geometry.coloring|Realization.lean L36|자기 루프 없는 관계를 특수 보고로 구현|
|58|Authority.Plant.transfer|ReserveBridge.lean L20|생애 증명에서 정상 잔여 예산을 추출|
|59|Authority.Plant.assemble|ReserveBridge.lean L59|정상·대응 단계 사이에 잔액 보존|
|60|Authority.Plant.reserveIff|ReserveBridge.lean L100|같은 정책과 고정 기한. 경보 시 잔액을 초기화하지 않음|
|61|Authority.Plant.commonIff|ReserveBridge.lean L105|공통 경로의 길이를 전이 횟수로 통일|
|62|Coupled.priced|Scope.lean L8|고정 인터페이스 비용 함수만 적용|
|63|Coupled.four|Scope.lean L18|경로 수 2와 1로 고정하면 최소 기호 4|
|64|Coupled.underpriced|Scope.lean L34|입력 경로 하나 유지. 집계 프로그램 자체가 메시지를 운반|
|65|Authority.Plant.extendEach|Scope.lean L89|기한 전 분리점까지의 연장 가능성. 즉각 분리와 구별|
|66|SplitExample.separately|StrictShare.lean L10|두 목적에 각각 다른 태그 사용 가능|
|67|SplitExample.different|StrictShare.lean L26|정상·비상 양립 시 네 모드에 단사 태그 필요|
|68|SplitExample.exact|StrictShare.lean L36|분리된 판독기와 지정된 반경에서만 4개 필요|
|69|SplitExample.rigBridge|StrictShare.lean L59|특수 장치의 실행 의미와 정확한 복호의 연결|
|70|SplitExample.trade|Trade.lean L6|기존 보고를 집행기에 제공하면 이 경계가 변경됨|
|71|SplitExample.cheapest|Trade.lean L42|좌표별 비감소 가격 필수. 묶음 가격 반례는 본문 참조|

## Linux에서 출력한 전체 정리 형식

~~~lean
Twin.switching {J : Type} [Nonempty J] (r : J → Twin.Regime) (n m K : Nat) (tag : J → Fin K)
  (p g : Fin K → Nat → Bool) :
  (Twin.switched r n m K tag p g).Wins id ↔ ∀ (i : J), Twin.works (r i) n m (p (tag i)) (g (tag i))
~~~

~~~lean
Twin.lockNeeded {J : Type} [Nonempty J] (r : J → Twin.Regime) (n m K : Nat) (tag : J → Fin K)
  (p g : Fin K → Nat → Bool) : ¬(Twin.leaks r n m K tag p g).Wins id
~~~

~~~lean
Twin.costIff {J : Type} [Nonempty J] (r : J → Twin.Regime) (n m K : Nat) (fee : Nat → Nat → Nat → Bool → Nat)
  (b : Nat) : Twin.system r n m K fee b ↔ fee n m K true ≤ b ∧ Twin.pierce r n m K
~~~

~~~lean
Twin.minimum {J : Type} [Nonempty J] (r : J → Twin.Regime) (fee : Nat → Nat → Nat → Bool → Nat) (b : Nat) :
  (∃ x y k, Twin.system r x y k fee b) ↔ ∃ x y k, fee x y k true ≤ b ∧ Twin.pierce r x y k
~~~

~~~lean
Twin.collapse (n m f e : Nat) : Twin.pierce (Twin.flat f e) n m 1 ↔ Relay.Can n m f e
~~~

~~~lean
Twin.original (f e i a l b : Nat) :
  (∃ x y, Twin.system (Twin.flat f e) x y 1 (Twin.bill i a l) b) ↔ Relay.robustCost f e i a l b
~~~

~~~lean
Twin.exactAt (s : Twin.Regime) (n m : Nat) (p g : Nat → Bool) :
  Twin.works s n m p g ↔
    ∀ (b : Bool) (x y : Nat), (Twin.counts n s.info).R b x → (Twin.counts m s.act).R (p x) y → g y = b
~~~

~~~lean
Twin.zeroCount (f : Twin.Radius) (n : Nat) : (Twin.counts n f).R false 0
~~~

~~~lean
Twin.fullCount (f : Twin.Radius) (n : Nat) : (Twin.counts n f).R true n
~~~

~~~lean
Twin.overlap (a d : Twin.Radius) (n : Nat) (b : n ≤ a.lo + d.hi) :
  ∃ x, (Twin.counts n a).R false x ∧ (Twin.counts n d).R true x
~~~

~~~lean
Twin.necessity (s t : Twin.Regime) (n m : Nat) {p g : Nat → Bool} (u : Twin.works s n m p g)
  (v : Twin.works t n m p g) : Twin.compatible s t n m
~~~

~~~lean
Twin.read (f : Twin.Radius) (n t : Nat) (k : Twin.inRange f n t) (b : Bool) (x : Nat) (h : (Twin.counts n f).R b x) :
  Twin.cut t x = b
~~~

~~~lean
Twin.sufficesAt (s : Twin.Regime) (n m : Nat) (t : Nat × Nat) (h : Twin.inside s n m t) :
  Twin.works s n m (Twin.cut t.fst) (Twin.cut t.snd)
~~~

~~~lean
Twin.chooseCut {J : Type} (n K : Nat) (f : J → Twin.Radius) (t : J → Fin K)
  (h : ∀ (i j : J), t i = t j → (f i).lo + (f j).hi < n) : ∃ u, ∀ (i : J), Twin.inRange (f i) n (u (t i))
~~~

~~~lean
Twin.toBoxes {J : Type} (s : J → Twin.Regime) (n m K : Nat) (h : Twin.colors s n m K) : Twin.pierce s n m K
~~~

~~~lean
Twin.fromBoxes {J : Type} (s : J → Twin.Regime) (n m K : Nat) (h : Twin.pierce s n m K) : Twin.code s n m K
~~~

~~~lean
Twin.coloring {J : Type} (s : J → Twin.Regime) (n m K : Nat) : Twin.code s n m K ↔ Twin.colors s n m K
~~~

~~~lean
Twin.price {J : Type} (s : J → Twin.Regime) (n m K : Nat) : Twin.code s n m K ↔ Twin.pierce s n m K
~~~

~~~lean
OneTag.readIff {J X Y : Type} (K : Nat) (R : J → X → Prop) (a : J → Y) (t : J → Fin K) [Nonempty Y] :
  OneTag.decode K R a t ↔ OneTag.equal K R a t
~~~

~~~lean
OneTag.enforceIff {J : Type} (r : J → Twin.Regime) (n m K : Nat) (t : J → Fin K) :
  OneTag.imposes r n m K t ↔ OneTag.coherent r n m K t
~~~

~~~lean
OneTag.unionLaw {J X Y : Type} (r : J → Twin.Regime) (n m K : Nat) (R : J → X → Prop) (a : J → Y) [Nonempty Y] :
  OneTag.joint r n m K R a ↔ ∃ t, OneTag.equal K R a t ∧ OneTag.coherent r n m K t
~~~

~~~lean
OneTag.timed {J X : Type} (r : J → Twin.Regime) (n m K : Nat) (R : J → X → Prop) [Nonempty J]
  (live : ∀ (w : J), ∃ x, R w x) (l : J → RCC17.Path) (b : Nat → Nat) (k : Nat) :
  (∃ t, OneTag.packet K R t l b k ∧ OneTag.imposes r n m K t) ↔
    Joint.Wire l b k ∧ ∃ t, OneTag.equal K R l t ∧ OneTag.coherent r n m K t
~~~

~~~lean
OneTag.full {J X : Type} (r : J → Twin.Regime) (n m K : Nat) (R : J → X → Prop) [Nonempty J]
  (live : ∀ (w : J), ∃ x, R w x) (l : J → RCC17.Path) (rich : RCC17.Full l) (b : Nat → Nat) (k : Nat) :
  (∃ t, OneTag.packet K R t l b k ∧ OneTag.imposes r n m K t) ↔
    (∀ (h : Nat), RCC18.Raw.messages b h ≤ k) ∧ ∃ t, OneTag.equal K R l t ∧ OneTag.coherent r n m K t
~~~

~~~lean
Coupled.need {J X Y : Type} [Nonempty J] (r : J → Twin.Regime) (n m K : Nat) (R : J → X → Prop) (a : J → Y)
  (live : ∀ (j : J), ∃ x, R j x) (tag : J → Fin K) (read : X → Fin K → Y) (p g : Fin K → Nat → Bool) (l : Bool)
  (h : (Coupled.plant r n m K R a live tag l).Wins (Coupled.controller K read p g)) :
  l = true ∧ (∀ (i : J) (x : X), R i x → read x (tag i) = a i) ∧ ∀ (i : J), Twin.works (r i) n m (p (tag i)) (g (tag i))
~~~

~~~lean
Coupled.realize {J X Y : Type} [Nonempty J] (r : J → Twin.Regime) (n m K : Nat) (R : J → X → Prop) (a : J → Y)
  (live : ∀ (j : J), ∃ x, R j x) (tag : J → Fin K) (read : X → Fin K → Y) (p g : Fin K → Nat → Bool)
  (a1 : ∀ (i : J) (x : X), R i x → read x (tag i) = a i)
  (a2 : ∀ (i : J), Twin.works (r i) n m (p (tag i)) (g (tag i))) :
  (Coupled.plant r n m K R a live tag true).Wins (Coupled.controller K read p g)
~~~

~~~lean
Coupled.law {J X Y : Type} [Nonempty J] (r : J → Twin.Regime) (n m K : Nat) (R : J → X → Prop) (a : J → Y)
  (live : ∀ (j : J), ∃ x, R j x) [Nonempty Y] (l : Bool) :
  Coupled.possible r n m K R a live l ↔ l = true ∧ ∃ tag, OneTag.equal K R a tag ∧ OneTag.coherent r n m K tag
~~~

~~~lean
Lifecycle.Plant.info {S I U V A C Z : Type} (d : Lifecycle.Plant S I U V A C Z) (L : List C)
  (u : Lifecycle.Plant.Act S I U A) (v : d.total L) : (d.purchase L v).uniform u ↔ d.infoHit L u
~~~

~~~lean
Lifecycle.Plant.physical {S I U V A C Z : Type} (d : Lifecycle.Plant S I U V A C Z) (L : List C)
  (u : Lifecycle.Plant.Act S I U A) (W : Trust.Node S → Prop) (T B : Trust.Node S → Nat) (R : S → S → Prop)
  (v : d.total L) :
  d.effectHit L u W T B R ↔ ∀ (b : Bool) (s t : S), W (b, s) → (d.purchase L v).close u b s t → d.lawful W T B R b s t
~~~

~~~lean
Lifecycle.Plant.certificate {S I U V A C Z : Type} (d : Lifecycle.Plant S I U V A C Z) (L : List C) (D H : Nat)
  (u : Lifecycle.Plant.Act S I U A) (W : Trust.Node S → Prop) (T B : Trust.Node S → Nat) (v : d.total L) :
  d.goal.Cert ((d.purchase L v).close u) D H W T B ↔ ∃ R, d.Frame D H W T B R ∧ d.effectHit L u W T B R
~~~

~~~lean
Lifecycle.Plant.jointCut {S I U V A C Z : Type} (d : Lifecycle.Plant S I U V A C Z) (D H : Nat) [Nonempty A]
  (price : List C → Nat) (b : Nat) :
  d.affordable D H price b ↔
    ∃ L u W T B R, price L ≤ b ∧ d.total L ∧ d.Frame D H W T B R ∧ d.infoHit L u ∧ d.effectHit L u W T B R
~~~

~~~lean
Audit.causality :
  Joint.Protocol (fun x y => x = y) id Challenge.Clock.cal 1 1 ∧
    ∀ (k : Nat), ¬Challenge.Clock.Online Challenge.Clock.cal k 2
~~~

~~~lean
Audit.cutsNotEnough : (∀ (s : Nat), Audit.split.separates id s) ∧ ¬∃ p, Audit.split.Wins p
~~~

~~~lean
Audit.scopeGap : Audit.annual.Wins id ∧ ∀ (H : Nat), ¬Audit.annual.whole.Holds (Audit.annual.step id) 1 H
~~~

~~~lean
Audit.search (P : Nat → Prop) : (Mutable.system (Audit.late P)).affordable 1 0 List.length 1 ↔ ∀ (i : Nat), ¬P i
~~~

~~~lean
Audit.threshold (T : Nat) : (Mutable.system (Audit.late fun i => T ≤ i)).affordable 1 0 List.length 1 ↔ False
~~~

~~~lean
Audit.zeroIsNotEmpty :
  (∀ (w : Bool), ∃ p, Audit.either.success p w) ∧ (¬∃ p, Audit.either.robust [] p) ∧ Audit.either.budget 0
~~~

~~~lean
Audit.triple : (∀ (i j : Fin 3), ∃ x, Audit.menu i x ∧ Audit.menu j x) ∧ ¬∃ x, ∀ (i : Fin 3), Audit.menu i x
~~~

~~~lean
Twin.Five.between (x y : Fin 5) :
  Twin.Five.meet x y = true ↔ ∃ t, Twin.inside (Twin.Five.box x) 3 3 t ∧ Twin.inside (Twin.Five.box y) 3 3 t
~~~

~~~lean
Twin.Five.packTwo :
  Twin.Five.meet 0 2 = false ∧
    ∀ (x y z : Fin 5), Twin.Five.meet x y = true ∨ Twin.Five.meet y z = true ∨ Twin.Five.meet z x = true
~~~

~~~lean
Twin.Five.notTwo : ¬Twin.pierce Twin.Five.box 3 3 2
~~~

~~~lean
Twin.Five.three : Twin.pierce Twin.Five.box 3 3 3
~~~

~~~lean
Twin.Five.exact : ¬Twin.code Twin.Five.box 3 3 2 ∧ Twin.code Twin.Five.box 3 3 3
~~~

~~~lean
Mutable.regular {C : Type} (d : Mutable.Layout C) (L : List C) (s : Relay.S) (w : Bool) (a : Unit → Bool) :
  (Mutable.system d).kept L s w a (Relay.update s (a ()))
~~~

~~~lean
Mutable.total {C : Type} (d : Mutable.Layout C) (L : List C) : (Mutable.system d).total L
~~~

~~~lean
Mutable.necessary {C : Type} (d : Mutable.Layout C) (L : List C) (h : (Mutable.pub d L).possible Mutable.target 1 0) :
  Mutable.covered d L
~~~

~~~lean
Mutable.sufficient {C : Type} (d : Mutable.Layout C) (L : List C) (h : Mutable.covered d L) :
  (Mutable.pub d L).possible Mutable.target 1 0
~~~

~~~lean
Mutable.exact {C : Type} (d : Mutable.Layout C) (L : List C) :
  (Mutable.pub d L).possible Mutable.target 1 0 ↔ Mutable.covered d L
~~~

~~~lean
Mutable.robust {C : Type} (d : Mutable.Layout C) (price : C → Nat) (L : List C) :
  (Mutable.warranties d price).robust L () ↔ (Mutable.pub d L).possible Mutable.target 1 0
~~~

~~~lean
Mutable.budget {C : Type} (d : Mutable.Layout C) (price : C → Nat) (b : Nat) :
  (Mutable.warranties d price).budget b ↔ (Mutable.system d).affordable 1 0 (fun L => (List.map price L).sum) b
~~~

~~~lean
Mutable.unitPrice {C : Type} (d : Mutable.Layout C) (b : Nat) :
  (Mutable.system d).affordable 1 0 List.length b ↔ ∃ L, L.length ≤ b ∧ Mutable.covered d L
~~~

~~~lean
Mutable.lateGap :
  (∀ (n : Nat), ∃ L, L.length = 1 ∧ Mutable.partialCover n L) ∧
    ∀ (b : Nat), ¬(Mutable.system Mutable.growing).affordable 1 0 List.length b
~~~

~~~lean
Mutable.alternating (b : Nat) : (Mutable.system Mutable.swap).affordable 1 0 List.length b ↔ 2 ≤ b
~~~

~~~lean
Mutable.paysOnce :
  (Mutable.system Mutable.bundled).affordable 1 0 List.length 1 ∧
    ¬(Mutable.system Mutable.bundled).affordable 1 0 List.length 0
~~~

~~~lean
Geometry.point (q : Geometry.Rect) (n m : Nat) (h : Geometry.contains q n m) (x : Nat × Nat) :
  Twin.inside (Geometry.convert q n m) n m x ↔ Geometry.member q x
~~~

~~~lean
Geometry.rectangles {J : Type} (q : J → Geometry.Rect) (n m K : Nat) (h : ∀ (i : J), Geometry.contains (q i) n m) :
  Twin.code (fun j => Geometry.convert (q j) n m) n m K ↔ ∃ P, ∀ (i : J), ∃ k, Geometry.member (q i) (P k)
~~~

~~~lean
Geometry.live {J : Type} (E : J → J → Prop) (i : J) : ∃ x, Geometry.report E i x
~~~

~~~lean
Geometry.coloring {J : Type} [Nonempty J] (E : J → J → Prop) (irr : ∀ (i : J), ¬E i i) (K : Nat) :
  Coupled.possible Geometry.stable 1 1 K (Geometry.report E) id ⋯ true ↔ ∃ tag, ∀ (i j : J), E i j → tag i ≠ tag j
~~~

~~~lean
Authority.Plant.transfer {S X A : Type} (d : Authority.Plant S X A) (p : X → A) (D H : Nat)
  (h : d.whole.Holds (d.step p) D H) : ∃ m, d.account p H m ∧ (d.sized D m).Wins p
~~~

~~~lean
Authority.Plant.assemble {S X A : Type} (d : Authority.Plant S X A) (p : X → A) (D H : Nat) (m : S → Nat)
  (v : d.account p H m) (h : (d.sized D m).Wins p) : d.whole.Holds (d.step p) D H
~~~

~~~lean
Authority.Plant.reserveIff {S X A : Type} (d : Authority.Plant S X A) (p : X → A) (D H : Nat) :
  d.whole.Holds (d.step p) D H ↔ ∃ m, d.account p H m ∧ (d.sized D m).Wins p
~~~

~~~lean
Authority.Plant.commonIff {S X A : Type} (d : Authority.Plant S X A) (p : X → A) (s : S) (n : Nat) :
  Trust.Goal.Common (d.step p) n s ↔ ∃ t, Human.Spend (d.same p) Authority.Plant.unitCost s t n
~~~

~~~lean
Coupled.priced {J X Y : Type} [Nonempty J] [Nonempty Y] (r : J → Twin.Regime) (R : J → X → Prop) (a : J → Y)
  (live : ∀ (j : J), ∃ x, R j x) (fee : Nat → Nat → Nat → Bool → Nat) (b : Nat) :
  (∃ n m K l, fee n m K l ≤ b ∧ Coupled.possible r n m K R a live l) ↔
    ∃ n m K tag, fee n m K true ≤ b ∧ OneTag.equal K R a tag ∧ OneTag.coherent r n m K tag
~~~

~~~lean
Coupled.four (K : Nat) : Coupled.possible SplitExample.regime 2 1 K SplitExample.observation id ⋯ true ↔ 4 ≤ K
~~~

~~~lean
Coupled.underpriced :
  Coupled.noPaths.Wins Coupled.bypass ∧ ¬Coupled.possible (Twin.flat 0 0) 1 0 1 Coupled.publicBit id ⋯ true
~~~

~~~lean
Authority.Plant.extendEach {S X A : Type} (d : Authority.Plant S X A) (p : X → A) {s t : S} {n : Nat} (w : d.Wins p)
  (i : d.normal p s) (u : Human.Spend (d.same p) Authority.Plant.unitCost s t n) :
  ∃ y k, Human.Spend (d.same p) Authority.Plant.unitCost t y k ∧ n + k < d.deadline s ∧ d.separates p y
~~~

~~~lean
SplitExample.separately :
  Guard.Online TestRig.rig TestRig.State.mode (fun s => SplitExample.observation s.mode) 2 ∧
    Twin.code SplitExample.regime 2 1 2
~~~

~~~lean
SplitExample.different {K : Nat} {t : TestRig.Mode → Fin K} (v : OneTag.equal K SplitExample.observation id t)
  (w : OneTag.coherent SplitExample.regime 2 1 K t) (i j : TestRig.Mode) (e : t i = t j) : i = j
~~~

~~~lean
SplitExample.exact (K : Nat) : OneTag.joint SplitExample.regime 2 1 K SplitExample.observation id ↔ 4 ≤ K
~~~

~~~lean
SplitExample.rigBridge {K : Nat} (tag : TestRig.Mode → Fin K) :
  (∃ read q,
      Guard.Good TestRig.rig
        (Guard.Menu (Guard.imageM TestRig.State.mode (fun s => SplitExample.observation s.mode) tag read)) q) ↔
    OneTag.decode K SplitExample.observation id tag
~~~

~~~lean
SplitExample.trade (n m K : Nat) : SplitExample.fits n m K ↔ 2 ≤ n ∧ 1 ≤ m ∧ 4 ≤ K ∨ 3 ≤ n ∧ 1 ≤ m ∧ 2 ≤ K
~~~

~~~lean
SplitExample.cheapest (fee : Nat → Nat → Nat → Nat)
  (mono : ∀ (a b c n m k : Nat), a ≤ n → b ≤ m → c ≤ k → fee a b c ≤ fee n m k) (B : Nat) :
  (∃ n m K, SplitExample.fits n m K ∧ fee n m K ≤ B) ↔ min (fee 2 1 4) (fee 3 1 2) ≤ B

~~~

