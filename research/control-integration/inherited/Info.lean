import Gap
namespace Info
variable {X S Z A : Type}

def Least (P : Nat → Prop) (k : Nat) := P k ∧ ∀ j, P j → k ≤ j
theorem attain (P : Nat → Prop) (h : ∃ n, P n) : ∃ k, Least P k := by
  classical
  obtain ⟨n,p⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ j, j < n ∧ P j
    · obtain ⟨j,l,q⟩ := e
      exact ih j l q
    · exact ⟨n,p,fun j q => Nat.le_of_not_gt (fun l => e ⟨j,l,q⟩)⟩

def bits (k : Nat) := if k ≤ 1 then 0 else (k-1).log2+1
theorem bitsIff (k b : Nat) : bits k ≤ b ↔ k ≤ 2^b := by
  unfold bits
  split
  · have : 0 < 2^b := Nat.pow_pos (by decide)
    omega
  · constructor
    · intro h
      have l := Nat.lt_log2_self (n:=k-1)
      have p := Nat.pow_le_pow_right (n:=2) (by decide) h
      omega
    · intro h
      apply Nat.lt_of_not_ge
      intro l
      have t := Nat.log2_self_le (n:=k-1) (by omega)
      have p := Nat.pow_le_pow_right (n:=2) (by decide) l
      omega

theorem price {P : Nat → Prop} (up : ∀ i j, i ≤ j → P i → P j)
    {k : Nat} (h : Least P k) (b : Nat) : P (2^b) ↔ bits k ≤ b := by
  rw [bitsIff]
  exact ⟨h.2 _,fun l => up _ _ l h.1⟩

-- The sender observes s, the receiver already knows z.
def Code (s : X → S) (z : X → Z) (R : X → A → Prop) (k : Nat) :=
  ∃ (e : S → Fin k) (d : Z → Fin k → A), ∀ x, R x (d (z x) (e (s x)))
def Cover (s : X → S) (z : X → Z) (R : X → A → Prop) (k : Nat) :=
  ∃ menu : Fin k → Z → A, ∀ u, ∃ i, ∀ x, s x = u → R x (menu i (z x))

theorem coverIff (s : X → S) (z : X → Z) (R : X → A → Prop) (k : Nat) :
    Code s z R k ↔ Cover s z R k := by
  constructor
  · rintro ⟨e,d,h⟩
    refine ⟨fun i v => d v i,fun u => ⟨e u,?_⟩⟩
    rintro x rfl
    exact h x
  · rintro ⟨m,h⟩
    exact ⟨fun u => (h u).choose,fun v i => m i v,
      fun x => (h (s x)).choose_spec x rfl⟩

theorem upCode [Nonempty X] (s : X → S) (z : X → Z) (R : X → A → Prop) :
    ∀ i j, i ≤ j → Code s z R i → Code s z R j := by
  rintro i j l ⟨e,d,h⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  let f : Fin j → Fin i := fun a => if p : a.val < i then ⟨a.val,p⟩ else e (s x)
  refine ⟨fun u => Fin.castLE l (e u),fun v a => d v (f a),?_⟩
  intro y
  have q : f (Fin.castLE l (e (s y))) = e (s y) := by
    simp [f]
  dsimp only
  rw [q]
  exact h y

theorem staticPrice [Nonempty X] {s : X → S} {z : X → Z} {R : X → A → Prop}
    {k : Nat} (h : Least (Cover s z R) k) (b : Nat) :
    Code s z R (2^b) ↔ bits k ≤ b := by
  apply price (upCode s z R)
  exact ⟨(coverIff _ _ _ _).2 h.1,fun j q => h.2 j ((coverIff _ _ _ _).1 q)⟩

theorem zero (s : X → S) (z : X → Z) (R : X → A → Prop) :
    Code s z R 1 ↔ ∃ f : Z → A, ∀ x, R x (f (z x)) := by
  constructor
  · rintro ⟨e,d,h⟩
    exact ⟨fun v => d v 0,fun x => by simpa [Subsingleton.elim (e (s x)) (0 : Fin 1)] using h x⟩
  · rintro ⟨f,h⟩
    exact ⟨fun _ => 0,fun v _ => f v,h⟩

theorem impossible {s : X → S} {z : X → Z} {R : X → A → Prop}
    (u : S) (v : Z) (h : ¬∃ a, ∀ x, s x = u → z x = v → R x a) :
    ¬∃ k, Code s z R k := by
  rintro ⟨k,e,d,p⟩
  apply h
  refine ⟨d v (e u),?_⟩
  rintro x rfl rfl
  exact p x

-- One fixed signal, criterion selected after the sensor is built.
def Universal {M : Type} (g : X → M) :=
  ∀ R : X → Bool → Prop, (∀ x, ∃ a, R x a) → ∃ d : M → Bool, ∀ x, R x (d (g x))
theorem universalIff {M : Type} (g : X → M) :
    Universal g ↔ ∀ x y, g x = g y → x = y := by
  classical
  constructor
  · intro h x y eq
    obtain ⟨d,e⟩ := h (fun t a => a = decide (t=x)) (fun _ => ⟨_,rfl⟩)
    have q : d (g x) = true := by simpa using e x
    rw [eq,e y] at q
    exact (of_decide_eq_true q).symm
  · intro inj R good
    let d := fun m => if h : ∃ x, g x = m then (good h.choose).choose else false
    refine ⟨d,fun x => ?_⟩
    have p : ∃ y, g y = g x := ⟨x,rfl⟩
    simp only [d,dif_pos p]
    have a := (good p.choose).choose_spec
    exact (congrArg (fun t => R t (good p.choose).choose) (inj _ _ p.choose_spec)).mp a

theorem pigeon {n k : Nat} (e : Fin n → Fin k)
    (inj : ∀ x y, e x = e y → x = y) : n ≤ k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => exact Fin.elim0 (e 0)
    | succ k =>
      let t := e (Fin.last n)
      have ne (x : Fin n) : (e x.castSucc).val ≠ t.val := by
        intro h
        have eq := congrArg Fin.val (inj x.castSucc (Fin.last n) (Fin.ext h))
        simp at eq
        omega
      let f : Fin n → Fin k := fun x =>
        ⟨if (e x.castSucc).val < t.val then (e x.castSucc).val else (e x.castSucc).val-1,
          by have := ne x; split <;> omega⟩
      have fi : ∀ x y, f x = f y → x = y := by
        intro x y h
        have q := congrArg Fin.val h
        dsimp [f] at q
        have ex := ne x
        have ey := ne y
        have eq : e x.castSucc = e y.castSucc := by
          apply Fin.ext
          split at q <;> split at q <;> omega
        have hxy := congrArg Fin.val (inj _ _ eq)
        exact Fin.ext hxy
      exact Nat.succ_le_succ (ih f fi)

theorem universalPrice (n b : Nat) :
    (∃ g : Fin n → Fin (2^b), Universal g) ↔ bits n ≤ b := by
  rw [bitsIff]
  constructor
  · rintro ⟨g,h⟩
    exact pigeon g ((universalIff g).1 h)
  · intro l
    exact ⟨Fin.castLE l,(universalIff _).2 (fun x y h => Fin.ext (congrArg (@Fin.val (2^b)) h))⟩

theorem tailored (R : X → Bool → Prop) (h : ∀ x, ∃ a, R x a) :
    ∃ g : X → Bool, ∀ x, R x (g x) :=
  ⟨fun x => (h x).choose,fun x => (h x).choose_spec⟩

def tri (x a : Fin 3) := x ≠ a
theorem pairs : ∀ x y, ∃ a, tri x a ∧ tri y a := by
  unfold tri
  intro x y
  by_cases a : x ≠ 0 ∧ y ≠ 0
  · exact ⟨0,a⟩
  by_cases b : x ≠ 1 ∧ y ≠ 1
  · exact ⟨1,b⟩
  exact ⟨2,by omega⟩
theorem triple : Least (Code id (fun _ => ()) tri) 2 := by
  constructor
  · refine ⟨fun x => if x = 0 then 1 else 0,fun _ i => i.castSucc,?_⟩
    intro x
    simp only [id,tri]
    split <;> simp_all
  · rintro j ⟨e,d,h⟩
    have p := (e 0).isLt
    apply Nat.le_of_not_gt
    intro l
    have q := h (d () (e 0))
    have t : e (id (d () (e 0))) = e 0 := by apply Fin.ext; omega
    exact q (congrArg (d ()) t.symm)

open Gap
variable {C O : Type} (G : Game X C A O) (s : X → S)
-- A prescription is chosen on public memory and command before the private read.
abbrev Plan (S A : Type) := (S → Nat) × (Nat → A)
def link (k : Nat) : Game X C (Plan S A) (Nat × O) where
  init := G.init
  safe := G.safe
  step := fun x c p w y => w.1 = p.1 (s x) ∧ G.step x c (p.2 w.1) w.2 y
  ok := fun x c p w y => w.1 < k ∧ G.ok x c (p.2 w.1) w.2 y

def Live (k : Nat) := ∃ p, Wins (link G s k) p
def part (B : Bel X) (e : S → Nat) (i : Nat) : Bel X :=
  fun x => B x ∧ e (s x) = i
def feasible (W : Bel X → Prop) (B : Bel X) (c : C) (k : Nat) :=
  ∃ (e : S → Nat) (d : Nat → A),
    (∀ x, B x → e (s x) < k) ∧
    ∀ i, localOK G (part s B e i) c (d i) ∧
      ∀ o, W (post G (part s B e i) c (d i) o)
def invariant (W : Bel X → Prop) (k : Nat) :=
  W G.init ∧ ∀ B, W B → (∀ x, B x → G.safe x) ∧ ∀ c, feasible G s W B c k

theorem postEq (k : Nat) (B : Bel X) (c : C) (p : Plan S A) (w : Nat × O) :
    post (link G s k) B c p w = post G (part s B p.1 w.1) c (p.2 w.1) w.2 := by
  funext y
  apply propext
  constructor
  · rintro ⟨x,b,h,t⟩
    exact ⟨x,⟨b,h.symm⟩,t⟩
  · rintro ⟨x,⟨b,h⟩,t⟩
    exact ⟨x,b,h.symm,t⟩

theorem dynamic (k : Nat) : Live G s k ↔ ∃ W, invariant G s W k := by
  rw [Live,exactControl]
  constructor
  · rintro ⟨W,h,r⟩
    refine ⟨W,h,fun B b => ⟨(r B b).1,?_⟩⟩
    intro c
    obtain ⟨p,l,t⟩ := (r B b).2 c
    refine ⟨p.1,p.2,?_,?_⟩
    · intro x hx
      obtain ⟨w,y,j⟩ := (l x hx).1
      rw [← j.1]
      exact ((l x hx).2 w y j).1
    · intro i
      constructor
      · rintro x ⟨hx,eq⟩
        obtain ⟨w,y,j⟩ := (l x hx).1
        have eq' : w.1 = i := j.1.trans eq
        refine ⟨⟨w.2,y,?_⟩,fun o z a => ((l x hx).2 (i,o) z ⟨eq.symm,a⟩).2⟩
        rw [← eq']
        exact j.2
      · intro o
        have u := t (i,o)
        rw [postEq] at u
        exact u
  · rintro ⟨W,h,r⟩
    refine ⟨W,h,fun B b => ⟨(r B b).1,?_⟩⟩
    intro c
    obtain ⟨e,d,l,t⟩ := (r B b).2 c
    refine ⟨(e,d),?_,?_⟩
    · intro x hx
      obtain ⟨o,y,j⟩ := ((t (e (s x))).1 x ⟨hx,rfl⟩).1
      refine ⟨⟨(e (s x),o),y,rfl,j⟩,?_⟩
      rintro w z ⟨eq,a⟩
      exact ⟨eq.symm ▸ l x hx,((t w.1).1 x ⟨hx,eq.symm⟩).2 w.2 z a⟩
    · intro w
      rw [postEq]
      exact (t w.1).2 w.2

theorem upLive : ∀ i j, i ≤ j → Live G s i → Live G s j := by
  intro i j l a
  obtain ⟨W,h,r⟩ := (dynamic G s i).1 a
  apply (dynamic G s j).2
  refine ⟨W,h,fun B b => ⟨(r B b).1,?_⟩⟩
  intro c
  obtain ⟨e,d,f,t⟩ := (r B b).2 c
  exact ⟨e,d,fun x hx => Nat.lt_of_lt_of_le (f x hx) l,t⟩

theorem dynamicPrice {k : Nat} (h : Least (fun j => ∃ W, invariant G s W j) k) (b : Nat) :
    Live G s (2^b) ↔ bits k ≤ b := by
  apply price (upLive G s)
  exact ⟨(dynamic G s k).2 h.1,fun j q => h.2 j ((dynamic G s j).1 q)⟩

def fresh : Game (Option Bool) Unit Bool Unit where
  init := fun x => x = none
  safe := fun _ => True
  step := fun _ _ _ _ y => y ≠ none
  ok := fun x _ a _ _ => x = none ∨ x = some a

theorem firstFree : localOK fresh fresh.init () false := by
  intro x h
  exact ⟨⟨(),some true,by change some true ≠ none; simp⟩,fun _ _ _ => Or.inl h⟩

theorem need (f : Option Bool → S) {k} (h : Live fresh f k) :
    ∃ e : S → Nat, e (f (some true)) < k ∧ e (f (some false)) < k ∧
      e (f (some true)) ≠ e (f (some false)) := by
  obtain ⟨p,w⟩ := h
  let L := link fresh f k
  let m := p.update p.start () ((p.act p.start ()).1 (f none),())
  have r (a : Bool) : Reach L p m (some a) :=
    .more (c:=()) (o:=((p.act p.start ()).1 (f none),())) (.base (x:=none) rfl)
      ⟨rfl,by change some a ≠ none; simp⟩
  let e := (p.act m ()).1
  have q (a : Bool) : e (f (some a)) < k ∧ a = (p.act m ()).2 (e (f (some a))) := by
    have b := ((w m).2 () _ (r a)).2 (e (f (some a)),()) (some true)
      ⟨rfl,by change some true ≠ none; simp⟩
    exact ⟨b.1,Option.some.inj (b.2.resolve_left (by simp))⟩
  refine ⟨e,(q true).1,(q false).1,?_⟩
  intro eq
  have l := (q true).2
  rw [eq,← (q false).2] at l
  contradiction

theorem foreverOneBit : Least (Live fresh id) 2 := by
  constructor
  · apply (dynamic fresh id 2).2
    refine ⟨fun _ => True,trivial,fun B _ => ⟨fun _ _ => trivial,fun _ =>
      ⟨fun x => if x = some true then 1 else 0,fun i => decide (i = 1),?_,?_⟩⟩⟩
    · intro x _
      dsimp only [id]; split <;> decide
    · intro i
      refine ⟨?_,fun _ => trivial⟩
      rintro x ⟨_,rfl⟩
      refine ⟨⟨(),some true,by change some true ≠ none; simp⟩,fun _ _ _ => ?_⟩
      cases x with
      | none => exact Or.inl rfl
      | some b => cases b <;> right <;> rfl
  · intro j q
    obtain ⟨e,l,t,n⟩ := need id q
    omega

theorem blindImpossible : ¬∃ k, Live fresh (fun _ => ()) k := by
  rintro ⟨k,q⟩
  obtain ⟨e,_,_,n⟩ := need _ q
  exact n rfl
end Info

namespace Info
variable {X S Z A T : Type}
-- The criterion t becomes known only at the receiver. Only realized (t,z) pairs matter.
def Shared (s : X → S) (z : X → Z) (R : T → X → A → Prop) (k : Nat) :=
  ∃ (e : S → Fin k) (d : T → Z → Fin k → A), ∀ t x, R t x (d t (z x) (e (s x)))
theorem sharedIff (s : X → S) (z : X → Z)
    (R : T → X → A → Prop) (k : Nat) :
    Shared s z R k ↔ ∃ e : S → Fin k,
      ∀ t v i, ∃ a, ∀ x, z x = v → e (s x) = i → R t x a := by
  constructor
  · rintro ⟨e,d,h⟩
    refine ⟨e,fun t v i => ⟨d t v i,?_⟩⟩
    rintro x rfl rfl
    exact h t x
  · rintro ⟨e,h⟩
    exact ⟨e,fun t v i => (h t v i).choose,fun t x =>
      (h t (z x) (e (s x))).choose_spec x rfl rfl⟩

theorem familyPrice (s : X → S) (z : X → Z) (R : T → X → A → Prop)
    {k} (h : Least (Shared s z R) k) (b : Nat) [Nonempty X] :
    Shared s z R (2^b) ↔ bits k ≤ b := by
  apply price _ h
  rintro i j l ⟨e,d,g⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  let f : Fin j → Fin i := fun a => if p : a.val < i then ⟨a.val,p⟩ else e (s x)
  refine ⟨fun u => Fin.castLE l (e u),fun t v a => d t v (f a),?_⟩
  intro t y
  have q : f (Fin.castLE l (e (s y))) = e (s y) := by simp [f]
  dsimp only
  rw [q]
  exact g t y

theorem limitedUniversal (s : X → S) (z : X → Z) (k : Nat) :
    (∃ e : S → Fin k, Universal (fun x => (z x,e (s x)))) ↔
    ∃ e : S → Fin k, ∀ x y, z x = z y → e (s x) = e (s y) → x = y := by
  constructor
  · rintro ⟨e,h⟩
    exact ⟨e,fun x y l r => (universalIff _).1 h x y (Prod.ext l r)⟩
  · rintro ⟨e,h⟩
    exact ⟨e,(universalIff _).2 (fun x y q => h x y (congrArg Prod.fst q) (congrArg Prod.snd q))⟩

theorem noFiniteUniversal : ¬∃ (k : Nat) (e : Nat → Fin k), Universal e := by
  rintro ⟨k,e,h⟩
  have l := pigeon (n:=k+1) (fun x => e x.val)
    (fun x y q => Fin.ext ((universalIff e).1 h x.val y.val q))
  omega
end Info
#print axioms Info.attain
#print axioms Info.bitsIff
#print axioms Info.price
#print axioms Info.coverIff
#print axioms Info.upCode
#print axioms Info.staticPrice
#print axioms Info.zero
#print axioms Info.impossible
#print axioms Info.universalIff
#print axioms Info.pigeon
#print axioms Info.universalPrice
#print axioms Info.tailored
#print axioms Info.pairs
#print axioms Info.triple
#print axioms Info.postEq
#print axioms Info.dynamic
#print axioms Info.upLive
#print axioms Info.dynamicPrice
#print axioms Info.firstFree
#print axioms Info.need
#print axioms Info.foreverOneBit
#print axioms Info.blindImpossible
#print axioms Info.sharedIff
#print axioms Info.familyPrice
#print axioms Info.limitedUniversal
#print axioms Info.noFiniteUniversal
