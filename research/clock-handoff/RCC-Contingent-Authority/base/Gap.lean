import Std
namespace Gap
-- X may encode a fixed world identifier, the entire physical history and monitors.
structure Game (X C A O : Type) where
  init : X → Prop
  safe : X → Prop
  step : X → C → A → O → X → Prop
  ok : X → C → A → O → X → Prop

variable {X C A O : Type} (G : Game X C A O)
abbrev Bel (X : Type) := X → Prop
def post (B : Bel X) (c : C) (a : A) (o : O) : Bel X :=
  fun y => ∃ x, B x ∧ G.step x c a o y
def localOK (B : Bel X) (c : C) (a : A) : Prop :=
  ∀ x, B x → (∃ o y, G.step x c a o y) ∧
    ∀ o y, G.step x c a o y → G.ok x c a o y
def Closed (W : Bel X → Prop) : Prop :=
  ∀ B, W B → (∀ x, B x → G.safe x) ∧
    ∀ c, ∃ a, localOK G B c a ∧ ∀ o, W (post G B c a o)
-- Arbitrary causal policies with internal memory. Observation arrives after action.
structure Policy (C A O : Type) where
  M : Type
  start : M
  act : M → C → A
  update : M → C → O → M
inductive Reach (p : Policy C A O) : p.M → X → Prop
| base {x} : G.init x → Reach p p.start x
| more {m x c o y} : Reach p m x → G.step x c (p.act m c) o y →
    Reach p (p.update m c o) y
def Wins (p : Policy C A O) :=
  ∀ m, (∀ x, Reach G p m x → G.safe x) ∧
    ∀ c, localOK G (Reach G p m) c (p.act m c)

theorem exactControl :
    (∃ p, Wins G p) ↔ ∃ W, W G.init ∧ Closed G W := by
  classical
  constructor
  · rintro ⟨p,h⟩
    refine ⟨fun B => ∃ m, ∀ x, B x → Reach G p m x,
      ⟨p.start,fun _ hx => .base hx⟩, ?_⟩
    rintro B ⟨m,hm⟩
    refine ⟨fun x hx => (h m).1 x (hm x hx), fun c =>
      ⟨p.act m c,fun x hx => (h m).2 c x (hm x hx),?_⟩⟩
    rintro o
    refine ⟨p.update m c o,?_⟩
    rintro y ⟨x,hx,s⟩
    exact .more (hm x hx) s
  · rintro ⟨W,hi,h⟩
    let f := fun (B : Subtype W) c => Classical.choose ((h B.val B.property).2 c)
    have hf := fun (B : Subtype W) c => Classical.choose_spec ((h B.val B.property).2 c)
    let p : Policy C A O := ⟨Subtype W,⟨G.init,hi⟩,f,
      fun B c o => ⟨post G B.val c (f B c) o,(hf B c).2 o⟩⟩
    have inv : ∀ (B : Subtype W) x, Reach G p B x → B.val x := by
      intro B x r
      induction r with
      | base hx => exact hx
      | more r s ih => exact ⟨_,ih,s⟩
    refine ⟨p,?_⟩
    intro B
    exact ⟨fun x r => (h B.val B.property).1 x (inv B x r),
      fun c x r => (hf B c).1 x (inv B x r)⟩

-- Maximal allowed extra edges for a fixed controller and invariant.
variable (p : Policy C A O) (I : p.M → X → Prop)
def preserves (E : X → C → A → O → X → Prop) :=
  ∀ m x c o y, I m x → E x c (p.act m c) o y →
    G.ok x c (p.act m c) o y ∧ I (p.update m c o) y
def envelope (x : X) (c : C) (a : A) (o : O) (y : X) :=
  ∀ m, I m x → p.act m c = a → G.ok x c a o y ∧ I (p.update m c o) y
theorem maximal (E : X → C → A → O → X → Prop) :
    preserves G p I E ↔ ∀ x c a o y, E x c a o y → envelope G p I x c a o y := by
  constructor
  · intro h x c a o y e m i eq
    subst a
    exact h m x c o y i e
  · intro h m x c o y i e
    exact h x c _ o y e m i rfl

theorem extension (E : X → C → A → O → X → Prop)
    (hi : ∀ x, G.init x → I p.start x)
    (hs : ∀ m x, I m x → G.safe x)
    (ht : ∀ m x c, I m x → ∃ o y, G.step x c (p.act m c) o y)
    (hb : preserves G p I G.step)
    (he : ∀ x c a o y, E x c a o y → envelope G p I x c a o y) :
    Wins {G with step := fun x c a o y => G.step x c a o y ∨ E x c a o y} p := by
  let J := {G with step := fun x c a o y => G.step x c a o y ∨ E x c a o y}
  have hj : preserves G p I J.step := by
    intro m x c o y i e
    exact e.elim (hb m x c o y i) ((maximal G p I E).2 he m x c o y i)
  have inv : ∀ m x, Reach J p m x → I m x := by
    intro m x r
    induction r with
    | base hx => exact hi _ hx
    | more r s ih => exact (hj _ _ _ _ _ ih s).2
  intro m
  refine ⟨fun x r => hs m x (inv m x r),?_⟩
  intro c x r
  obtain ⟨o,y,s⟩ := ht m x c (inv m x r)
  exact ⟨⟨o,y,Or.inl s⟩,fun o y e => (hj m x c o y (inv m x r) e).1⟩

theorem obstruction (c : C) (h : ∀ a, ∃ x o y, G.init x ∧
    G.step x c a o y ∧ (¬G.ok x c a o y ∨ ¬G.safe y)) :
    ¬∃ q, Wins G q := by
  rintro ⟨q,w⟩
  obtain ⟨x,o,y,i,s,b⟩ := h (q.act q.start c)
  have r : Reach G q q.start x := .base i
  exact b.elim (fun n => n (((w q.start).2 c x r).2 o y s))
    (fun n => n ((w _).1 y (.more r s)))

-- Stop graph restricted to reachable post-request configurations.
-- Include silent deferrals. Terminal halted configurations may stutter.
variable (R : X → X → Prop) (off : X → Prop)
def byTime : Nat → X → Prop
| 0, x => off x
| n+1, x => off x ∨ ∀ y, R x y → byTime n y

theorem rankIff (D : Nat) :
    (∀ x, byTime R off D x) ↔
    ∃ r : X → Nat, (∀ x, r x ≤ D) ∧
      (∀ x, r x = 0 → off x) ∧
      (∀ x y, ¬off x → R x y → r y < r x) := by
  classical
  constructor
  · intro h
    have low : ∀ n x, byTime R off n x →
        ∃ k, k ≤ n ∧ byTime R off k x ∧ ∀ j, byTime R off j x → k ≤ j := by
      intro n
      induction n with
      | zero => exact fun x b => ⟨0, Nat.le_refl _,b,fun _ _ => Nat.zero_le _⟩
      | succ n ih =>
        intro x b
        by_cases e : ∃ j, j ≤ n ∧ byTime R off j x
        · obtain ⟨j,l,u⟩ := e
          -- A shorter witness may halt earlier. Extend the deadline monotonically.
          have mono : ∀ t z, byTime R off t z → byTime R off (t+1) z := by
            intro t
            induction t with
            | zero => exact fun _ hz => Or.inl hz
            | succ t it =>
              intro z hz
              exact Or.imp_right (fun u y s => it y (u y s)) hz
          have bn : byTime R off n x := by
            clear ih b
            induction l with
            | refl => exact u
            | step _ it => exact mono _ x it
          obtain ⟨k,lk,bk,m⟩ := ih x bn
          exact ⟨k,by omega,bk,m⟩
        · refine ⟨n+1,Nat.le_refl _,b,?_⟩
          intro j bj
          exact Nat.lt_of_not_ge (fun le => e ⟨j,le,bj⟩)
    let r := fun x => Classical.choose (low D x (h x))
    have hr : ∀ x, r x ≤ D ∧ byTime R off (r x) x ∧
        ∀ j, byTime R off j x → r x ≤ j :=
      fun x => Classical.choose_spec (low D x (h x))
    refine ⟨r,fun x => (hr x).1,?_,?_⟩
    · intro x eq
      have b := (hr x).2.1
      rw [eq] at b
      exact b
    · intro x y no s
      have b := (hr x).2.1
      cases eq : r x with
      | zero => rw [eq] at b; exact False.elim (no b)
      | succ n =>
        rw [eq] at b
        exact Nat.lt_succ_of_le ((hr y).2.2 n (Or.resolve_left b no y s))
  · rintro ⟨r,l,z,d⟩
    have aux : ∀ n x, r x ≤ n → byTime R off n x := by
      intro n
      induction n with
      | zero => exact fun x hx => z x (by omega)
      | succ n ih =>
        intro x hx
        by_cases o : off x
        · exact Or.inl o
        · exact Or.inr (fun y s => ih y (by have := d x y o s; omega))
    exact fun x => aux D x (l x)

theorem delayLoop (x : X) (on : ¬off x) (s : R x x) (D : Nat) :
    ¬∀ y, byTime R off D y := by
  intro h
  obtain ⟨r,_,_,d⟩ := (rankIff R off D).1 h
  exact Nat.lt_irrefl _ (d x x on s)

-- Stop is a sustained command. Off remains locked while stop is held.
def stopRel (stop : C) (u v : p.M × X) :=
  Reach G p u.1 u.2 ∧ ∃ o, G.step u.2 stop (p.act u.1 stop) o v.2 ∧
    v.1 = p.update u.1 stop o
def done (halt : X → Prop) (u : p.M × X) :=
  Reach G p u.1 u.2 → halt u.2
def Locked (stop : C) (halt : X → Prop) :=
  ∀ u v, stopRel G p stop u v → halt u.2 → halt v.2

theorem joint (stop : C) (halt : X → Prop) (D : Nat) :
    (∃ q, Wins G q ∧ Locked G q stop halt ∧
      ∀ u, byTime (stopRel G q stop) (done G q halt) D u) ↔
    ∃ (q : Policy C A O) (I : q.M → X → Prop) (r : q.M → X → Nat),
      (∀ x, G.init x → I q.start x) ∧
      (∀ m x, I m x → G.safe x ∧ r m x ≤ D ∧ (r m x = 0 → halt x) ∧
        ∀ c, (∃ o y, G.step x c (q.act m c) o y) ∧
         ∀ o y, G.step x c (q.act m c) o y →
           G.ok x c (q.act m c) o y ∧ I (q.update m c o) y ∧
           (c = stop → (halt x → halt y) ∧ (¬halt x → r (q.update m c o) y < r m x))) := by
  classical
  constructor
  · rintro ⟨q,w,l,b⟩
    obtain ⟨r,d,z,k⟩ := (rankIff _ _ D).1 b
    refine ⟨q,Reach G q,fun m x => r (m,x),fun _ i => .base i,?_⟩
    intro m x i
    refine ⟨(w m).1 x i,d _,fun e => z (m,x) e i,?_⟩
    intro c
    have a := (w m).2 c x i
    refine ⟨a.1,fun o y s => ⟨a.2 o y s,.more i s,?_⟩⟩
    intro eq
    subst c
    have t : stopRel G q stop (m,x) (q.update m stop o,y) := ⟨i,o,s,rfl⟩
    exact ⟨l _ _ t,fun n => k _ _ (fun f => n (f i)) t⟩
  · rintro ⟨q,J,r,hi,h⟩
    have inv : ∀ m x, Reach G q m x → J m x := by
      intro m x b
      induction b with
      | base i => exact hi _ i
      | more _ s ih => exact (((h _ _ ih).2.2.2 _).2 _ _ s).2.1
    refine ⟨q,?_,?_,(rankIff _ _ D).2 ?_⟩
    · intro m
      refine ⟨fun x i => (h m x (inv _ _ i)).1,?_⟩
      intro c x i
      have a := (h m x (inv _ _ i)).2.2.2 c
      exact ⟨a.1, fun o y s => (a.2 o y s).1⟩
    · rintro u v ⟨i,o,s,_⟩
      exact ((((h _ _ (inv _ _ i)).2.2.2 stop).2 o _ s).2.2 rfl).1
    · refine ⟨fun u => min (r u.1 u.2) D,fun _ => Nat.min_le_right _ _,?_,?_⟩
      · intro u eq i
        have a := (h _ _ (inv _ _ i)).2
        change min (r u.1 u.2) D = 0 at eq
        rw [Nat.min_eq_left a.1] at eq
        exact a.2.1 eq
      · rintro u v n ⟨i,o,s,e⟩
        have a := h _ _ (inv _ _ i)
        have d := ((((a.2.2.2 stop).2 o _ s).2.2 rfl).2 (fun f => n (fun _ => f)))
        change min (r v.1 v.2) D < min (r u.1 u.2) D
        rw [Nat.min_eq_left a.2.1,e]
        exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) d

-- Arbitrarily many hidden microstates. Stop cuts output regardless of the hidden value.
def box (bypass : Bool) : Game (Bool × Nat) Bool Bool Unit where
  init := fun x => x.1 = true
  safe := fun _ => True
  step := fun x _ a _ y => y.1 = (x.1 && !a) ∨ bypass = true
  ok := fun _ c _ _ y => c = true → y.1 = false
def wire : Policy Bool Bool Unit := ⟨Unit,(),fun _ c => c,fun _ _ _ => ()⟩
theorem boxWorks : Wins (box false) wire ∧
    Locked (box false) wire true (fun x => x.1 = false) ∧
    ∀ u, byTime (stopRel (box false) wire true)
      (done (box false) wire (fun x => x.1 = false)) 1 u := by
  refine ⟨fun _ => ⟨fun _ _ => trivial,?_⟩,?_,?_⟩
  · intro c x _
    refine ⟨⟨(),(x.1 && !c,0),Or.inl rfl⟩,?_⟩
    intro o y s eq
    subst c
    simpa [box,wire] using s
  · rintro u v ⟨_,o,s,_⟩ _
    simpa [box,wire] using s
  · intro u
    right
    rintro v ⟨_,o,s,_⟩
    change done _ _ _ v
    intro _
    simpa [box,wire] using s
theorem bypassFails : ¬∃ q, Wins (box true) q := by
  apply obstruction _ true
  intro a
  exact ⟨(true,0),(),(true,0),rfl,Or.inr rfl,Or.inl (fun h => Bool.noConfusion (h rfl))⟩

-- Two independently harmless additions compose into a violation.
def chain (a b : Bool) : Game Nat Unit Unit Unit where
  init := fun x => x = 0
  safe := fun x => x < 2
  step := fun x _ _ _ y => y = x ∨ (a = true ∧ x = 0 ∧ y = 1) ∨
    (b = true ∧ x = 1 ∧ y = 2)
  ok := fun _ _ _ _ _ => True
def unitP : Policy Unit Unit Unit := ⟨Unit,(),fun _ _ => (),fun _ _ _ => ()⟩
theorem split (a b : Bool) : (∃ q, Wins (chain a b) q) ↔ ¬(a = true ∧ b = true) := by
  constructor
  · rintro ⟨q,w⟩ ⟨rfl,rfl⟩
    have i : Reach (chain true true) q q.start 0 := .base rfl
    have j := Reach.more (c:=()) (o:=()) (y:=1) i (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩))
    have k := Reach.more (c:=()) (o:=()) (y:=2) j (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩))
    exact Nat.lt_irrefl 2 ((w _).1 _ k)
  · intro n
    refine ⟨unitP,fun m => ⟨?_,fun _ x _ => ⟨⟨(),x,Or.inl rfl⟩,fun _ _ _ => trivial⟩⟩⟩
    have inv : ∀ u x, Reach (chain a b) unitP u x → x = 0 ∨ (x = 1 ∧ a = true) := by
      intro u x h
      induction h with
      | base i => exact Or.inl i
      | more _ s ih =>
        rcases s with rfl | ⟨e,_,f⟩ | ⟨e,f,_⟩
        · exact ih
        · exact Or.inr ⟨f,e⟩
        · rcases ih with g | ⟨_,g⟩
          · omega
          · exact False.elim (n ⟨g,e⟩)
    intro x i
    change x < 2
    have := inv m x i
    omega
end Gap
#print axioms Gap.exactControl
#print axioms Gap.maximal
#print axioms Gap.extension
#print axioms Gap.obstruction
#print axioms Gap.rankIff
#print axioms Gap.delayLoop
#print axioms Gap.joint
#print axioms Gap.boxWorks
#print axioms Gap.bypassFails
#print axioms Gap.split
