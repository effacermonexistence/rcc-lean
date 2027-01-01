import UCB
namespace Meaning
-- X can be full physical histories with the ORIGINAL reference monitor attached.
-- Only the actually delivered Z is available to the controller.
structure Plant (X Z A Y K : Type) where
  init : X → Prop
  step : X → A → Z → X → Prop
  safe : X → Prop
  allowed : X → A → Prop
  answer : X → Y
  openReq : K → X → Prop
  paid : K → X → A → Z → X → Prop

structure Machine (M Z A Y : Type) where
  start : M
  act : M → A
  update : M → Z → M
  read : M → Y

variable {X Z A Y K M : Type} (p : Plant X Z A Y K) (c : Machine M Z A Y)
def arc (s t : M × X) (z : Z) :=
  p.step s.2 (c.act s.1) z t.2 ∧ c.update s.1 z = t.1
def game : UCB.Game (M × X) K where
  seed s := s.1 = c.start ∧ p.init s.2
  edge s t := ∃ z, arc p c s t z
  ok s := p.safe s.2 ∧ p.allowed s.2 (c.act s.1) ∧
    ∃ z y, p.step s.2 (c.act s.1) z y
  wait k s t := p.openReq k s.2 ∧ ∃ z, arc p c s t z ∧
    ¬ p.paid k s.2 (c.act s.1) z t.2
  sub _ _ _ h := ⟨_,h.2.choose_spec.1⟩

-- Independent operational requirement: every outstanding request must get
-- actual service on every infinite labelled continuation, even if later erased.
def responds :=
  ∀ k (f : Nat → M × X) (z : Nat → Z), UCB.Reach (game p c) (f 0) →
    p.openReq k (f 0).2 → (∀ n, arc p c (f n) (f (n+1)) (z n)) →
    ∃ n, p.paid k (f n).2 (c.act (f n).1) (z n) (f (n+1)).2

def persistent := ∀ k x a z y, p.openReq k x → p.step x a z y →
  ¬ p.paid k x a z y → p.openReq k y

theorem responseIff (hp : persistent p) :
    ((∀ s, UCB.Reach (game p c) s → (game p c).ok s) ∧ responds p c)
      ↔ UCB.wins (game p c) := by
  classical
  constructor
  · rintro ⟨h,r⟩
    refine ⟨h,?_⟩
    rintro k ⟨f,i,w⟩
    let z := fun n => (w n).2.choose
    obtain ⟨n,d⟩ := r k f z i (w 0).1 (fun n => (w n).2.choose_spec.1)
    exact (w n).2.choose_spec.2 d
  · intro w
    refine ⟨w.1,?_⟩
    intro k f z i o h
    apply Classical.byContradiction
    intro b
    have unpaid (n : Nat) : ¬p.paid k (f n).2 (c.act (f n).1) (z n) (f (n+1)).2 :=
      fun d => b ⟨n,d⟩
    have live (n : Nat) : p.openReq k (f n).2 := by
      induction n with
      | zero => exact o
      | succ n ih => exact hp k _ _ _ _ ih (h n).1 (unpaid n)
    exact w.2 k ⟨f,i,fun n => ⟨live n,z n,h n,unpaid n⟩⟩

def exactRead := ∀ s, UCB.Reach (game p c) s → c.read s.1 = p.answer s.2
def possible (M : Type) := ∃ d : Machine M Z A Y,
  exactRead p d ∧ (∀ s, UCB.Reach (game p d) s → (game p d).ok s) ∧ responds p d

-- Local synthesis certificate without any reachability or infinite-trace premise.
def cover (M : Type) :=
  ∃ (B : M → X → Prop) (root : M) (r : K → M × X → M × X → Prop),
    (∀ x, p.init x → B root x) ∧ (∀ k, WellFounded (r k)) ∧
    ∀ m, ∃ (v : Y) (a : A),
      (∀ x, B m x → p.answer x = v ∧ p.safe x ∧ p.allowed x a ∧ ∃ z y, p.step x a z y) ∧
      ∀ z, ∃ j, ∀ x y, B m x → p.step x a z y →
        B j y ∧ ∀ k, p.openReq k x → ¬ p.paid k x a z y → r k (j,y) (m,x)

theorem joint (hp : persistent p) : possible p M ↔ cover p M := by
  classical
  constructor
  · rintro ⟨d,e,w⟩
    have win := (responseIff p d hp).mp w
    let R := UCB.Reach (game p d)
    refine ⟨fun m x => R (m,x),d.start,
      fun k t s => R s ∧ (game p d).wait k s t,fun _ h => .start ⟨rfl,h⟩,?_,?_⟩
    · intro k
      apply (Moving.wfIff _).mpr
      rintro ⟨f,b⟩
      exact win.2 k ⟨f,(b 0).1,fun n => (b n).2⟩
    · intro m
      refine ⟨d.read m,d.act m,fun x i => ⟨(e (m,x) i).symm,win.1 _ i⟩,?_⟩
      intro z
      exact ⟨d.update m z,fun x y i h =>
        ⟨.more i ⟨z,h,rfl⟩,fun k o u => ⟨i,o,z,⟨h,rfl⟩,u⟩⟩⟩
  · rintro ⟨B,b,r,i,w,h⟩
    let v := fun m => (h m).choose
    let a := fun m => (h m).choose_spec.choose
    have H := fun m => (h m).choose_spec.choose_spec
    let d : Machine M Z A Y := ⟨b,a,fun m z => ((H m).2 z).choose,v⟩
    let I := fun s : M × X => B s.1 s.2
    have base : ∀ s, (game p d).seed s → I s := by
      rintro ⟨m,x⟩ ⟨hm,hx⟩
      change m = b at hm
      subst m
      exact i x hx
    have trans (s t) (u : I s) (z) (q : arc p d s t z) :
        I t ∧ ∀ k, p.openReq k s.2 → ¬p.paid k s.2 (d.act s.1) z t.2 → r k t s := by
      rcases t with ⟨j,y⟩
      have eq : d.update s.1 z = j := q.2
      subst j
      exact ((H s.1).2 z).choose_spec s.2 y u q.1
    have step : ∀ s t, I s → (game p d).edge s t → I t := by
      rintro s t u ⟨z,q⟩
      exact (trans s t u z q).1
    refine ⟨d,?_,(responseIff p d hp).mpr ((UCB.boundary _).mpr
      ⟨I,r,base,fun s u => ((H s.1).1 s.2 u).2,step,?_⟩)⟩
    · intro s rs
      have u : I s := by
        induction rs with
        | start q => exact base _ q
        | more _ q ih => exact step _ _ ih q
      exact ((H s.1).1 s.2 u).1.symm
    · intro k
      refine ⟨w k,?_⟩
      rintro s t u ⟨o,z,q,l⟩
      exact (trans s t u z q).2 k o l
end Meaning
