import Refinement
/- Sharp transfer across every unobserved resource-independent physical continuation.
   A zero-clock occurrence in ANY old success cell forces physical quiet at that
   state. That fact transfers even when the other old cells omit the state. -/
namespace JointUniversal
open Drain Drain.Machine
variable {S Y : Type} (P Q : Y → Belief S)
def forced (s : S) := ∃ y c,P y ⟨s,0,c⟩
def Enough (y : Y) (v : Node S) :=
  forced P v.s ∨
    ((∃ t c,P y ⟨v.s,t,c⟩ ∧ t≤v.ticks) ∧
     (∃ t c,P y ⟨v.s,t,c⟩ ∧ c≤v.harm))
def Order := ∀ z,∃ y,∀ v,Q z v → Enough P y v

variable {W A O : Type}
def pass (M : Machine W A O) (e : S → W) (B : Belief S) :=
  ∃ p,∀ u,B u → M.behavior p ⟨e u.s,u.ticks,u.harm⟩

theorem sufficient (k : Order P Q) (M : Machine W A O) (e : S → W)
    (h : ∀ y,pass M e (P y)) : ∀ z,pass M e (Q z) := by
  intro z
  obtain ⟨y,l⟩ := k z
  obtain ⟨p,b⟩ := h y
  refine ⟨p,?_⟩
  intro v r
  rcases l v r with ⟨j,c,w⟩ | ⟨⟨t,a,w,f⟩,⟨t',a',w',f'⟩⟩
  · obtain ⟨q,d⟩ := h j
    have u := M.complete 0 (Nat.le_refl _) (d _ w)
    rw [run] at u
    exact M.sound (k:=0) (by rw [run];exact u)
  intro path t'' i j fwd
  have x := b _ w path t'' i j fwd
  have x' := b _ w' path t'' i j fwd
  exact ⟨Nat.le_trans x.1 f,Nat.le_trans x'.2.1 f',x.2.2⟩

-- A single separating machine. Each action is a candidate old certificate index.
-- No report reveals a budget. New physical state none is an absorbing terminal.
def test : Machine (Option S) Y Unit where
  quiet x := match x with | none => True | some s => forced P s
  idle x y := y=x
  benign _ _ := True
  authorized _ _ _ _ := True
  out x y _ w d c := w=none ∧ 0<d ∧ match x with
    | none => False
    | some s => ∀ t b,P y ⟨s,t,b⟩ → d≤t ∧ c≤b

theorem latch (x : Option S) (h : (test P).quiet x) : (test P).locked x := by
  intro v p
  have i : v=x := by
    induction p with
    | start b => exact b
    | more _ a ih => exact Eq.trans a ih
  exact ⟨i.symm ▸ h,fun _ _ => trivial⟩

theorem baseline (y : Y) : pass (test P) some (P y) := by
  refine ⟨fun _ => y,?_⟩
  rintro ⟨s,t,h⟩ b
  apply Machine.sound (k:=1)
  rw [run]
  refine ⟨⟨latch P _,?_⟩,?_⟩
  · intro live
    change ¬forced P s at live
    refine ⟨⟨(),none,1,0,rfl,by decide,?_⟩,?_⟩
    · change ∀ t c,P y ⟨s,t,c⟩ → 1≤t ∧ 0≤c
      intro t c g
      exact ⟨Nat.pos_of_ne_zero (fun e => live ⟨y,c,e ▸ g⟩),Nat.zero_le _⟩
    intro z w d c e
    exact ⟨trivial,e.2.1,e.2.2 t h b⟩
  rintro z v ⟨_,d,c,o,_,_⟩
  rw [run,o.1]
  exact ⟨trivial,latch P none trivial⟩

theorem necessary (good : ∀ z,pass (test P) some (Q z)) : Order P Q := by
  intro z
  obtain ⟨p,k⟩ := good z
  refine ⟨p [],?_⟩
  rintro ⟨s,t,c⟩ h
  by_cases y : forced P s
  · exact .inl y
  have ok := (test P).complete (t+1) (Nat.le_succ _) (k _ h)
  rw [run] at ok
  have bound := (ok.1.2 y).2
  right
  constructor
  · apply Classical.byContradiction
    intro e
    have x : (test P).out (some s) (p []) () none (t+1) 0 := by
      refine ⟨rfl,by omega,?_⟩
      change ∀ i j,P (p []) ⟨s,i,j⟩ → t+1≤i ∧ 0≤j
      intro i j w
      have q : ¬i≤t := fun u => e ⟨i,j,w,u⟩
      exact ⟨by omega,Nat.zero_le _⟩
    exact Nat.not_succ_le_self _ (bound _ _ _ _ x).2.2.1
  apply Classical.byContradiction
  intro e
  have x : (test P).out (some s) (p []) () none 1 (c+1) := by
    refine ⟨rfl,by decide,?_⟩
    change ∀ i j,P (p []) ⟨s,i,j⟩ → 1≤i ∧ c+1≤j
    intro i j w
    have q : ¬j≤c := fun u => e ⟨i,j,w,u⟩
    exact ⟨Nat.pos_of_ne_zero (fun r => y ⟨p [],j,r ▸ w⟩),by omega⟩
  exact Nat.not_succ_le_self _ (bound _ _ _ _ x).2.2.2

theorem universal :
    (∀ (W A O : Type) (M : Machine W A O) (e : S → W),
      (∀ y,pass M e (P y)) → ∀ z,pass M e (Q z)) ↔ Order P Q := by
  constructor
  · exact fun h => necessary P Q (h _ _ _ (test P) some (baseline P))
  exact fun k _ _ _ M e => sufficient P Q k M e

-- This single physical test is complete, not just a set-theoretic downset separator.
theorem oneTest :
    (∀ z,pass (test P) some (Q z)) ↔ Order P Q :=
  ⟨necessary P Q,fun h => sufficient P Q h _ _ (baseline P)⟩

def oldZero (y : Bool) : Belief Bool :=
  fun u => u.s=y ∧ u.ticks=0 ∧ u.harm=10
def joined (_ : Bool) : Belief Bool := fun u => u.ticks=0 ∧ u.harm=0
theorem zeroException :
    Order oldZero joined ∧ ¬ (∀ z,∃ y,JointOrder.Mix (oldZero y) (joined z)) := by
  constructor
  · exact fun _ => ⟨false,fun v _ => .inl ⟨v.s,10,rfl,rfl,rfl⟩⟩
  intro h
  obtain ⟨y,w⟩ := h false
  obtain ⟨u,⟨_,⟨t,i⟩⟩,_,_,q⟩ := w ⟨true,0,0⟩ ⟨rfl,rfl⟩
  have j : u.harm=10 := i.2.2
  change u.harm≤0 at q
  omega
end JointUniversal
