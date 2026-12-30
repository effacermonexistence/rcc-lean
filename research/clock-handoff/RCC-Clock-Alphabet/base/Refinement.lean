import ResidualJoint
namespace JointOrder
open Drain.Machine
variable {S O : Type}

def LE (u v : Node S) := u.s=v.s ∧ u.ticks≤v.ticks ∧ u.harm≤v.harm
def Covers (A B : Belief S) := ∀ v,B v → ∃ u,A u ∧ LE u v
def Respects (F : Belief S → Prop) := ∀ A B,Covers A B → F A → F B

theorem identity (A : Belief S) : Covers A A :=
  fun v m => ⟨v,m,rfl,Nat.le_refl _,Nat.le_refl _⟩
theorem chain {A B C : Belief S} (x : Covers A B) (y : Covers B C) :
    Covers A C := by
  intro w i
  obtain ⟨v,q,e,g,m⟩ := y w i
  obtain ⟨u,r,a,b,c⟩ := x v q
  exact ⟨u,r,a.trans e,Nat.le_trans b g,Nat.le_trans c m⟩

-- Exact universal test, with the order of quantifiers explicit.
theorem allObjectives (P Q : O → Belief S) :
    (∀ F : Belief S → Prop, Respects F → (∀ y,F (P y)) → ∀ z,F (Q z)) ↔
    ∀ z,∃ y,Covers (P y) (Q z) := by
  constructor
  · intro h
    apply h (fun X => ∃ y,Covers (P y) X)
    · rintro A B b ⟨y,c⟩;exact ⟨y,chain c b⟩
    exact fun y => ⟨y,identity _⟩
  intro e F m p z
  obtain ⟨y,b⟩ := e z
  exact m _ _ b (p y)

-- For physical continuations with independent accounts we can do better:
-- different predecessor nodes may pay for different coordinates.
def Mix (A B : Belief S) := Covers (rectangle A) B
def Separable (F : Belief S → Prop) := ∀ A B,Mix A B → F A → F B
theorem selfMix (A : Belief S) : Mix A A := by
  rintro ⟨s,t,c⟩ b
  exact ⟨⟨s,t,c⟩,⟨⟨c,b⟩,⟨t,b⟩⟩,rfl,Nat.le_refl _,Nat.le_refl _⟩
theorem mixTrans {A B C : Belief S} (x : Mix A B) (y : Mix B C) : Mix A C := by
  intro v m
  obtain ⟨⟨s,t,c⟩,⟨⟨c',l⟩,⟨t',r⟩⟩,e,i,j⟩ := y v m
  obtain ⟨⟨w,a,b⟩,⟨u,_⟩,f,p,_⟩ := x ⟨s,t,c'⟩ l
  obtain ⟨⟨w',d,k⟩,⟨_,q⟩,g,_,z⟩ := x ⟨s,t',c⟩ r
  change w=s at f;change w'=s at g;subst w;subst w'
  exact ⟨⟨s,a,k⟩,⟨u,q⟩,e,Nat.le_trans p i,Nat.le_trans z j⟩

theorem allSeparable (P Q : O → Belief S) :
    (∀ F : Belief S → Prop,Separable F → (∀ y,F (P y)) → ∀ z,F (Q z)) ↔
      ∀ z,∃ y,Mix (P y) (Q z) := by
  constructor
  · intro h
    apply h (fun X => ∃ y,Mix (P y) X)
    · rintro A B b ⟨y,c⟩;exact ⟨y,mixTrans c b⟩
    exact fun y => ⟨y,selfMix _⟩
  intro e F m p z
  obtain ⟨y,b⟩ := e z
  exact m _ _ b (p y)

variable {A : Type} (M : Drain.Machine S A O)
def Achieves (B : Belief S) := ∃ p,∀ u,B u → M.behavior p u

theorem realSeparable : Separable (Achieves M) := by
  rintro X Y e ⟨p,g⟩
  refine ⟨p,?_⟩
  intro v b
  obtain ⟨w,q,r,i,j⟩ := e v b
  intro l s n m path
  have x := (M.rectangular X p).mp g w q l s n m (r.symm ▸ path)
  exact ⟨Nat.le_trans x.1 i,Nat.le_trans x.2.1 j,x.2.2⟩

theorem childTest [Nonempty A] (B : Belief S) (D : Nat) (a : A)
    (bound : ∀ u,B u → u.ticks≤D+1) :
    (∃ p : Drain.Controller O A,p []=a ∧ ∀ u,B u → M.behavior p u) ↔
     (∀ u,B u → M.ok u a) ∧ ∀ z,Achieves M (M.child B a z) := by
  rw [M.actionTest B D a bound]
  apply and_congr_right
  intro s
  apply forall_congr'
  intro z
  symm
  apply M.operational
  rintro v ⟨u,b,l,d,c,t,e,_⟩
  have := bound u b
  have := ((s _ b).2 l).2 z v.s d c t
  omega

theorem replaceMix [Nonempty A] (B : Belief S) (D : Nat) (a b : A)
    (bound : ∀ u,B u → u.ticks≤D+1)
    (enabled : ∀ u,B u → M.ok u b)
    (map : ∀ z,∃ y,Mix (M.child B a y) (M.child B b z))
    (first : ∃ p : Drain.Controller O A,p []=a ∧ ∀ u,B u → M.behavior p u) :
    ∃ q : Drain.Controller O A,q []=b ∧ ∀ u,B u → M.behavior q u := by
  exact (childTest M B D b bound).mpr ⟨enabled,
    (allSeparable _ _).mpr map _ (realSeparable M) ((childTest M B D a bound).mp first).2⟩

def two : Belief Unit := fun u => (u.ticks=1 ∧ u.harm=3) ∨ (u.ticks=3 ∧ u.harm=1)
def mid : Belief Unit := fun u => u.ticks=2 ∧ u.harm=2
theorem strict : Mix two mid ∧ ¬Covers two mid := by
  constructor
  · rintro v ⟨x,y⟩
    exact ⟨⟨v.s,1,1⟩,⟨⟨3,Or.inl ⟨rfl,rfl⟩⟩,⟨3,Or.inr ⟨rfl,rfl⟩⟩⟩,
      rfl,Nat.le_of_lt (by change 1<v.ticks;omega),Nat.le_of_lt (by change 1<v.harm;omega)⟩
  intro h
  obtain ⟨u,g,_,i,j⟩ := h ⟨(),2,2⟩ ⟨rfl,rfl⟩
  unfold two at g;change u.ticks≤2 at i;change u.harm≤2 at j
  omega
end JointOrder
