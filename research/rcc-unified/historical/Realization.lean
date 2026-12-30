import Scope

namespace Geometry
open Twin
variable {J : Type}
structure Rect where
  left : Nat
  right : Nat
  bottom : Nat
  top : Nat

def member (q : Rect) (x : Nat × Nat) :=
  q.left≤x.1 ∧ x.1≤q.right ∧ q.bottom≤x.2 ∧ x.2≤q.top
def contains (q : Rect) (n m : Nat) := q.right<n ∧ q.top<m
def convert (q : Rect) (n m : Nat) : Regime :=
   ⟨⟨q.left,n-1-q.right⟩,⟨q.bottom,m-1-q.top⟩⟩
theorem point (q : Rect) (n m : Nat) (h : contains q n m) (x) :
    inside (convert q n m) n m x ↔ member q x := by
  unfold contains at h
  simp only [convert,inside,inRange,member]
  omega
theorem rectangles (q : J → Rect) (n m K : Nat) (h : ∀ i, contains (q i) n m) :
    code (fun j => convert (q j) n m) n m K ↔
      ∃ P : Fin K → Nat × Nat, ∀ i,∃ k,member (q i) (P k) := by
  rw [price]
  exact exists_congr (fun _ => forall_congr' (fun i =>
    exists_congr (fun _ => point _ _ _ (h i) _)))

-- With a constant safe physical regime, even total one-step intervention
-- can coexist with an arbitrary graph-coloring requirement on the normal task.
def report (E : J → J → Prop) (i : J) (x : J × J) :=
    (x.1=x.2 ∨ E x.1 x.2) ∧ (i=x.1 ∨ i=x.2)
theorem live (E : J → J → Prop) (i : J) : ∃ x, report E i x :=
  ⟨(i,i),.inl rfl,.inl rfl⟩
def stable (_ : J) : Regime := ⟨⟨0,0⟩,⟨0,0⟩⟩
theorem coloring [Nonempty J] (E : J → J → Prop) (irr : ∀ i, ¬E i i) (K : Nat) :
    Coupled.possible stable 1 1 K (report E) id (live E) true ↔
    ∃ tag : J → Fin K,∀ i j,E i j → tag i ≠ tag j := by
  rw [Coupled.law]
  constructor
  · rintro ⟨_,t,l,_⟩
    refine ⟨t,?_⟩
    intro i j edge e
    have u : i=j := l i j (i,j) ⟨.inr edge,.inl rfl⟩ ⟨.inr edge,.inr rfl⟩ e
    subst j;exact irr i edge
  · rintro ⟨t,h⟩
    refine ⟨rfl,t,?_,fun _ _ _ => ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩⟩
    rintro i j ⟨x,y⟩ ⟨k,u⟩ ⟨_,v⟩ eq
    change i=x ∨ i=y at u
    change j=x ∨ j=y at v
    change x=y ∨ E x y at k
    change i=j
    rcases u with rfl|rfl <;> rcases v with rfl|rfl <;>
      first | rfl | exact k.elim id (fun l => False.elim (h _ _ l eq)) |
              exact k.elim Eq.symm (fun l => False.elim (h _ _ l eq.symm))
end Geometry
