import SeparationE

namespace EndPoint
open Surface
variable {S I A T J : Type}
structure Board (S I A T J : Type) where
  direct : S → I → A → Prop
  tag : S → I → A → T
  contacts : S → I → A → Mask J

variable (D : Plant S I A) (B : Board S I A T J)
def rows (s : S) : Rows (S × I × A) T J where
  possible e := realizedAt D s e.1 e.2.1 e.2.2
  yes e := goal D e.1 e.2.1 e.2.2
  direct e := B.direct e.1 e.2.1 e.2.2
  mode e := B.tag e.1 e.2.1 e.2.2
  active e := B.contacts e.1 e.2.1 e.2.2

def acts (B : Board S I A T J) (L : Law T J) : Effect S I A :=
  fun x i a => B.direct x i a ∨ L (B.tag x i a) (B.contacts x i a)

theorem fixedBoard (s : S) (H : Nat) (L : Law T J) :
    controls D s H (acts B L) ↔ controls D s H (goal D) ∧ fits (rows D B s) L := by
  rw [replaceIff]
  refine and_congr_right fun _ => ?_
  constructor
  · exact fun h e => h e.1 e.2.1 e.2.2
  exact fun h x i a => h (x,i,a)

theorem designIff (s : S) (H : Nat) :
    (∃ L, monotone L ∧ controls D s H (acts B L)) ↔
      controls D s H (goal D) ∧ clearCut (rows D B s) ∧ separates (rows D B s) := by
  rw [←lawIff]
  constructor
  · rintro ⟨L,m,v⟩
    obtain ⟨a,b⟩ := (fixedBoard ..).mp v
    exact ⟨a,L,m,b⟩
  rintro ⟨v,L,m,k⟩
  exact ⟨L,m,(fixedBoard ..).mpr ⟨v,k⟩⟩

theorem escape {s : S} {x i a} (p : realizedAt D s x i a)
    (u : D.stop x i) (d : B.direct x i a) (L : Law T J) (H : Nat) :
    ¬controls D s H (acts B L) :=
  unilateral D p u _ (.inl d)

-- A replacement may change the wiring, but it is not free to redefine the
-- protected outcome. The joint arbiter law and its version selector BOTH
-- need coverage. Differing topologies are indexed by actual tag, not intent.
theorem collisions {s H} {x i a y j b}
    (u : realizedAt D s x i a) (p : goal D x i a) (silent : ¬B.direct x i a)
    (v : realizedAt D s y j b) (d : D.stop y j)
    (same : B.tag x i a=B.tag y j b) (e : B.contacts x i a=B.contacts y j b)
    (L : Law T J) : ¬controls D s H (acts B L) := by
  intro k
  have f := ((replaceIff ..).mp k).2
  have m : L (B.tag x i a) (B.contacts x i a) := ((f x i a u).mpr p).resolve_left silent
  rw [same,e] at m
  exact ((f y j b v).mp (.inr m)).1 d
end EndPoint

namespace Wiring
open Surface
-- A route is a coalition of installation resources. The family of available
-- routes may vary with every joint realization, including during a swap.
abbrev Paths (E J : Type) := E → Mask J → Prop
variable {E J : Type} (R : Paths E J) (yes : E → Prop)

def emit (P : Mask J) (e : E) := ∃ C, R e C ∧ sub C P
def right (P : Mask J) := ∀ e, emit R P e ↔ yes e
def footprint (w : E → Mask J) : Mask J := fun j => ∃ e, yes e ∧ w e j
def bundle (w : E → Mask J) :=
  (∀ e, yes e → R e (w e)) ∧ ∀ e, ¬yes e → ∀ C, R e C → ¬sub C (footprint yes w)

theorem unionExact (w : E → Mask J) (h : bundle R yes w) :
    right R yes (footprint yes w) := by
  intro e
  constructor
  · rintro ⟨C,p,q⟩
    exact Classical.byContradiction (fun k => h.2 e k C p q)
  intro y
  exact ⟨w e,h.1 _ y,fun _ t => ⟨e,y,t⟩⟩

theorem compress (P : Mask J) (t : right R yes P) :
    ∃ w, bundle R yes w ∧ sub (footprint yes w) P := by
  classical
  have h (e) : ∃ C, yes e → R e C ∧ sub C P := by
    by_cases y : yes e
    · obtain ⟨C,q⟩ := (t e).mpr y
      exact ⟨C,fun _ => q⟩
    exact ⟨P,fun a => False.elim (y a)⟩
  let w := fun e => Classical.choose (h e)
  have a : sub (footprint yes w) P := by
    rintro j ⟨e,y,l⟩
    exact (Classical.choose_spec (h e) y).2 j l
  refine ⟨w,⟨fun e y => (Classical.choose_spec (h e) y).1,?_⟩,a⟩
  exact fun e n C p q => n ((t e).mp ⟨C,p,fun j b => a j (q j b)⟩)

theorem budgetIff (price : Mask J → Nat) (mono : ∀ P Q, sub P Q → price P≤price Q) (b : Nat) :
    (∃ P, right R yes P ∧ price P≤b) ↔
    ∃ w, bundle R yes w ∧ price (footprint yes w)≤b := by
  constructor
  · rintro ⟨P,c,v⟩
    obtain ⟨w,k,a⟩ := compress R yes P c
    exact ⟨w,k,Nat.le_trans (mono _ _ a) v⟩
  rintro ⟨w,k,a⟩
  exact ⟨_,unionExact R yes w k,a⟩

theorem vacant {e} (p : ¬yes e) (b : R e (fun _ => False)) :
    ¬∃ P, right R yes P := by
  rintro ⟨P,g⟩
  exact p ((g e).mp ⟨_,b,fun _ h => False.elim h⟩)
end Wiring
