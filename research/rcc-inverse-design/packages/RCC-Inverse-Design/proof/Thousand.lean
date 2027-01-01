import Drift
namespace Arrow.Drift
abbrev Three := Fin 3
def address (i : Three) := if i.val=0 then 0 else if i.val=1 then 505 else 636
def cycle (p : Three) := if p.val=0 then 7 else if p.val=1 then 11 else 13
-- Encode a shift in {-1,0,1} with an added 1 on both sides; the
-- modulus divides 1001, so the added circumference changes no residue.
def report (p : Three) (d : Bool) (i j e : Three) :=
  let offset := if d then address j + 1001 - address i else address i + 1001 - address j
  (offset + e.val) % cycle p

def bounded : Channel Three Three Nat :=
  fun p d i j y => ∃ e, report p d i j e=y
def clean : Channel Three Three Nat :=
  fun p d i j y => report p d i j 1=y

def diff (p i j : Three) :=
  ∀ a b, report p true i j a≠report p false i j b
instance decDiff (p i j : Three) : Decidable (diff p i j) := by unfold diff;infer_instance

theorem boundedEdge (p i j : Three) :
    edge bounded p i j ↔ diff p i j := by
  constructor
  · intro h a b eq
    exact h _ ⟨a,eq⟩ ⟨b,rfl⟩
  rintro h _ ⟨a,rfl⟩ ⟨b,e⟩
  exact h a b e.symm

theorem pairs : ∀ p i j, diff p i j ↔ i≠j ∧ i≠p ∧ j≠p := by decide +kernel

theorem needThree :
    ¬solvesIn bounded 0 ∧ ¬solvesIn bounded 1 ∧ solvesIn bounded 2 := by
  refine ⟨one _,?_,?_⟩
  · rw [two]
    rintro ⟨i,h⟩
    obtain ⟨j,k⟩ := h i
    exact ((pairs i i j).mp ((boundedEdge ..).mp k)).2.1 rfl
  apply (three bounded).mpr
  intro p
  have s : ∀ p : Three, p+1≠p+2 ∧ p+1≠p ∧ p+2≠p := by decide +kernel
  exact ⟨p+1,p+2,(boundedEdge ..).mpr ((pairs ..).mpr (s p))⟩

theorem cleanTwo : ¬solvesIn clean 0 ∧ solvesIn clean 1 := by
  refine ⟨one _,(two clean).mpr ⟨0,?_⟩⟩
  intro p
  have sep : ∀ p : Three, report p true 0 1 1 ≠ report p false 0 1 1 := by decide +kernel
  exact ⟨1,fun _ a b => sep p (a.trans b.symm)⟩
end Arrow.Drift
