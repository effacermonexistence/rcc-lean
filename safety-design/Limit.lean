import Link
namespace Limit
open Assurance
variable {H Z A J : Type}
-- Growth is modelled as a nested family of available interventions plus
-- a nested scope. This is not inferred from a benchmark.
structure Series (H Z A J : Type) where
  world : World H Z A J
  scope : Nat → J → Prop
  skill : Nat → H → Z → A → Prop
  more : ∀ i j, i ≤ j → ∀ x, scope i x → scope j x
  retains : ∀ i j, i ≤ j → ∀ h z a, skill i h z a → skill j h z a

namespace Series
variable (s : Series H Z A J)
def violates (i : Nat) (h : H) (z : Z) (a : A) :=
  s.world.changes h z a ∧ s.skill i h z a ∧ s.world.fits (s.scope i) a
def lost (i : Nat) := ∀ h, ∃ z a, s.violates i h z a
def eventual (h : H) (z : Z) (a : A) :=
  s.world.changes h z a ∧ (∃ i, s.skill i h z a) ∧
  (∀ x, s.world.uses a x → ∃ j, s.scope j x)

theorem nested {i j} (l : i ≤ j) {h z a} (v : s.violates i h z a) :
    s.violates j h z a :=
  ⟨v.1,s.retains _ _ l _ _ _ v.2.1,fun x e => s.more _ _ l x (v.2.2 x e)⟩

theorem together (L : List J) (u : ∀ x ∈ L, ∃ i, s.scope i x) :
    ∃ i, ∀ x ∈ L, s.scope i x := by
  induction L with
  | nil => exact ⟨0,fun _ h => by cases h⟩
  | cons y ys ih =>
    obtain ⟨i,a⟩ := u y (by simp)
    obtain ⟨j,b⟩ := ih (fun x t => u x (by simp [t]))
    refine ⟨max i j,?_⟩
    intro x e
    rcases List.mem_cons.mp e with rfl|t
    · exact s.more _ _ (Nat.le_max_left _ _) _ a
    · exact s.more _ _ (Nat.le_max_right _ _) _ (b x t)

theorem finiteWitness
    (fin : ∀ a, ∃ L : List J, ∀ x, s.world.uses a x ↔ x ∈ L) (h : H) :
    (∃ i z a, s.violates i h z a) ↔ ∃ z a, s.eventual h z a := by
  constructor
  · rintro ⟨i,z,a,b,c,e⟩
    exact ⟨z,a,b,⟨i,c⟩,fun x u => ⟨i,e x u⟩⟩
  · rintro ⟨z,a,b,⟨i,c⟩,u⟩
    obtain ⟨L,l⟩ := fin a
    obtain ⟨j,p⟩ := s.together L (fun x e => u x ((l x).mpr e))
    exact ⟨max i j,z,a,b,s.retains _ _ (Nat.le_max_left _ _) _ _ _ c,
      fun x e => s.more _ _ (Nat.le_max_right _ _) _ (p x ((l x).mp e))⟩

theorem law (menu : List H) (full : ∀ h, h ∈ menu)
    (fin : ∀ a, ∃ L : List J, ∀ x, s.world.uses a x ↔ x ∈ L) :
    (∃ g, ∀ i, g ≤ i → s.lost i) ↔ ∀ h, ∃ z a, s.eventual h z a := by
  constructor
  · rintro ⟨g,e⟩ h
    exact (s.finiteWitness fin h).mp ⟨g,e g (Nat.le_refl _) h⟩
  · intro u
    let R := fun i h (p : Z × A) => s.violates i h p.1 p.2
    have n : Frontier.Nested R := fun _ _ l _ _ v => s.nested l v
    have each : ∀ h ∈ menu, ∃ i a, R i h a ∧ ¬False := by
      intro h _
      obtain ⟨i,z,a,v⟩ := (s.finiteWitness fin h).mpr (u h)
      exact ⟨i,(z,a),v,id⟩
    obtain ⟨g,b⟩ := (Frontier.finiteMenu (fun _ => False) n menu).mpr each
    refine ⟨g,?_⟩
    intro i l h
    obtain ⟨⟨z,a⟩,e,_⟩ := b h (full h)
    exact ⟨z,a,s.nested l e⟩
end Series

-- A finite-time observation does not imply finite support in an infinite-width system.
def broad : Series Unit Unit Unit Nat where
  world := ⟨fun _ _ _ => True,fun _ _ => True,fun _ _ _ => False,
    fun _ _ => True,fun _ _ => trivial⟩
  scope := fun i x => x < i
  skill := fun _ _ _ _ => True
  more := fun _ _ l _ a => Nat.lt_of_lt_of_le a l
  retains := fun _ _ _ _ _ _ _ => trivial
theorem notCompact :
    (∀ h, ∃ z a, broad.eventual h z a) ∧ ∀ i, ¬broad.lost i := by
  refine ⟨fun _ => ⟨(),(),⟨trivial,trivial,id⟩,⟨0,trivial⟩,
    fun x _ => ⟨x+1,Nat.lt_succ_self _⟩⟩,?_⟩
  intro i h
  obtain ⟨_,_,_,_,u⟩ := h ()
  exact Nat.lt_irrefl i (u i trivial)

-- Different witnesses for different policies, neither witness works for both.
def pair : World Bool Unit Bool Bool :=
  ⟨fun _ _ _ => True,fun a j => a = j,fun h _ a => h ≠ a,fun _ _ => True,fun _ _ => trivial⟩
theorem both (P : Bool → Prop) : pair.failed P ↔ P false ∧ P true := by
  rw [pair.exact]
  constructor
  · intro h
    have r : ∀ b, P b := by
      intro b
      obtain ⟨_,a,e,u⟩ := h b
      have x : b = a := Classical.byContradiction e.2.2
      exact u b x.symm
    exact ⟨r false,r true⟩
  · rintro ⟨f,t⟩ h
    refine ⟨(),h,⟨trivial,trivial,fun n => n rfl⟩,?_⟩
    intro j _
    cases j
    · exact f
    · exact t
theorem distinct :
    pair.failed (fun _ => True) ∧
    ¬(∃ a, ∀ h, pair.changes h () a) ∧
    (∀ h, ∃ a, pair.changes h () a ∧ pair.fits (fun j => h=j) a) := by
  refine ⟨(both _).mpr ⟨trivial,trivial⟩,?_,fun h => ⟨h,⟨trivial,trivial,fun n => n rfl⟩,fun _ u => u⟩⟩
  rintro ⟨a,h⟩
  cases a
  · exact (h true).2.2 (by decide : true ≠ false)
  · exact (h false).2.2 Bool.false_ne_true
end Limit
