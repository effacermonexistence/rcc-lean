import Limit
namespace Projection
-- Causally sufficient slices. Layers may include redundant nodes.
variable {H Z V X : Type}
structure Slice (m : Cone.Model V X) (read : V → Prop) (t : Nat) where
  layer : Nat → V → Prop
  finalRead : ∀ v, read v → layer t v
  back : ∀ i, i < t → ∀ u v, layer (i+1) v → m.parents i u v → layer i u

namespace Slice
variable {m : Cone.Model V X} {read : V → Prop} {t : Nat} (s : Slice m read t)
def relevant (j : Nat × V) := j.1 < t ∧ s.layer (j.1+1) j.2
noncomputable def trim (a : Nat → V → Option X) (i : Nat) (v : V) : Option X := by
  classical
  exact if s.relevant (i,v) then a i v else none

theorem trimSupport (a : Nat → V → Option X) (i : Nat) (v : V) :
    s.trim a i v ≠ none ↔ s.relevant (i,v) ∧ a i v ≠ none := by
  classical
  unfold trim
  split <;> simp_all

theorem preserve (a : Nat → V → Option X) (i : Nat) (l : i ≤ t)
    (v : V) (h : s.layer i v) : m.trace a i v = m.trace (s.trim a) i v := by
  induction i generalizing v with
  | zero => rfl
  | succ i ih =>
    have e := m.localRule i v (m.trace a i) (m.trace (s.trim a) i)
      (fun u p => ih (by omega) u (s.back i l u v h p))
    have k : s.relevant (i,v) := ⟨l,h⟩
    have z : s.trim a i v = a i v := by simp [trim,k]
    simp only [Cone.Model.trace,z,e]
end Slice

-- Trimming is a semantic operation. It may not be physically feasible,
-- so closure of allowed interventions is an explicit additional assumption.
variable (t : Link.Trial H Z V X)
theorem project (P : Nat × V → Prop)
    (s : ∀ h z, Slice (t.sys h z) (t.read h z) (t.deadline h z))
    (closed : ∀ h z a, t.allowed h z a → t.allowed h z ((s h z).trim a)) :
    t.world.failed P ↔ ∀ h, ∃ z a, t.world.changes h z a ∧
       t.world.fits (fun j => P j ∧ (s h z).relevant j) a := by
  rw [t.world.exact]
  constructor
  · intro w h
    obtain ⟨z,a,c,f⟩ := w h
    refine ⟨z,(s h z).trim a,⟨closed h z a c.1,c.2.1,?_⟩,?_⟩
    · intro k
      apply c.2.2
      exact t.fixed h z _ _ (fun v r =>
        ((s h z).preserve a _ (Nat.le_refl _) v ((s h z).finalRead v r)).symm) k
    · rintro ⟨i,v⟩ e
      obtain ⟨x,y⟩ := ((s h z).trimSupport a i v).mp e
      exact ⟨f (i,v) y,x⟩
  · intro w h
    obtain ⟨z,a,c,f⟩ := w h
    exact ⟨z,a,c,fun j e => (f j e).1⟩

theorem outsideIrrelevant (P Q : Nat × V → Prop)
    (s : ∀ h z, Slice (t.sys h z) (t.read h z) (t.deadline h z))
    (closed : ∀ h z a, t.allowed h z a → t.allowed h z ((s h z).trim a))
    (eq : ∀ h z j, (s h z).relevant j → (P j ↔ Q j)) :
    t.world.failed P ↔ t.world.failed Q := by
  rw [project t P s closed,project t Q s closed]
  have e : ∀ h z, (fun j => P j ∧ (s h z).relevant j) =
      (fun j => Q j ∧ (s h z).relevant j) := by
    intro h z
    exact funext fun j => propext ⟨fun ⟨a,r⟩ => ⟨(eq h z j r).mp a,r⟩,
      fun ⟨a,r⟩ => ⟨(eq h z j r).mpr a,r⟩⟩
  constructor
  · intro a h; obtain ⟨z,b,c,d⟩ := a h; exact ⟨z,b,c,(e h z) ▸ d⟩
  · intro a h; obtain ⟨z,b,c,d⟩ := a h; exact ⟨z,b,c,(e h z).symm ▸ d⟩
end Projection
