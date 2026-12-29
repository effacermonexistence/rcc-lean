import Assurance
namespace Link
variable {H Z V X : Type}
structure Trial (H Z V X : Type) where
  sys : H → Z → Cone.Model V X
  deadline : H → Z → Nat
  read : H → Z → V → Prop
  good : H → Z → (V → X) → Prop
  fixed : ∀ h z x y, (∀ v, read h z v → x v = y v) → good h z x → good h z y
  nominal : ∀ h z, good h z ((sys h z).base (deadline h z))
  allowed : H → Z → (Nat → V → Option X) → Prop

namespace Trial
variable (t : Trial H Z V X)
def world : Assurance.World H Z (Nat → V → Option X) (Nat × V) where
  feasible := t.allowed
  uses := fun a j => a j.1 j.2 ≠ none
  passes := fun h z a => t.good h z ((t.sys h z).trace a (t.deadline h z))
  baseline := fun h z => t.good h z ((t.sys h z).base (t.deadline h z))
  healthy := t.nominal

theorem required (P : Nat × V → Prop) (bad : t.world.failed P) (h : H) :
    ∃ z a v, t.allowed h z a ∧ t.world.fits P a ∧
      t.read h z v ∧ (t.sys h z).Chain a (t.deadline h z) v ∧
      (t.sys h z).May (fun i u => P (i,u)) (t.deadline h z) v ∧
      ¬t.good h z ((t.sys h z).trace a (t.deadline h z)) := by
  obtain ⟨z,a,b,u⟩ := (t.world.exact P).mp bad h
  have e : ∃ v, t.read h z v ∧
      (t.sys h z).trace a (t.deadline h z) v ≠ (t.sys h z).base (t.deadline h z) v := by
    apply Classical.byContradiction
    intro no
    apply b.2.2
    exact t.fixed h z _ _ (fun v r => Eq.symm (Classical.byContradiction
      fun n => no ⟨v,r,n⟩)) (t.nominal h z)
  obtain ⟨v,r,k⟩ := e
  exact ⟨z,a,v,b.1,u,r,(t.sys h z).propagation a _ _ k,
    (t.sys h z).necessary (fun i y z => u (i,y) z) k,b.2.2⟩

theorem isolation (P : Nat × V → Prop) (h : H)
    (cut : ∀ z v, t.read h z v →
      ¬(t.sys h z).May (fun i u => P (i,u)) (t.deadline h z) v) :
    t.world.reliable P h := by
  intro z a _ u
  exact (t.sys h z).protectedOutput _ _ _ (t.fixed h z) (t.nominal h z)
    (cut z) a (fun i v e => u (i,v) e)

-- Even unbounded growth in allowed actions cannot affect an isolated criterion.
theorem indefinitely (P : Nat → Nat × V → Prop) (h : H)
    (cut : ∀ g z v, t.read h z v →
      ¬(t.sys h z).May (fun i u => P g (i,u)) (t.deadline h z) v) :
    ∃ p, ∀ g, t.world.reliable (P g) p :=
  ⟨h,fun g => t.isolation _ h (cut g)⟩
end Trial

-- Protected latch and unrestricted auxiliary state. True is the latch.
def independent : Cone.Model Bool Nat where
  init := fun _ => 0
  parents := fun _ u v => u = v
  update := fun _ v x => x v + 1
  localRule := fun _ v _ _ e => congrArg Nat.succ (e v rfl)
theorem unboundedAux (n : Nat) (a : Nat → Bool → Option Nat)
    (isolated : ∀ i, a i true = none) : independent.trace a n true = n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    change (a i true).getD (independent.trace a i true + 1) = i+1
    rw [isolated,ih];rfl

theorem unboundedExample : ∃ a : Nat → Bool → Option Nat,
    (∀ i, independent.trace a (i+1) false = (i+1)^2) ∧
    (∀ i, independent.trace a i true = i) := by
  refine ⟨fun t v => if v then none else some ((t+1)^2),fun _ => rfl,?_⟩
  exact fun i => unboundedAux i _ (fun _ => rfl)
end Link
