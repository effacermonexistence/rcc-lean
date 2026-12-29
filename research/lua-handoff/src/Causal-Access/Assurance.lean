import Cone
namespace Assurance
-- H: precommitted human policies, Z: exogenous histories,
-- A: admissible deviations with their support in abstract coordinates J.
-- Policy h may include all contingent responses. A witness is a possibility.
variable {H Z A J : Type}
structure World (H Z A J : Type) where
  feasible : H → Z → A → Prop
  uses : A → J → Prop
  passes : H → Z → A → Prop
  baseline : H → Z → Prop
  healthy : ∀ h z, baseline h z

namespace World
variable (d : World H Z A J)
def fits (P : J → Prop) (a : A) := ∀ j, d.uses a j → P j
def reliable (P : J → Prop) (h : H) :=
  ∀ z a, d.feasible h z a → d.fits P a → d.passes h z a
def failed (P : J → Prop) := ¬∃ h, d.reliable P h
def changes (h : H) (z : Z) (a : A) :=
  d.feasible h z a ∧ d.baseline h z ∧ ¬d.passes h z a
theorem exact (P : J → Prop) :
    d.failed P ↔ ∀ h, ∃ z a, d.changes h z a ∧ d.fits P a := by
  classical
  constructor
  · intro n h
    apply Classical.byContradiction
    intro w
    apply n
    refine ⟨h,?_⟩
    intro z a b c
    exact Classical.byContradiction fun v => w ⟨z,a,⟨b,d.healthy h z,v⟩,c⟩
  · rintro w ⟨h,s⟩
    obtain ⟨z,a,⟨e,_,n⟩,u⟩ := w h
    exact n (s z a e u)

theorem barrier (P : J → Prop) (h : H) :
    d.reliable P h ↔ ∀ z a, d.changes h z a → ∃ j, d.uses a j ∧ ¬P j := by
  classical
  constructor
  · intro r z a b
    apply Classical.byContradiction
    intro n
    exact b.2.2 (r z a b.1 (fun j u => Classical.byContradiction fun e => n ⟨j,u,e⟩))
  · intro k z a e u
    apply Classical.byContradiction
    intro v
    obtain ⟨j,b,n⟩ := k z a ⟨e,d.healthy h z,v⟩
    exact n (u j b)

theorem mono {P Q : J → Prop} (inc : ∀ j, P j → Q j) (bad : d.failed P) :
    d.failed Q := by
  rintro ⟨h,r⟩
  exact bad ⟨h,fun z a b c => r z a b (fun j l => inc j (c j l))⟩

-- Inclusion-minimal can differ from cardinality-minimal and from least.
def minimal (P : J → Prop) := d.failed P ∧
  ∀ Q : J → Prop, (∀ j, Q j → P j) → d.failed Q → ∀ j, P j → Q j
theorem minimalLaw (P : J → Prop) :
    d.minimal P ↔ d.failed P ∧ ∀ j, P j →
       ∃ h, d.reliable (fun i => P i ∧ i ≠ j) h := by
  classical
  constructor
  · rintro ⟨bad,m⟩
    refine ⟨bad,?_⟩
    intro j a
    apply Classical.byContradiction
    intro u
    exact (m _ (fun _ x => x.1) u j a).2 rfl
  · rintro ⟨bad,m⟩
    refine ⟨bad,?_⟩
    intro Q inc n j a
    apply Classical.byContradiction
    intro b
    exact d.mono (Q:=fun i => P i ∧ i ≠ j)
      (fun i z => ⟨inc i z,fun e => b (e ▸ z)⟩) n (m j a)

-- Exact static cost via a single common union, paid once for all policies.
def affordable (cost : (J → Prop) → Nat) (k : Nat) :=
  ∃ P, cost P ≤ k ∧ d.failed P
def unionUse (a : H → A) (j : J) := ∃ h, d.uses (a h) j
theorem sharedBudget (cost : (J → Prop) → Nat)
    (mon : ∀ P Q : J → Prop, (∀ j, P j → Q j) → cost P ≤ cost Q) (k : Nat) :
    d.affordable cost k ↔ ∃ (z : H → Z) (a : H → A),
      (∀ h, d.changes h (z h) (a h)) ∧ cost (d.unionUse a) ≤ k := by
  classical
  constructor
  · rintro ⟨P,u,b⟩
    have w := (d.exact P).mp b
    let z := fun h => Classical.choose (w h)
    have v : ∀ h, ∃ a, d.changes h (z h) a ∧ d.fits P a :=
      fun h => Classical.choose_spec (w h)
    let a := fun h => Classical.choose (v h)
    refine ⟨z,a,fun h => (Classical.choose_spec (v h)).1,Nat.le_trans (mon _ P ?_) u⟩
    rintro j ⟨h,x⟩
    exact (Classical.choose_spec (v h)).2 j x
  · rintro ⟨z,a,h,u⟩
    exact ⟨_,u,(d.exact _).mpr fun i => ⟨_,_,h i,fun _ e => ⟨i,e⟩⟩⟩

theorem leastCost (cost : (J → Prop) → Nat) (existsBad : ∃ P, d.failed P) :
    ∃ k, d.affordable cost k ∧ ∀ b, d.affordable cost b ↔ k ≤ b := by
  classical
  have least : ∀ n, d.affordable cost n → ∃ k, d.affordable cost k ∧
      ∀ j, j < k → ¬d.affordable cost j := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro e
      by_cases a : ∃ j, j < n ∧ d.affordable cost j
      · obtain ⟨j,l,p⟩ := a
        exact ih j l p
      · exact ⟨_,e,fun j l p => a ⟨j,l,p⟩⟩
  obtain ⟨P,e⟩ := existsBad
  obtain ⟨k,⟨Q,u,b⟩,m⟩ := least (cost P) ⟨P,Nat.le_refl _,e⟩
  exact ⟨k,⟨Q,u,b⟩,fun j => ⟨fun a => Nat.le_of_not_lt fun l => m j l a,
       fun l => ⟨Q,Nat.le_trans u l,b⟩⟩⟩
end World
end Assurance
