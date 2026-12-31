import AliasLab

/- Verifying an upper bound on a count is not the same as verifying
   presence. An observation here is a complete row of natural counts. -/
namespace Multiplicity
open ProbeBasis
variable {X E : Type}
abbrev Counts (X E : Type) := X → E → Nat
def rises (o : Order X) (a : Counts X E) :=
  ∀ x y e, o.le x y → a x e ≤ a y e
def cap (a d : Counts X E) := ∀ x e, a x e ≤ d x e
def seen (q : X → Prop) (a d : Counts X E) := ∀ x, q x → ∀ e, a x e = d x e
def above (o : Order X) (q : X → Prop) (d : Counts X E) :=
  ∀ x e, ∃ y, q y ∧ o.le x y ∧ d y e ≤ d x e
def below (o : Order X) (q : X → Prop) (d : Counts X E) :=
  ∀ x e, 0 < d x e → ∃ y, q y ∧ o.le y x ∧ d x e ≤ d y e

theorem bound (o : Order X) (q : X → Prop) (d : Counts X E) :
    (∀ a, rises o a → (∀ x, q x → ∀ e, a x e ≤ d x e) → cap a d) ↔
    above o q d := by
  classical
  constructor
  · intro h x e
    apply Classical.byContradiction;intro bad
    let a : Counts X E := fun y b => if e=b ∧ o.le x y then d x e+1 else 0
    have up : rises o a := by
      intro s t b k
      by_cases z : e=b ∧ o.le x s
      · have v : e=b ∧ o.le x t := ⟨z.1,o.trans z.2 k⟩
        simp [a,z,v]
      simp [a,z]
    have safe : ∀ y, q y → ∀ b, a y b ≤ d y b := by
      intro y per b
      dsimp [a]
      split
      · next h =>
          rcases h with ⟨rfl,u⟩
          exact Nat.lt_of_not_ge (fun v => bad ⟨y,per,u,v⟩)
      exact Nat.zero_le _
    have f := h a up safe x e
    simp [a,o.refl] at f;omega
  rintro m a r v x e
  obtain ⟨y,p,f,b⟩ := m x e
  exact Nat.le_trans (r x y e f) (Nat.le_trans (v y p e) b)

theorem exactCounts (o : Order X) (q : X → Prop) (d : Counts X E) (md : rises o d) :
    (∀ a, rises o a → seen q a d → a=d) ↔ above o q d ∧ below o q d := by
  classical
  constructor
  · intro h
    constructor
    · apply (bound o q d).mp
      intro a r z
      let b : Counts X E := fun x e => max (a x e) (d x e)
      have m : rises o b := by
        intro x y e f
        have u := r x y e f
        have v := md x y e f
        dsimp [b];omega
      have k : seen q b d := by
        intro x p e;exact Nat.max_eq_right (z x p e)
      intro x e
      calc
        a x e ≤ b x e := Nat.le_max_left _ _
        _ = d x e := by rw [h b m k]
    intro x e pos
    apply Classical.byContradiction;intro hole
    let b : Counts X E := fun y i =>
      if i=e ∧ o.le y x then min (d y i) (d x e - 1) else d y i
    have r : rises o b := by
      intro y z i k
      have t := md y z i k
      by_cases j : i=e ∧ o.le z x
      · have u : i=e ∧ o.le y x := ⟨j.1,o.trans k j.2⟩
        unfold b;rw [if_pos j,if_pos u];omega
      simp only [b,j,if_false];split <;> omega
    have v : seen q b d := by
      intro y p i
      dsimp [b];split
      · next h =>
          rcases h with ⟨rfl,m⟩
          have f : ¬ d x i ≤ d y i := fun l => hole ⟨y,p,m,l⟩
          omega
      rfl
    have t : b x e = d x e := by rw [h b r v]
    simp only [b,o.refl,eq_self_iff_true,and_self,if_true] at t
    omega
  rintro ⟨u,l⟩ a r z
  funext x e
  apply Nat.le_antisymm
  · exact (bound o q d).mpr u a r (fun y p i => Nat.le_of_eq (z y p i)) x e
  by_cases nz : 0 < d x e
  · obtain ⟨y,p,m,t⟩ := l x e nz
    rw [← z y p e] at t
    exact Nat.le_trans t (r y x e m)
  omega

-- A missing maximal row must be probed even for an all-positive label:
-- it is possible to violate the count while preserving presence.
theorem forceTop (o : Order X) (q : X → Prop) (d : Counts X E)
    (top : X) (greatest : ∀ x, o.le x top) (e : E) (u : above o q d) : q top := by
  obtain ⟨y,t,h,_⟩ := u top e
  exact o.anti (greatest y) h ▸ t

def budget (x : ToyLab.In) (e : ToyLab.Label) : Nat :=
  if ToyLab.declared x e then 1 else 0

theorem budgetMono : rises ToyLab.rig.ord budget := by
  intro x y e k
  cases p : ToyLab.declared x e
  · simp [budget,p]
  have a : ToyLab.declared y e=true := ToyLab.positiveModel x y e k p
  simp [budget,p,a]

-- The spare "extra" column is always forbidden, forcing coverage
-- above every input even when the target column is already positive.
theorem sameUpper (q : ToyLab.In → Prop) :
    above ToyLab.rig.ord q budget ↔
    upper ToyLab.rig.ord (Checkable.asProp ToyLab.declared) q := by
  constructor
  · intro u x e no
    obtain ⟨y,t,m,v⟩ := u x e
    refine ⟨y,t,m,?_⟩
    intro bad
    unfold Checkable.asProp at no bad
    simp [budget,no,bad] at v
  intro u x e
  by_cases h : ToyLab.declared x e = true
  · have neg : ¬Checkable.asProp ToyLab.declared x 5 := by
      simp [Checkable.asProp,ToyLab.declared,ToyLab.catalog]
    obtain ⟨y,t,m,_⟩ := u x 5 neg
    exact ⟨y,t,m,by simp [budget,h];split <;> omega⟩
  obtain ⟨y,t,m,v⟩ := u x e h
  unfold Checkable.asProp at v
  exact ⟨y,t,m,by simp [budget,h,v]⟩

theorem sameLower (q : ToyLab.In → Prop) :
    below ToyLab.rig.ord q budget ↔
    lower ToyLab.rig.ord (Checkable.asProp ToyLab.declared) q := by
  constructor
  · intro left x e h
    change ToyLab.declared x e=true at h
    obtain ⟨y,t,k,v⟩ := left x e (by simp [budget,h])
    refine ⟨y,t,k,?_⟩
    change ToyLab.declared y e=true
    cases p : ToyLab.declared y e
    · simp [budget,h,p] at v
    rfl
  intro right x e pos
  have h : ToyLab.declared x e=true := by
    cases j : ToyLab.declared x e
    · simp [budget,j] at pos
    rfl
  obtain ⟨y,t,k,v⟩ := right x e h
  unfold Checkable.asProp at v
  exact ⟨y,t,k,by simp [budget,h,v]⟩

theorem budgetProbes (q : ToyLab.In → Prop) :
    (∀ a, rises ToyLab.rig.ord a →
      (∀ x, q x → ∀ e, a x e ≤ budget x e) → cap a budget) ↔
      ∀ x, Checkable.required ToyLab.rig ToyLab.declared x=true → q x := by
  rw [bound,sameUpper,ProbeBasis.least _ _ _ ToyLab.rig.rows ToyLab.rig.completeX]
  simp only [Checkable.characterization]

theorem exactProbes (q : ToyLab.In → Prop) :
    (∀ a, rises ToyLab.rig.ord a → seen q a budget → a=budget) ↔
      ∀ x, ToyLab.exactSet x=true → q x := by
  rw [exactCounts _ _ _ budgetMono,sameUpper,sameLower,← twoSided _ _ _ ToyLab.positiveModel]
  exact ToyLab.minimalExact q
end Multiplicity
