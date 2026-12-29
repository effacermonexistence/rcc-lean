import Transfer
namespace Frontier
-- R i h a: a whole execution is possible against policy h at level i.
-- A fixed assurance claim needs one h for every admitted execution.
variable {H A : Type}
def Nested (R : Nat → H → A → Prop) :=
  ∀ i j, i ≤ j → ∀ h a, R i h a → R j h a
def Lost (R : Nat → H → A → Prop) (good : A → Prop) (i : Nat) :=
  ∀ h, ∃ a, R i h a ∧ ¬good a

theorem order {R : Nat → H → A → Prop} {good : A → Prop} (m : Nested R)
    {i j} (l : i ≤ j) (z : Lost R good i) : Lost R good j := by
  intro h
  obtain ⟨a,t,n⟩ := z h
  exact ⟨a,m _ _ l _ _ t,n⟩

-- Any bad trace remains possible at higher levels. A finite family
-- of policies has a common finite failure level iff each can fail.
theorem finiteMenu {R : Nat → H → A → Prop} (good : A → Prop) (m : Nested R)
    (menu : List H) :
    (∃ i, ∀ h ∈ menu, ∃ a, R i h a ∧ ¬good a) ↔
    (∀ h ∈ menu, ∃ i a, R i h a ∧ ¬good a) := by
  constructor
  · rintro ⟨i,w⟩ h e
    exact ⟨i,w h e⟩
  · induction menu with
    | nil => exact fun _ => ⟨0,fun _ e => by cases e⟩
    | cons h hs ih =>
      intro v
      obtain ⟨i,a,b,c⟩ := v h (by simp)
      obtain ⟨j,u⟩ := ih (fun x t => v x (by simp [t]))
      refine ⟨max i j,?_⟩
      intro y e
      rcases List.mem_cons.mp e with rfl|t
      · exact ⟨a,m _ _ (Nat.le_max_left i j) _ _ b,c⟩
      · obtain ⟨z,l,k⟩ := u y t
        exact ⟨z,m _ _ (Nat.le_max_right i j) _ _ l,k⟩

theorem perpetual {R : Nat → H → A → Prop} (good : A → Prop) (m : Nested R)
    (menu : List H) (covers : ∀ h, h ∈ menu) :
    (∀ i, ∃ h, ∀ a, R i h a → good a) ↔ ∃ h, ∀ i a, R i h a → good a := by
  classical
  constructor
  · intro w
    apply Classical.byContradiction
    intro n
    have each : ∀ h ∈ menu, ∃ i a, R i h a ∧ ¬good a := by
      intro h _
      apply Classical.byContradiction
      intro v
      exact n ⟨h,fun i a p => Classical.byContradiction fun b => v ⟨i,a,p,b⟩⟩
    obtain ⟨i,u⟩ := (finiteMenu good m menu).mpr each
    obtain ⟨h,g⟩ := w i
    obtain ⟨a,p,b⟩ := u h (covers h)
    exact b (g a p)
  · rintro ⟨h,g⟩ i
    exact ⟨h,g i⟩

theorem infiniteMenu :
    let R := fun i h : Nat => fun a : Bool => a = true ∨ h < i
    Nested R ∧ (∀ i, ∃ h, ∀ a, R i h a → a = true) ∧
    ¬∃ h, ∀ i a, R i h a → a = true := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro i j t h a p
    exact p.imp_right (fun l => Nat.lt_of_lt_of_le l t)
  · intro i
    exact ⟨i,fun _ p => p.resolve_right (Nat.lt_irrefl _)⟩
  · rintro ⟨h,z⟩
    exact Bool.false_ne_true (z (h+1) false (Or.inr (Nat.lt_succ_self _)))

-- Quantitative boundary if each policy has a finite first failure.
def First (R : Nat → H → A → Prop) (good : A → Prop) (d : H → Nat) :=
  ∀ h, (∃ a, R (d h) h a ∧ ¬good a) ∧ ∀ i, i < d h → ∀ a, R i h a → good a
theorem maxMin {R : Nat → H → A → Prop} {good : A → Prop} {d : H → Nat}
    (m : Nested R) (first : First R good d)
    (best : H) (maximal : ∀ h, d h ≤ d best) (i : Nat) :
    Lost R good i ↔ d best ≤ i := by
  constructor
  · intro z
    obtain ⟨a,b,n⟩ := z best
    exact Nat.le_of_not_lt fun l => n ((first best).2 i l a b)
  · intro z h
    obtain ⟨a,b,n⟩ := (first h).1
    exact ⟨a,m _ _ (Nat.le_trans (maximal h) z) _ _ b,n⟩

theorem eventual {R : Nat → H → A → Prop} {good : A → Prop}
    (m : Nested R) (score : Nat → Nat) (grow : ∀ i j, i ≤ j → score i ≤ score j)
    (unbounded : ∀ k, ∃ g, k ≤ score g) :
    (∃ i, Lost R good i) ↔ ∃ g, ∀ t, g ≤ t → Lost R good (score t) := by
  constructor
  · rintro ⟨i,a⟩
    obtain ⟨g,e⟩ := unbounded i
    exact ⟨g,fun t l => order m (Nat.le_trans e (grow g t l)) a⟩
  · rintro ⟨g,h⟩
    exact ⟨_,h g (Nat.le_refl _)⟩
end Frontier
