import Opponent

namespace Drift
variable {d : Nat} (F : Nat → Nat)
def cut (d T g : Nat) := ∃ t, t≤T ∧ g+d*(F t+1)≤t
def slack (d : Nat) := ∀ g,∃ t,g+d*(F t+1) ≤ t
def reserve (d c H : Nat) := ∀ t,c*(d*(F t+1))≤H

theorem attainable {T g} (h : cut F d T g) : reaches F (track d) T g := by
  obtain ⟨n,k,a⟩ := h
  intro x p
  have v := upper x F p n
  have j := total (track d) x n
  exact Nat.le_trans (show g≤wins (track d) x n by omega) (up _ x n T k)

variable (pos : 0<d) (f : Rising F)
include pos f
theorem exactDeadline (T g : Nat) (v : 0<g) :
    (∃ p : Policy d, reaches F p T g) ↔ cut F d T g := by
  constructor
  · rintro ⟨p,u⟩
    apply Classical.byContradiction
    intro n
    obtain ⟨x,h,b⟩ := hard p F (g-1) pos f
    have w (i) (l : i≤T) : i≤g-1+d*(F i+1) := by
      have q : ¬g+d*(F i+1)≤i := fun z => n ⟨i,l,z⟩
      omega
    have := b T w
    have := u x h
    omega
  exact fun h => ⟨_,attainable _ h⟩

theorem exactGrowth :
    (∃ p : Policy d, progresses F p) ↔ slack F d := by
  constructor
  · rintro ⟨p,k⟩ g
    apply Classical.byContradiction
    intro n
    obtain ⟨x,a,o⟩ := hard p F g pos f
    obtain ⟨i,l⟩ := k x a (g+1)
    have u := o i (fun j _ => Nat.le_of_not_ge (fun w => n ⟨j,w⟩))
    omega
  · intro e
    refine ⟨track d,?_⟩
    intro x a g
    obtain ⟨t,k⟩ := e g
    exact ⟨t,attainable F ⟨t,Nat.le_refl _,k⟩ x a⟩

theorem forcedLoss (p : Policy d) (i : Nat) :
    ∃ x, Allowed F x ∧ d*(F i+1)≤misses p x (i+d*(F i+1)) := by
  obtain ⟨x,k,u⟩ := hard p F i pos f
  let n := i+d*(F i+1)
  have h (j) (b : j≤n) : j≤i+d*(F j+1) := by
    by_cases l : i≤j
    · exact Nat.le_trans b (Nat.add_le_add_left (Nat.mul_le_mul_left d
        (Nat.add_le_add_right (f _ _ l) 1)) _)
    omega
  have a := u n h
  have t := total p x n
  refine ⟨x,k,?_⟩
  unfold n at *
  omega

theorem exactHarm (c H : Nat) :
    (∃ p : Policy d, paid F p c H) ↔ reserve F d c H := by
  constructor
  · rintro ⟨p,u⟩ i
    obtain ⟨x,a,l⟩ := forcedLoss F pos f p i
    exact Nat.le_trans (Nat.mul_le_mul_left _ l) (u _ a _)
  exact fun h => ⟨track d,fun x a i =>
    Nat.le_trans (Nat.mul_le_mul_left _ (upper x F a i)) (h i)⟩

theorem joint (c H : Nat) :
    (∃ p : Policy d, progresses F p ∧ paid F p c H) ↔
      slack F d ∧ reserve F d c H := by
  constructor
  · rintro ⟨p,g,a⟩
    exact ⟨(exactGrowth _ pos f).mp ⟨p,g⟩,(exactHarm _ pos f _ _).mp ⟨p,a⟩⟩
  · rintro ⟨g,h⟩
    refine ⟨track d,?_,fun x a i => Nat.le_trans (Nat.mul_le_mul_left _ (upper x F a i)) (h i)⟩
    intro x a b
    obtain ⟨t,k⟩ := g b
    exact ⟨t,attainable F ⟨t,Nat.le_refl _,k⟩ x a⟩

theorem uniformDeadline :
    (∃ p : Policy d, progresses F p) ↔
    ∀ g, ∃ T, reaches F (track d) T g := by
  rw [exactGrowth _ pos f]
  constructor
  · intro h g
    obtain ⟨t,k⟩ := h g
    exact ⟨t,attainable F ⟨t,Nat.le_refl _,k⟩⟩
  intro all g
  obtain ⟨T,k⟩ := all (g+1)
  obtain ⟨s,_,l⟩ := (exactDeadline F pos f T (g+1) (by omega)).mp ⟨_,k⟩
  exact ⟨s,by omega⟩

omit pos f in
theorem fixed (d f T g : Nat) (pd : 0<d) (pg : 0<g) :
    (∃ p : Policy d,reaches (fun _ => f) p T g) ↔ g+d*(f+1)≤T := by
  rw [exactDeadline _ pd (fun _ _ _ => Nat.le_refl _) _ _ pg]
  exact ⟨fun ⟨_,a,b⟩ => Nat.le_trans b a,fun h => ⟨T,Nat.le_refl _,h⟩⟩
end Drift
