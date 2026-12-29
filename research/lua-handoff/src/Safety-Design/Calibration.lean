import Capability
namespace Calibration
variable {X : Type}
-- Score can be any partially ordered collection of indicators.
-- Only reflexivity and transitivity are required, not totality.
def Fit {I : Type} (le : I → I → Prop) (score : X → I) (f : X → Nat)
    (e : Nat) (predict : I → Nat) :=
  (∀ i j, le i j → predict i ≤ predict j) ∧
  ∀ x, f x ≤ predict (score x) + e ∧ predict (score x) ≤ f x + e

theorem fitLaw {I : Type} (le : I → I → Prop) (refl : ∀ i, le i i)
    (trans : ∀ i j k, le i j → le j k → le i k)
    (score : X → I) (f : X → Nat) (N : Nat) (bounded : ∀ x, f x ≤ N) (e : Nat) :
    (∃ p, Fit le score f e p) ↔
      ∀ x y, le (score x) (score y) → f x ≤ f y + 2*e := by
  constructor
  · rintro ⟨p,m,h⟩ x y l
    have := m _ _ l
    have a := (h x).1
    have b := (h y).2
    omega
  · intro h
    let P := fun i n => n = 0 ∨ ∃ x, le (score x) i ∧ n = f x - e
    have best : ∀ i, ∃ k, P i k ∧ ∀ j, P i j → j ≤ k := by
      intro i
      apply Human.largest _ (Or.inl rfl) N
      rintro j (rfl|⟨x,_,rfl⟩)
      · exact Nat.zero_le _
      · exact Nat.le_trans (Nat.sub_le _ _) (bounded x)
    let p := fun i => Classical.choose (best i)
    have a : ∀ i, P i (p i) ∧ ∀ j, P i j → j ≤ p i :=
      fun i => Classical.choose_spec (best i)
    refine ⟨p,?_,?_⟩
    · intro i j l
      apply (a j).2
      rcases (a i).1 with z|⟨x,t,z⟩
      · exact Or.inl z
      · exact Or.inr ⟨x,trans _ _ _ t l,z⟩
    · intro x
      have b := (a (score x)).2 (f x - e) (Or.inr ⟨x,refl _,rfl⟩)
      constructor
      · omega
      · rcases (a (score x)).1 with z|⟨y,l,z⟩
        · omega
        · have := h y x l
          omega

def errorLaw (score : X → Nat) (f : X → Nat) (e : Nat) :=
  ∃ p, Fit (fun i j => i ≤ j) score f e p

theorem minimum (score : X → Nat) (f : X → Nat) (N R : Nat) (b : ∀ x, f x ≤ N)
    (upper : ∀ x y, score x ≤ score y → f x ≤ f y + R)
    (attain : R = 0 ∨ ∃ x y, score x ≤ score y ∧ f y + R ≤ f x)
    (e : Nat) : errorLaw score f e ↔ (R+1)/2 ≤ e := by
  unfold errorLaw
  rw [fitLaw _ Nat.le_refl (fun _ _ _ => Nat.le_trans) _ _ N b]
  constructor
  · intro h
    rcases attain with z | ⟨x,y,t,z⟩
    · omega
    · have := h x y t
      omega
  · intro h x y t
    have := upper x y t
    omega

-- For fixed interlock parameters, a fit gives a three-way test.
open Interlock
theorem bands (n k b D w : Nat) (hw : 0 < w)
    (f p : X → Nat) (e : Nat)
    (fit : ∀ x, f x ≤ p x + e ∧ p x ≤ f x + e) (x : X) :
    (p x + e < cap n k b D w → ∃ c : Controller n k b, stable c D (f x) w) ∧
    (cap n k b D w + e ≤ p x → ¬∃ c : Controller n k b, stable c D (f x) w) := by
  rw [threshold _ _ _ _ _ _ hw]
  have := fit x
  omega

-- At one identical score, 0 failures and N possible failures force error ceil(N/2).
theorem blind (N : Nat) (e : Nat) :
    errorLaw (fun _ : Bool => 0) (fun b => if b then N else 0) e ↔ (N+1)/2 ≤ e := by
  apply minimum _ _ N N
  · intro x; split <;> omega
  · intro x y _; split <;> split <;> omega
  · exact Or.inr ⟨true,false,Nat.le_refl _,by simp⟩
end Calibration
