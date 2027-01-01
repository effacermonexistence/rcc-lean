import BoundedSwitch
import Ambiguity

/- Conditional product experiment. A mode residence step costs one tick;
   service takes one normal sample. We explicitly distinguish two ways
   of scheduling the STOP lane. This link is not stated by DLCA-U. -/
namespace Atlas
def blocked (priority : Bool) (k : Nat) :=
  if priority then 0 else k-1

def compatible (priority : Bool) (k R T M : Nat) :=
  AtlasBound.feasible k ∧
  ProtectedGrowth.operational
    (Ladder.plant (fun _ => 0) (fun _ => blocked priority k) R T M)
    (Ladder.limits (fun _ => 1) T)

theorem joint (priority : Bool) (k R T M : Nat) :
    compatible priority k R T M ↔
      3≤k ∧ blocked priority k+R+1≤T ∧ 2≤M := by
  rw [compatible,AtlasBound.sharp,Ladder.price]
  simp [Ladder.fits]

theorem price (priority : Bool) (R T M : Nat) :
    (∃ k, compatible priority k R T M) ↔
      R+(if priority then 1 else 3)≤T ∧ 2≤M := by
  constructor
  · rintro ⟨k,h⟩
    have z := (joint ..).mp h
    cases priority <;> simp [blocked] at z ⊢ <;> omega
  intro h
  refine ⟨3,(joint ..).mpr ?_⟩
  cases priority <;> simp [blocked] at h ⊢ <;> omega

theorem separate (R : Nat) :
    (∃ k, compatible true k R (R+1) 2) ∧
    ¬∃ k, compatible false k R (R+1) 2 := by
  rw [price,price]
  simp

-- A many-to-one internal projection with a strictly changing,
-- one-directional error. The complete state keeps evolving; a
-- nonconstant alternating signal does not follow from this premise.
def visible (x : Nat × Bool) := x.1
def correction (x : Nat × Bool) : Nat × Bool := (x.1+1,!x.2)
def change (x : Nat × Bool) : Nat → Nat × Bool
  | 0 => x
  | n+1 => correction (change x n)
theorem motion (x : Nat × Bool) (n : Nat) :
    visible (change x n)=visible x+n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change visible (change x n)+1=_
    rw [ih];omega

theorem noReturn (x : Nat × Bool) (m n : Nat) (h : m<n) :
    visible (change x m)<visible (change x n) := by
  rw [motion,motion];omega

theorem changingHidden (n : Nat) :
    visible (change (0,false) n)=visible (change (0,true) n) ∧
    (change (0,false) n).2 ≠ (change (0,true) n).2 := by
  refine ⟨by rw [motion,motion];rfl,?_⟩
  induction n with
  | zero => decide
  | succ n ih =>
    change (!(change (0,false) n).2) ≠ (!(change (0,true) n).2)
    intro h
    exact ih (by simpa using congrArg Bool.not h)

-- Continuous-to-discrete interpretation is not assumed: only a
-- nonnegative envelope bound is needed to refute a bounded readout.
theorem notBoundedWave (A : Nat) :
    ¬∀ t, visible (change (0,true) t) ≤ A := by
  intro h
  have q := h (A+1)
  rw [motion] at q;omega

-- Identical RCC views + equal deterministic feedback rule preserve
-- agreement. A shared bit of persistent error need not grow.
theorem feedback {X V : Type} (p : X → V) (f : X → X)
    (ok : AtlasProjection.ESC.preserves p f) (x y : X) (eq : p x=p y) (n : Nat) :
    p (AtlasCosmos.run f x n) = p (AtlasCosmos.run f y n) := by
  induction n with
  | zero => exact eq
  | succ n ih => exact ok _ _ ih
end Atlas
