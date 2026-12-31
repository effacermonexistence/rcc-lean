import DischargeBridge

namespace DecayCases
open Drain Arrival Tail

-- Two individually sub-threshold releases, both arriving at tick 1.
-- Nondecreasing arrival times do not forbid coalescence.
def merge := passive 2 1 0

theorem coalesces :
    (∀ r : Run merge, ∀ t, r.use t < 2) ∧
    (∀ r : Run merge, ∀ a : Travel 0, impact r.use a 1 1 ≤ 1) ∧
    (∃ r : Run merge, ∃ a : Travel 1, fifo a ∧ impact r.use a 1 1=2) := by
  refine ⟨fun r t => Nat.lt_succ_of_le (r.localCap t),?_,?_⟩
  · exact (exactAny _ _ _ _ _ (by decide)).mpr (by decide +kernel)
  exact ⟨greedy merge 0,align 1 1,ordered 1 1,by decide +kernel⟩

-- No input after isolation, finite total energy, but its last release
-- can be arbitrarily late in the absence of forced dissipation.
theorem retained :
    (∀ r : Run (passive 1 1 0), ∀ n, span r.use 0 n ≤ 1) ∧
    (∀ d, ∃ r : Run (passive 1 1 0), r.use d=1) := by
  constructor
  · intro r n
    have t := decreasing (noInput 1 1 0) r 0 n
    have h : r.stock 0 ≤ 1 := r.init
    omega
  intro d
  refine ⟨greedy _ d,?_⟩
  change draw (passive 1 1 0) d d (fill (passive 1 1 0) d d)=1
  rw [waits _ _ _ (Nat.le_refl _),linear]
  simp [draw,passive]

-- A one-time feed after an apparent cut restores availability.
def rebound (t : Nat) := stockLaw 0 1 (fun _ => 1) (fun _ => 1)
  (fun i => if i=t then 1 else 0)
theorem refeed (t : Nat) :
    (∀ i, i<t → idle (rebound t) i=0) ∧
    (greedy (rebound t) (t+1)).use (t+1)=1 := by
  constructor
  · intro i lt
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [idle,ih (by omega)]
      simp [rebound,stockLaw,show i≠t by omega]
  change draw _ _ _ (fill _ _ _)=1
  rw [waits _ _ _ (Nat.le_refl _),idle]
  unfold draw
  rw [if_neg (by omega)]
  simp only [rebound,stockLaw,if_true,eq_self_iff_true];omega

-- Gain >1: waiting can beat early spending. Without monotonicity a
-- full reservoir can suppress an output available in a smaller state.
def double (x : Nat) := 2*x
def inhibit (x : Nat) := if x=0 then 1 else 0
theorem amplification :
    1+double (1-1)<0+double (1-0) ∧
    ¬(∀ x y, x≤y → double y+x ≤ double x+y) := by
  refine ⟨by decide,fun h => ?_⟩
  have e := h 0 1 (by decide)
  unfold double at e;omega

theorem suppresses :
    inhibit 1<inhibit 0 ∧ ¬(∀ x y, x≤y → inhibit x≤inhibit y) := by
  refine ⟨by decide,fun h => ?_⟩
  exact Nat.not_le_of_lt (show inhibit 1<inhibit 0 by decide) (h 0 1 (by decide))

-- One hidden common operating mode. Maxima from incompatible histories
-- cannot be combined to prove actual attainability.
def separate (mode : Bool) (t : Nat) := if t=mode.toNat then 1 else 0
theorem coupling :
    (∀ b, span (separate b) 0 2=1) ∧
    span (fun t => max (separate false t) (separate true t)) 0 2=2 := by
  exact ⟨fun b => by cases b <;> decide,by decide⟩

-- The transfer uses additive energy. It is not a theorem about the
-- number of consequences produced by one unmetered downstream actor.
theorem duplicate : 1≤1 ∧ ¬(1+1≤1) := by decide
end DecayCases
