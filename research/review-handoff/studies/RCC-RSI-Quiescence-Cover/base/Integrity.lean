import BoundaryResults
namespace Drift
variable {d : Nat}

/- A second, less trusted observation model. The learner now receives y,
   possibly not the true match bit. Count losses against the true mode,
   not the report. Inputs to the policy remain past reports only. -/
namespace Noisy
abbrev Feed := Nat → Bool
def history (y : Feed) : Nat → List Bool
  | 0 => []
  | t+1 => y t :: history y t
def mistakes (a x : World d) : Nat → Nat
  | 0 => 0
  | t+1 => mistakes a x t + if a t=x t then 0 else 1
def actions (p : Policy d) (y : Feed) : World d := fun t => p (history y t)
def penalty (a x : World d) (y : Feed) (t : Nat) :=
  if a t=x t then (if y t then 0 else d) else (if y t then 1 else 0)
def extra (a x : World d) (y : Feed) : Nat → Nat
  | 0 => 0
  | t+1 => extra a x y t + penalty a x y t

variable (x : World d) (y : Feed)
theorem localCost (t : Nat) :
    let a := actions (track d) y
    mistakes a x (t+1) + gap (a (t+1)) (x t) ≤
      mistakes a x t + gap (a t) (x t) + penalty a x y t := by
  intro a
  rw [mistakes,penalty]
  cases b : y t with
  | true =>
    have stay : a (t+1)=a t := by simp [a,actions,track,history,b]
    rw [stay];split <;> simp <;> omega
  | false =>
    split
    next hit =>
      have := range (a (t+1)) (x t)
      simp;omega
    next miss =>
      have h := advances ((history y t).count false) (x t) miss
      have u : gap (a (t+1)) (x t)+1=gap (a t) (x t) := by
        simpa [a,actions,track,history,b] using h
      simp;omega

theorem bound (t : Nat) :
    let a := actions (track d) y
    mistakes a x t + gap (a t) (x (t-1)) ≤
      d*(switches x t+1)+extra a x y t := by
  intro a
  induction t with
  | zero => simpa [mistakes,extra,switches] using range (a 0) (x 0)
  | succ t ih =>
    have s := localCost x y t
    change mistakes a x (t+1) + gap (a (t+1)) (x t) ≤
      mistakes a x t + gap (a t) (x t) + penalty a x y t at s
    rw [Nat.add_sub_cancel,switches,extra]
    split
    next h =>
      rw [h] at ih
      change _ ≤ d*(switches x t+1)+(extra a x y t+penalty a x y t)
      omega
    next h =>
      have := range (a t) (x t)
      rw [Nat.mul_succ d (switches x t+1)]
      omega

theorem ledger (F R : Nat → Nat) (w : Allowed F x)
    (v : ∀ t,extra (actions (track d) y) x y t ≤ R t) (t : Nat) :
    mistakes (actions (track d) y) x t ≤ d*(F t+1)+R t := by
  have b := bound x y t
  have e := Nat.mul_le_mul_left d (Nat.add_le_add_right (w t) 1)
  have := v t
  dsimp only at b;omega

-- Indistinguishable transcripts on two fixed, distinct worlds.
theorem two (a : World d) (i j : Mode d) (diff : i≠j) (t) :
    t ≤ mistakes a (fun _ => i) t + mistakes a (fun _ => j) t := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [mistakes,mistakes]
    by_cases u : a n=i
    · have z : a n≠j := u.symm ▸ diff
      rw [if_pos u,if_neg z];omega
    rw [if_neg u];omega
theorem forged (pos : 0<d) (p : Policy d) (H : Nat) :
    ∃ i : Mode d, H < mistakes (actions p y) (fun _ => i) (2*H+1) := by
  let i := zeroMode d
  have h := two (actions p y) i (other i) (differs i pos) (2*H+1)
  by_cases q : H < mistakes (actions p y) (fun _ => i) (2*H+1)
  · exact ⟨i,q⟩
  exact ⟨other i,by omega⟩
end Noisy

namespace Loop
variable {X A S : Type}
def closed (F : Nat → Nat) (p : Policy d) (c : Nat) (info : Relay.Channel X)
    (exec : Relay.Actuator A) (r : X → A) : Coverage.System (State d) :=
  ⟨goal F p c,real info exec r⟩

-- A design chosen before considering any individual finer realization.
-- This does NOT assert that a supplied implementation meets the cover.
theorem lift (F : Nat → Nat) (pos : 0<d) (rise : Rising F)
    (c H : Nat) (info : Relay.Channel X) (exec : Relay.Actuator A)
    (sep : ∀ x,info.R false x → ¬info.R true x)
    (force : ∀ b,∃ a,∀ y,exec.R a y → y=b)
    (grow : slack F d) (budget : reserve F d c H) :
    ∃ (p : Policy d) (r : X → A),
      (goal F p c).Holds (real info exec r) 1 H ∧
      ∀ (actual : Coverage.System S) (view : S → State d),
       Coverage.Covers actual (closed F p c info exec r) view →
        actual.g.Holds actual.e 1 H := by
  obtain ⟨p,r,h⟩ := (boundary F c H info exec pos rise).mpr ⟨⟨sep,force⟩,grow,budget⟩
  exact ⟨p,r,h,fun _ _ w => w.transfer h⟩
end Loop
end Drift
