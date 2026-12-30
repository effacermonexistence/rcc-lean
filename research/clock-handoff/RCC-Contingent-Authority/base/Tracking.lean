import Coverage

/- A policy sees only the chronological success/miss history (newest first).
   At step t there are d+1 possible actions and exactly one productive one.
   The latent path is not given to the policy. -/
namespace Drift
abbrev Mode (d : Nat) := Fin (d+1)
abbrev World (d : Nat) := Nat → Mode d
abbrev Policy (d : Nat) := List Bool → Mode d
variable {d : Nat}
def log (p : Policy d) (x : World d) : Nat → List Bool
  | 0 => []
  | t+1 => let h := log p x t
           decide (p h=x t) :: h
def wins (p : Policy d) (x : World d) (t : Nat) := (log p x t).count true
def misses (p : Policy d) (x : World d) (t : Nat) := (log p x t).count false
def switches (x : World d) : Nat → Nat
  | 0 => 0
  | t+1 => switches x t + if x (t-1)=x t then 0 else 1

def Allowed (F : Nat → Nat) (x : World d) := ∀ t, switches x t ≤ F t
def Rising (F : Nat → Nat) := ∀ i j, i≤j → F i≤F j
def reaches (F : Nat → Nat) (p : Policy d) (t g : Nat) :=
  ∀ x, Allowed F x → g≤wins p x t
def progresses (F : Nat → Nat) (p : Policy d) :=
  ∀ x, Allowed F x → ∀ g,∃ t, g≤wins p x t
def paid (F : Nat → Nat) (p : Policy d) (c H : Nat) :=
  ∀ x, Allowed F x → ∀ t, c * misses p x t ≤ H

theorem prefixOnly (p : Policy d) {x y : World d} (t)
    (h : ∀ i, i<t → x i=y i) : log p x t=log p y t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [log,log,ih (fun i z => h i (by omega)),h t (by omega)]
theorem constant (F : Nat → Nat) (j : Mode d) : Allowed F (fun _ => j) := by
  intro t
  have z : switches (fun _ => j) t=0 := by
    induction t with
    | zero => rfl
    | succ n ih => simp [switches,ih]
  rw [z];omega

variable (p : Policy d) (x : World d)
theorem outcome (t : Nat) :
    (wins p x (t+1)=wins p x t+1 ∧ misses p x (t+1)=misses p x t) ∨
    (wins p x (t+1)=wins p x t ∧ misses p x (t+1)=misses p x t+1) := by
  unfold wins misses
  by_cases h : p (log p x t)=x t <;> simp [log,h]
theorem total (t : Nat) : wins p x t+misses p x t=t := by
  induction t with
  | zero => rfl
  | succ n ih => have := outcome p x n;omega
theorem up (i j : Nat) (u : i≤j) : wins p x i≤wins p x j := by
  induction u with
  | refl => exact Nat.le_refl _
  | @step n l ih => change wins p x i ≤ wins p x (n+1);have := outcome p x n;omega

/- Follow a hit, rotate after a miss. Only one action index is needed. -/
def track (d : Nat) : Policy d := fun h => ⟨h.count false % (d+1),Nat.mod_lt _ (by omega)⟩

def gap (a b : Mode d) := if a.val≤b.val then b.val-a.val else b.val+(d+1)-a.val
theorem range (a b : Mode d) : gap a b≤d := by unfold gap;split <;> omega
theorem advances (n : Nat) (x : Mode d)
    (h : (⟨n%(d+1),Nat.mod_lt _ (by omega)⟩ : Mode d) ≠ x) :
    gap (⟨(n+1)%(d+1),Nat.mod_lt _ (by omega)⟩ : Mode d) x+1 =
      gap (⟨n%(d+1),Nat.mod_lt _ (by omega)⟩ : Mode d) x := by
  have u : n%(d+1)≠x.val := fun v => h (Fin.ext v)
  have j := Nat.mod_lt n (show 0<d+1 by omega)
  have z : (n+1)%(d+1)=(n%(d+1)+1)%(d+1) := by
    rw [Nat.add_mod n 1,Nat.add_mod (n%(d+1)) 1,Nat.mod_mod]
  have w : (n+1)%(d+1) = if n%(d+1)=d then 0 else n%(d+1)+1 := by
    rw [z]
    split
    next a => rw [a,Nat.mod_self]
    next a => exact Nat.mod_eq_of_lt (by omega)
  simp only [gap,w]
  split <;> split <;> split <;> omega

theorem single (t) :
    misses (track d) x (t+1) + gap (track d (log (track d) x (t+1))) (x t)
      ≤ misses (track d) x t + gap (track d (log (track d) x t)) (x t) := by
  have eq (n) : (track d (log (track d) x n)) =
      (⟨misses (track d) x n % (d+1),Nat.mod_lt _ (by omega)⟩ : Mode d) := rfl
  rw [eq,eq]
  by_cases h : track d (log (track d) x t) = x t
  · have a : misses (track d) x (t+1)=misses (track d) x t := by simp [misses,log,h]
    rw [a];exact Nat.le_refl _
  · have a : misses (track d) x (t+1)=misses (track d) x t+1 := by simp [misses,log,h]
    rw [eq] at h
    have k := advances _ _ h
    rw [a,Nat.add_assoc,Nat.add_comm 1,k];exact Nat.le_refl _

theorem potential (t) :
    misses (track d) x t + gap (track d (log (track d) x t)) (x (t-1))
      ≤ d*(switches x t+1) := by
  induction t with
  | zero => simpa [misses,log,switches] using range (track d []) (x 0)
  | succ n ih =>
    have st := single x n
    rw [Nat.add_sub_cancel,switches]
    split
    next yes => rw [yes] at ih;exact Nat.le_trans st ih
    next no =>
      rw [Nat.mul_succ d (switches x n+1)]
      have z := range (track d (log (track d) x n)) (x n)
      omega

theorem upper (F : Nat → Nat) (ok : Allowed F x) (t) :
    misses (track d) x t ≤ d*(F t+1) :=
  Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (potential x t))
    (Nat.mul_le_mul_left d (Nat.add_le_add_right (ok t) 1))
end Drift
