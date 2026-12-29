namespace RCC17.Time
/- Proposal n arrives at a n. A FIFO information stage of duration x
   precedes an independent FIFO trusted checking stage of duration y. -/
def finish (a : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => a 0 + x
  | n+1 => max (finish a x n) (a (n+1)) + x

def tandem (a : Nat → Nat) (x y n : Nat) := finish (finish a x) y n

theorem release (a : Nat → Nat) (x n : Nat) : a n+x ≤ finish a x n := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ n => rw [finish];omega

theorem before (a : Nat → Nat) (x n : Nat) : finish a x n + x ≤ finish a x (n+1) := by
  rw [finish];omega

theorem bottleneck (a : Nat → Nat) (x y n : Nat) :
    tandem a x y n = finish a (max x y) n + min x y := by
  induction n with
  | zero => unfold tandem;rw [finish,finish,finish];omega
  | succ n ih =>
    unfold tandem at *
    have h := release (finish a x) y n
    by_cases e : y≤x
    · rw [Nat.max_eq_left e,Nat.min_eq_right e] at *
      rw [finish,ih]
      have := before a x n
      omega
    · have p := Nat.le_of_not_ge e
      rw [Nat.max_eq_right p,Nat.min_eq_left p] at *
      rw [finish,ih,finish,finish]
      omega

theorem window (a : Nat → Nat) (x n B : Nat) :
    finish a x n ≤ B ↔ ∀ i, i≤n → a i + x + (n-i)*x ≤ B := by
  induction n generalizing B with
  | zero => simp [finish]
  | succ n ih =>
    rw [finish]
    constructor
    · intro h i u
      by_cases t : i=n+1
      · subst i;simp;omega
      have e := (ih (B-x)).mp (by omega) i (by omega)
      rw [show n+1-i=n-i+1 by omega,Nat.succ_mul]
      omega
    · intro h
      have q := h (n+1) (by omega)
      simp only [Nat.sub_self,Nat.zero_mul,Nat.add_zero] at q
      have r := (ih (B-x)).mpr (fun i le => by
        have e := h i (by omega)
        rw [show n+1-i=n-i+1 by omega,Nat.succ_mul] at e
        omega)
      omega

theorem deadline (a : Nat → Nat) (x y lag n B : Nat) :
    tandem a x y n + lag ≤ B ↔
    ∀ i, i≤n → a i + x + y + (n-i)*max x y + lag ≤ B := by
  rw [bottleneck]
  constructor
  · intro h i le
    have := (window a (max x y) n (B-min x y-lag)).mp (by omega) i le
    omega
  · intro h
    have z := h n (by omega)
    have := (window a (max x y) n (B-min x y-lag)).mpr (fun i le => by
      have := h i le;omega)
    omega

theorem periodic (p x y n : Nat) :
    tandem (fun j => j*p) x y n = x+y+n*max p (max x y) := by
  rw [bottleneck]
  have one (q : Nat) : finish (fun j => j*p) q n = q+n*max p q := by
    induction n with
    | zero => simp [finish]
    | succ n ih =>
      rw [finish,ih,Nat.succ_mul,Nat.succ_mul]
      by_cases e : p≤q
      · rw [Nat.max_eq_right e]
        have := Nat.mul_le_mul_left n e
        omega
      · rw [Nat.max_eq_left (by omega : q≤p)]
        omega
  rw [one];omega

theorem permanent (p x y : Nat) :
    (∃ d, ∀ n, tandem (fun i => i*p) x y n ≤ n*p+d) ↔ max x y ≤ p := by
  constructor
  · rintro ⟨d,h⟩
    apply Nat.le_of_not_lt
    intro e
    have v := h (d+1)
    rw [periodic,Nat.max_eq_right (Nat.le_of_lt e)] at v
    have a := Nat.mul_le_mul_left (d+1) (show p+1 ≤ max x y from e)
    rw [Nat.mul_add,Nat.mul_one] at a
    omega
  · intro e
    exact ⟨x+y,fun n => by rw [periodic,Nat.max_eq_left e];omega⟩

theorem lateForever {p x y : Nat} (over : p < max x y) (d n : Nat) (le : d<n) :
    n*p+d < tandem (fun i => i*p) x y n := by
  rw [periodic,Nat.max_eq_right (Nat.le_of_lt over)]
  have a := Nat.mul_le_mul_left n (show p+1 ≤ max x y from over)
  rw [Nat.mul_add,Nat.mul_one] at a
  omega

theorem workUnits (bits work rate cpu : Nat) (rb : 0<rate) (rc : 0<cpu) (p : Nat) :
    (∃ d, ∀ n, tandem (fun i => i*p) ((bits+(rate-1))/rate) ((work+(cpu-1))/cpu) n ≤ n*p+d)
      ↔ bits ≤ p*rate ∧ work ≤ p*cpu := by
  rw [permanent,Nat.max_le,Nat.div_le_iff_le_mul rb,Nat.div_le_iff_le_mul rc];omega

theorem fastButLate :
    tandem (fun j => j*2) 2 2 8 = 20 ∧ 8*2+3<20 ∧ max 2 2 ≤ 2 := by decide
end RCC17.Time

#print axioms RCC17.Time.release
#print axioms RCC17.Time.before
#print axioms RCC17.Time.bottleneck
#print axioms RCC17.Time.window
#print axioms RCC17.Time.deadline
#print axioms RCC17.Time.periodic
#print axioms RCC17.Time.permanent
#print axioms RCC17.Time.lateForever
#print axioms RCC17.Time.workUnits
#print axioms RCC17.Time.fastButLate
