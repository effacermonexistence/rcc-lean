namespace RCC14.Service
variable (a c : Nat → Nat)
def sum (x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sum x n + x n

def queue (a c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => queue a c n + a n - c n

theorem window (n B : Nat) :
    queue a c n ≤ B ↔ ∀ i, i ≤ n → sum a n + sum c i ≤ B + sum c n + sum a i := by
  induction n generalizing B with
  | zero =>
    simp [queue,sum]
  | succ n ih =>
    rw [queue]
    constructor
    · intro e i hi
      by_cases eq : i = n+1
      · subst i; omega
      have t := (ih (B+c n-a n)).mp (by omega) i (by omega)
      rw [sum,sum]
      omega
    · intro f
      have u := f n (by omega)
      rw [sum,sum] at u
      have t := (ih (B+c n-a n)).mpr (by
        intro i hi
        have z := f i (by omega)
        rw [sum,sum] at z
        omega)
      omega

theorem stable :
    (∃ B, ∀ n, queue a c n ≤ B) ↔
    ∃ B, ∀ i n, i ≤ n → sum a n + sum c i ≤ B + sum c n + sum a i :=
  ⟨fun ⟨b,h⟩ => ⟨b,fun i n => (window a c n b).mp (h n) i⟩,
   fun ⟨b,h⟩ => ⟨b,fun n => (window a c n b).mpr (fun i => h i n)⟩⟩

theorem overload (t : Nat) (over : ∀ n, t ≤ n → c n < a n) (m : Nat) :
    queue a c t + m ≤ queue a c (t+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    change _ ≤ queue a c (t+m+1)
    rw [queue]
    have := over (t+m) (by omega)
    omega

def Outruns (a c : Nat → Nat) := ∀ r : Nat, ∃ t, ∀ n, t ≤ n → r*c n < a n

theorem threshold (h : Outruns a c) : ∃ t, ∀ n, t ≤ n → c n < a n := by
  obtain ⟨t,p⟩ := h 1
  exact ⟨t,fun n e => by simpa using p n e⟩

theorem growing : Outruns (fun n => n+1) (fun _ => 1) :=
  fun r => ⟨r,fun n hn => by simp; omega⟩

theorem notAlways : ¬ Outruns (fun _ => 1) (fun n => n+1) := by
  intro h
  obtain ⟨t,p⟩ := h 1
  have u := p t (Nat.le_refl t)
  simp at u
end RCC14.Service

#print axioms RCC14.Service.window
#print axioms RCC14.Service.stable
#print axioms RCC14.Service.overload
#print axioms RCC14.Service.threshold
#print axioms RCC14.Service.growing
#print axioms RCC14.Service.notAlways
