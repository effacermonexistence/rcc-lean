import Std

/- Finite census over exactly the named positions 0,...,n-1. -/
namespace Window
abbrev Bits := Nat → Bool
def count (p : Bits) : Nat → Nat
  | 0 => 0
  | n+1 => count p n + (if p n then 1 else 0)

theorem bounded (p : Bits) (n : Nat) : count p n ≤ n := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [count]; split <;> omega

theorem subcount {a b : Bits} {n : Nat}
    (h : ∀ i, i<n → a i=true → b i=true) : count a n ≤ count b n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have s := ih (fun i hi => h i (by omega))
    have q := h n (by omega)
    rw [count,count]
    by_cases k : a n=true
    · rw [if_pos k, if_pos (q k)]; omega
    · rw [if_neg k]; omega

theorem countEq {a b : Bits} {n : Nat} (h : ∀ i, i<n → a i=b i) :
    count a n = count b n := by
  apply Nat.le_antisymm
  · exact subcount (fun i j k => (h i j).symm.trans k)
  · exact subcount (fun i j k => (h i j).trans k)

theorem countZero {a : Bits} {n : Nat} (h : ∀ i, i<n → a i=false) :
    count a n = 0 := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [count, h n (by omega), ih (fun i hi => h i (by omega))]; rfl

def yes (p q : Bits) : Bits := fun i => p i && q i
def no (p q : Bits) : Bits := fun i => p i && !(q i)

theorem census (p q : Bits) (n : Nat) :
    count (yes p q) n + count (no p q) n = count p n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count,count,count]
    cases h : p n <;> cases k : q n <;>
      simp only [yes,no] at * <;> simp [h,k] <;> omega

-- The rank is computed in the timely subcollection, not the full roster.
def first (a : Bits) (f : Nat) : Bits := fun i => decide (count a i < f)

theorem takeCount (a : Bits) (n f : Nat) :
    count (yes a (first a f)) n = min (count a n) f := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count,count,ih]
    cases h : a n <;> by_cases k : count a n < f <;> simp [yes,first,h,k] <;> omega

theorem skipCount (a : Bits) (n f : Nat) :
    count (no a (first a f)) n = count a n - f := by
  have h := census a (first a f) n
  rw [takeCount] at h
  omega

theorem cutSize (k n : Nat) :
    count (fun i => decide (i<k)) n = min n k := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count,ih]
    by_cases h : n<k <;> simp [h] <;> omega

end Window
