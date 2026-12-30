import Chunks
namespace RCC16
open RCC14.Deadline RCC15.Clock RCC15.Pressure

def tiny (A : Nat) := 3*2^(F A*cutoff A)
def factorC (A : Nat) := tiny A+2*(D A*(2*p A))

private theorem allZero {e : Nat → Nat} (i l : Nat)
    (h : count e i l=0) (j : Nat) (le : j<l) : e (i+j)=0 := by
  induction l with
  | zero => omega
  | succ n ih =>
    rw [count] at h
    by_cases k : j=n
    · subst j;omega
    · exact ih (by omega) (by omega)

private theorem zeroTwin {a N : Nat} {e : Nat → Nat}
    (i l : Nat) (le : i+l≤N) (z : ∀ j, i≤j → j<N → e j=0) :
    Chain 0 0 (word (a+i) l) (bits e i l) := by
  induction l generalizing i with
  | zero => exact .nil _
  | succ l ih =>
    rw [word,bits,Nat.add_assoc a i 1]
    refine .step _ 0 _ _ _ _ _ ?_ (ih (i+1) (by omega) (fun j x => z j (by omega)))
    simp [z i (by omega) (by omega),digit]

theorem lowCharge {a N H : Nat} {u e : Nat → Nat} (h : Flat a N u e) (le : a+N≤H)
    (pos : 0<u N) (low : 3*u 0 < 2^N) : 1≤count e 0 N := by
  have hi : u N < 2^N := by
    have d := (drift (flatRun h le) 0 N (by omega)).2
    simp only [Nat.zero_add,Nat.add_zero] at d
    have f := Nat.mul_le_mul_right (u 0) (rangeClk a H (by omega)).1
    have g := Nat.mul_le_mul_right (u N) (Nat.le_of_lt (rangeClk _ _ le).2)
    rw [Nat.mul_assoc] at g
    have y : u N ≤ 3*u 0 := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos H)
      rw [Nat.mul_left_comm _ 3];omega
    omega
  apply Classical.byContradiction; intro bad
  have z := zeroTwin (a:=a) (N:=N) (e:=e) 0 N (by omega) (fun j _ k =>
    by simpa using allZero 0 N (by omega : count e 0 N = 0) j k)
  have t := (segment h 0 N (by omega)).1
  have eq := sameEnd t z (by rw [bitsLength,Nat.zero_add];exact hi) (Nat.two_pow_pos _)
  rw [Nat.zero_add] at eq;omega

private theorem pickScale (d y : Nat) (hd : 0<d) (hy : 0<y) :
    ∃ s, 2^(d*s)≤y ∧ y<2^(d*(s+1)) := by
  have loop (n) (le : 2^(d*n)≤y) (fuel : Nat) (f : y≤n+fuel) :
      ∃ s, 2^(d*s)≤y ∧ y<2^(d*(s+1)) := by
    induction fuel generalizing n with
    | zero =>
      have := Nat.lt_two_pow_self (n:=d*n)
      have := Nat.mul_le_mul_right n hd
      omega
    | succ m ih =>
      by_cases e : y<2^(d*(n+1))
      · exact ⟨n,le,e⟩
      · exact ih (n+1) (by omega) (by omega)
  exact loop 0 (by simp;omega) y (by omega)

/-- Choose a number of ordinary steps using only the current multiplicity.
Every full chunk earns a constant fraction of its length in slack. -/
theorem chunk (A : Nat) (sep : Gap A) (y : Nat) (py : 0<y) :
    ∃ n, 0<n ∧ (n=tiny A ∨ n*n≤y) ∧
      ∀ a H u e, a+n≤H → Flat a n u e → u 0=y → 0<u n →
        n ≤ factorC A * count e 0 n := by
  by_cases low : y<2^(F A*cutoff A)
  · have pt : 0<tiny A := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
    refine ⟨tiny A,pt,.inl rfl,?_⟩
    intro a H u e le f eq z
    have h : 3*u 0 < 2^(tiny A) := by
      apply Nat.lt_trans _ (Nat.lt_two_pow_self (n:=tiny A))
      rw [eq];exact Nat.mul_lt_mul_of_pos_left low (by decide)
    have q := Nat.mul_le_mul_left (factorC A) (lowCharge f le z h)
    rw [Nat.mul_one] at q
    exact Nat.le_trans (Nat.le_add_right _ _) q
  · obtain ⟨s,l,r⟩ := pickScale (F A) y (by unfold F;omega) py
    have big : cutoff A ≤ s := by
      apply Classical.byContradiction
      intro e
      have := Nat.pow_le_pow_right (by decide : 0<2)
        (Nat.mul_le_mul_left (F A) (show s+1≤cutoff A by omega))
      omega
    refine ⟨window A s,(room A s big).1,.inr (parameter A s y big l r).2.2.1,?_⟩
    intro a H u e le f eq _
    have out := many f le A s sep big (by rw [eq];assumption) (by rw [eq];assumption) rfl
    exact Nat.le_trans out (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
end RCC16

#print axioms RCC16.lowCharge
#print axioms RCC16.chunk
