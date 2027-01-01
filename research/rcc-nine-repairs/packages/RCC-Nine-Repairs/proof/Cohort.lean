import Mind
namespace Nine.TALEK

/- At integer tick t, arrivals have unit amplitude with phase + or -,
   and a common alternating carrier removed. Each previous cohort
   halves in one tick. mass t is the numerator at denominator 2^t. -/
def mass (arrive : Nat → Int) : Nat → Int
  | 0 => arrive 0
  | n+1 => mass arrive n + (↑(2^(n+1) : Nat):Int)*arrive (n+1)

def bounded (f : Nat → Int) := ∃ B : Nat, ∀ n, (mass f n).natAbs≤B*2^n
def netBounded (f : Nat → Int) := ∃ B : Nat, ∀ n, (f n).natAbs≤B

theorem envelope {f : Nat → Int} {B : Nat} (h : ∀ n, (f n).natAbs≤B) (n : Nat) :
    (mass f n).natAbs≤2*B*2^n := by
  induction n with
  | zero => simp [mass];have := h 0;omega
  | succ n ih =>
    rw [mass]
    apply Nat.le_trans (Int.natAbs_add_le ..)
    rw [Int.natAbs_mul,Int.natAbs_ofNat]
    refine Nat.le_trans (Nat.add_le_add ih (Nat.mul_le_mul_left _ (h (n+1)))) ?_
    rw [Nat.pow_succ]
    exact Nat.le_of_eq (by rw [←Nat.mul_assoc (2*B),show 2*B*2^n*2=2*B*2^n+2*B*2^n by omega]
                           congr 1;ac_rfl)

theorem difference (f : Nat → Int) (n : Nat) :
    2^(n+1)*(f (n+1)).natAbs ≤ (mass f (n+1)).natAbs+(mass f n).natAbs := by
  have h := Int.natAbs_add_le (mass f (n+1)) (-(mass f n))
  rw [Int.natAbs_neg, mass,Int.add_right_comm,show mass f n + -mass f n=0 by omega,Int.zero_add,
      Int.natAbs_mul,Int.natAbs_ofNat] at h
  exact h

theorem criterion (f : Nat → Int) : bounded f ↔ netBounded f := by
  constructor
  · rintro ⟨B,h⟩
    refine ⟨2*B,?_⟩
    rintro (_|n)
    · have k := h 0;simp [mass] at k;omega
    have p : 0<2^(n+1) := Nat.pow_pos (by decide)
    apply Nat.le_of_mul_le_mul_left _ p
    have up : B*2^n ≤ B*2^(n+1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    have z := Nat.le_trans (difference f n) (Nat.add_le_add (h _) (Nat.le_trans (h n) up))
    rw [Nat.mul_comm _ (2*B),Nat.mul_assoc 2 B (2^_)]
    omega
  rintro ⟨B,h⟩
  exact ⟨2*B,envelope h⟩

def fades (f : Nat → Int) := ∀ precision : Nat, ∃ N, ∀ n≥N,
  precision*(mass f n).natAbs < 2^n
def balanced (f : Nat → Int) := ∃ N, ∀ n≥N, f n=0

theorem decayIff (f : Nat → Int) : fades f ↔ balanced f := by
  constructor
  · intro h
    obtain ⟨N,k⟩ := h 2
    refine ⟨N+1,?_⟩
    rintro (_|n) l
    · omega
    have lo := k n (by omega)
    have hi := k (n+1) (by omega)
    have step := difference f n
    by_cases e : f (n+1)=0
    · exact e
    have u := Nat.le_mul_of_pos_right (2^(n+1)) (Int.natAbs_pos.mpr e)
    rw [Nat.pow_succ] at u hi step
    omega
  rintro ⟨N,h⟩ m
  have eq (n) (t : N≤n) : mass f n=mass f N := by
    induction n with
    | zero => rw [show N=0 by omega]
    | succ n ih =>
      by_cases e : N=n+1
      · rw [e]
      rw [mass,h _ t,Int.mul_zero,Int.add_zero,ih (by omega)]
  have bound (n : Nat) : n<2^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ];omega
  refine ⟨N+m*(mass f N).natAbs,?_⟩
  intro n j
  rw [eq n (by omega)]
  exact Nat.lt_of_le_of_lt (by omega) (bound n)

-- One positive arrival per tick. Population increases forever but
-- the collective envelope is (2^(n+1)-1)/2^n < 2.
theorem oneNew (n : Nat) :
    mass (fun _ => 1) n + 1 = (↑(2^(n+1) : Nat):Int) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mass,Int.mul_one, Int.add_right_comm,ih,Nat.pow_succ 2 (n+1)]
                 omega

-- Equal counts and age distribution; same phase vs cancellation.
def surge (n : Nat) := (↑(2*(n+1) : Nat):Int)
theorem amplification : ¬bounded surge := by
  intro h
  obtain ⟨B,k⟩ := (criterion surge).mp h
  have a := k B
  rw [surge,Int.natAbs_ofNat] at a
  omega

theorem cancel (n : Nat) : mass (fun j => (↑(j+1 : Nat):Int)-↑(j+1 : Nat)) n=0 := by
  induction n with
  | zero => simp [mass]
  | succ n ih => rw [mass,ih];simp
end Nine.TALEK
