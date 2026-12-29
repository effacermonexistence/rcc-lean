import Linear
namespace Oxford
-- Number of positive ternary events by binary deadline t.
def tri : S
| 0 => 0
| t+1 => if 3*3^tri t ≤ 2^(t+1) then tri t+1 else tri t

def mult (t : Nat) := if 3*3^tri t ≤ 2^(t+1) then 3 else 1
def sample : S
| 0 => 2
| t+1 => (mult t * sample t + 1) / 2
def err (t : Nat) := (mult t * sample t)%2

theorem digits (t : Nat) : 3^tri t ≤ 2^t ∧ 2^t < 3*3^tri t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [tri];split
    · rw [Nat.pow_succ 3];rw [Nat.pow_succ 2] at *;omega
    · rw [Nat.pow_succ 2] at *;omega

theorem triStep (t : Nat) : tri t ≤ tri (t+1) ∧ tri (t+1) ≤ tri t+1 := by
  rw [tri];split <;> omega

theorem concrete : Orbit mult err sample tri := by
  constructor
  · constructor
    · intro t;unfold mult;split <;> simp
    · intro t;unfold err;omega
    · intro t;rw [sample];unfold err;omega
  · rfl
  · intro t;induction t with
    | zero => decide
    | succ t ih => rw [sample];unfold mult;split <;> omega
  · rfl
  · intro t;unfold P mult;rw [tri];split
    · rw [Nat.pow_succ]
    · simp
  · exact fun t => (digits t).1
  · exact fun t => (digits t).2
  · intro i j h;induction h with
    | refl => exact Nat.le_refl _
    | @step k _ ih => exact Nat.le_trans ih (triStep k).1
  · intro i j;induction j with
    | zero => simp
    | succ j ih =>
      have := (triStep (i+j)).2
      rw [←Nat.add_assoc];omega

-- X_0=1. Height zero is one simultaneous event, giving X_1=2.
-- At event n>0 choose the lesser of the next positive powers 2^a,3^d.
def step (st : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let (a,d,y) := st
  if 3^(d+1) ≤ 2^(a+1) then (a,d+1,3*y) else (a+1,d,(y+1)/2)
def trace : Nat → Nat × Nat × Nat
| 0 => (0,0,1)
| 1 => (0,0,2)
| n+2 => step (trace (n+1))
def X (n : Nat) := (trace n).2.2
def idx (t : Nat) := t+tri t+1

theorem noTie (a d : Nat) : 3^(d+1) ≠ 2^(a+1) := by
  have z (i : Nat) : 3^i % 2 = 1 := by
    induction i with
    | zero => decide
    | succ i ih => rw [Nat.pow_succ];omega
  have := z (d+1);rw [Nat.pow_succ 2];omega

theorem next {n : Nat} (h : 0<n) : trace (n+1) = step (trace n) := by
  cases n with
  | zero => omega
  | succ n => rfl

theorem observe (t : Nat) : trace (idx t) = (t,tri t,sample t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have p : 0<idx t := Nat.succ_pos _
    by_cases f : 3*3^tri t ≤ 2^(t+1)
    · have a : tri (t+1)=tri t+1 := by rw [tri,if_pos f]
      have w : idx (t+1)=idx t+1+1 := by unfold idx;omega
      have q : 3^(tri t+1) ≤ 2^(t+1) := by rw [Nat.pow_succ];omega
      have z : ¬ 3^(tri t+1+1) ≤ 2^(t+1) := by
        have := (digits (t+1)).2;rw [a] at this;rw [Nat.pow_succ];omega
      rw [w,next (by omega),next p,ih,a,sample]
      simp only [step,q,if_true,z,if_false,mult,f]
    · have a : tri (t+1)=tri t := by rw [tri,if_neg f]
      have w : idx (t+1)=idx t+1 := by unfold idx;omega
      have q : ¬3^(tri t+1) ≤ 2^(t+1) := by rw [Nat.pow_succ];omega
      rw [w,next p,ih,a,sample]
      simp only [step,q,if_false,mult,f,Nat.one_mul]

theorem between (n : Nat) (hn : 0<n) :
    ∃ t, t+1 ≤ n ∧ n ≤ 2*t+2 ∧ sample t ≤ X n ∧ X n ≤ 3*sample t := by
  have aux (j : Nat) (hj : n < idx j) : ∃ t, idx t ≤ n ∧ n < idx (t+1) := by
    induction j with
    | zero => have : idx 0=1 := rfl; omega
    | succ j ih =>
      by_cases h : n < idx j
      · exact ih h
      · exact ⟨j,by omega,hj⟩
  obtain ⟨t,l,u⟩ := aux n (by unfold idx;omega)
  have a := triStep t
  have b := concrete.pace 0 t
  simp only [Nat.zero_add,concrete.init] at b
  unfold idx at l u
  refine ⟨t,by omega,by omega,?_⟩
  by_cases r : n=idx t
  · unfold X;rw [r,observe];simp;omega
  · unfold idx at r
    have q : 3^(tri t+1) ≤ 2^(t+1) := by
      apply Classical.byContradiction;intro p
      rw [Nat.pow_succ] at p
      have : tri (t+1)=tri t := by rw [tri,if_neg (by omega)]
      omega
    unfold X
    rw [show n=idx t+1 by unfold idx;omega,next (n:=idx t) (Nat.succ_pos _),observe]
    simp [step,q];omega

theorem nairne (gap : PowerGap) :
    ∃ c n : Nat, 0<c ∧ ∀ j, n ≤ j → j ≤ c * X j ∧ X j ≤ 12*j := by
  obtain ⟨c,n,hc,h⟩ := linear _ _ _ _ concrete gap
  refine ⟨2*c+2,2*n+2,by omega,?_⟩
  intro j hj
  obtain ⟨t,a,b,d,f⟩ := between j (by omega)
  obtain ⟨l,u⟩ := h t (by omega)
  have z := Nat.mul_le_mul_left c d
  have := concrete.positive t
  rw [Nat.add_mul,Nat.mul_assoc]
  omega
end Oxford
#print axioms Oxford.nairne
