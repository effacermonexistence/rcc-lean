namespace RCC16
def F (A : Nat) := A+11
def D (A : Nat) := 2*F A+2
def p (A : Nat) := 2*D A
def cutoff (A : Nat) := 2*D A*(D A+1)+2*p A+1
def size (A s : Nat) := D A*s
def groups (A s : Nat) := 2*(size A s+1)*4^s
def window (A s : Nat) := groups A s * size A s
def mult (A s : Nat) := 3*2^(A*s)

private theorem ratio (w n : Nat) (h : n ≤ w) :
    (w+1)^n*(w-n) ≤ w^n*w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc]
    have e : (w+1)*(w-(n+1)) ≤ (w-n)*w := by
      rw [Nat.succ_mul,Nat.mul_comm (w-n),Nat.mul_sub,Nat.mul_sub,Nat.mul_succ]
      have z := Nat.mul_le_mul_left w h;rw [Nat.mul_succ] at z;omega
    exact Nat.le_trans (Nat.mul_le_mul_left _ e) (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ (ih (by omega)))

theorem entropy (A s : Nat) :
    2*((size A s+1)*(p A+1)^(size A s)) ≤ groups A s * (p A)^(size A s-s/p A) := by
  let w := p A
  let n := D A
  have npos : 0<n := by unfold n D;omega
  have wn : w=2*n := rfl
  have hp : 0<w := by omega
  have m := ratio w n (by omega)
  rw [show w-n=n by omega,show w^n*w=w^n*2*n by rw [Nat.mul_assoc,←wn]] at m
  have e := Nat.le_of_mul_le_mul_right m npos
  have e1 := Nat.pow_le_pow_left e s
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul] at e1
  have e2 : w^(s/w) ≤ 2^s := by
    have t := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n:=w))) (s/w)
    rw [←Nat.pow_mul] at t
    apply Nat.le_trans t
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.mul_comm];exact Nat.div_mul_le_self _ _
  have c : s/w ≤ n*s := Nat.le_trans (Nat.div_le_self _ _) (by
    have := Nat.mul_le_mul_right s npos;omega)
  have aux : (w+1)^(n*s) ≤ 4^s*w^(n*s-s/w) := by
    apply Nat.le_trans e1
    have u : w^(n*s)=w^(s/w)*w^(n*s-s/w) := by rw [←Nat.pow_add,Nat.add_sub_of_le c]
    rw [u,Nat.mul_right_comm,Nat.mul_comm _ (w^(n*s-s/w)),show (4:Nat)=2*2 by rfl,Nat.mul_pow]
    rw [Nat.mul_comm (2^s*2^s)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ e2)
  change 2*((n*s+1)*(w+1)^(n*s)) ≤ 2*(n*s+1)*4^s*w^(n*s-s/w)
  rw [←Nat.mul_assoc,Nat.mul_assoc (2*(n*s+1))]
  exact Nat.mul_le_mul_left _ aux

theorem room (A s : Nat) (big : cutoff A ≤ s) :
    0 < window A s ∧ window A s ≤ 2^(5*s) := by
  have h : 0<s := by unfold cutoff at big;omega
  have x : 0<D A := by unfold D;omega
  have d : 2*D A*(D A+1) ≤ 2^s := by
    have := Nat.lt_two_pow_self (n:=s); unfold cutoff at big;omega
  have one : size A s+1 ≤ (D A+1)*2^s := by
    have y := Nat.mul_le_mul_left (D A) (Nat.le_of_lt (Nat.lt_two_pow_self (n:=s)))
    have := Nat.two_pow_pos s
    unfold size
    rw [Nat.succ_mul];omega
  have two : size A s ≤ D A*2^s :=
    Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self)
  have z : 0<4^s := Nat.pow_pos (by decide)
  unfold window groups
  constructor
  · exact Nat.mul_pos (Nat.mul_pos (by omega) z) (Nat.mul_pos x h)
  · apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 one)) two)
    rw [show (5:Nat)=1+1+1+2 by decide,Nat.pow_mul,Nat.pow_add,Nat.pow_add,Nat.pow_add,
        Nat.pow_one,Nat.mul_pow,Nat.mul_pow,Nat.mul_pow]
    have a := Nat.mul_le_mul_right (2^s*2^s*4^s) d
    rw [show (4:Nat)=2*2 by rfl,Nat.mul_pow] at a
    simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,show (4:Nat)=2*2 by rfl,Nat.mul_pow] using a

theorem parameter (A s u : Nat) (big : cutoff A ≤ s) (le : 2^(F A*s)≤u)
    (hi : u<2^(F A*(s+1))) :
    3*u<2^(size A s) ∧
    6*(mult A s * window A s + 1) + 3*window A s ≤ 2*u ∧
    window A s * window A s ≤ u ∧
    size A s ≤ (D A*(2*p A))*(s/p A) := by
  have pos : 0<s := by unfold cutoff at big;omega
  have a := (room A s big).2
  have h : 0<p A := by unfold p D;omega
  have d : 2*p A ≤ s := by unfold cutoff at big;omega
  have q := Nat.div_add_mod s (p A)
  have m := Nat.mod_lt s h
  have e : s ≤ (2*p A)*(s/p A) := by rw [Nat.mul_assoc];omega
  have g : 2^(A*s+5*s+5) ≤ u := by
    apply Nat.le_trans _ le
    apply Nat.pow_le_pow_right (by decide)
    unfold F;rw [Nat.add_mul];omega
  have ub := Nat.mul_le_mul_left (2^(A*s)) a
  have aux : window A s ≤ 2^(A*s)*2^(5*s) := by
    rw [←Nat.pow_add];exact Nat.le_trans a (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.pow_add,Nat.pow_add,show (2:Nat)^5=32 by rfl] at g
  refine ⟨?_,?_,?_,?_⟩
  · have t : 2^(F A*(s+1)+2) ≤ 2^(size A s) := by
      apply Nat.pow_le_pow_right (by decide)
      unfold size D
      have r := Nat.mul_le_mul_left (F A) pos
      rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_succ];omega
    rw [Nat.pow_add,show (2:Nat)^2=4 by rfl] at t;omega
  · have := (room A s big).1;unfold mult;rw [Nat.mul_assoc];omega
  · apply Nat.le_trans (Nat.mul_le_mul a a)
    rw [←Nat.pow_add];apply Nat.le_trans _ le
    apply Nat.pow_le_pow_right (by decide);unfold F;rw [Nat.add_mul];omega
  · rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ e
end RCC16

#print axioms RCC16.entropy
#print axioms RCC16.room
#print axioms RCC16.parameter
