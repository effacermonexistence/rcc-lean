import Credit
namespace RCC16
open RCC14.Deadline

def bank (g : Stream) (H A i : Nat) :=
  (tiny A+3)*w g H 0*reserve (g H) (g i)
def total (g : Stream) (H A i : Nat) :=
  2^H * (weight g H i + bank g H A i) + (6*factorC A)*value g H i

variable (g : Stream) (H A : Nat) (mo : Mono g) (origin : g 0 = 0)
include mo origin

theorem purchase (i n : Nat) (le : i≤H) (bound : n=tiny A ∨ n*n≤w g H i) :
    n*q g H i ≤ bank g H A i ∧
      ∀ j, j≤H → g i < g j → n*q g H i + bank g H A j ≤ bank g H A i := by
  let k := (tiny A+3)*w g H 0
  have kp := live g H 0
  have cap : n ≤ k*2^(g i/2) := by
    rcases bound with rfl|t
    · refine Nat.le_trans ?_ (Nat.le_mul_of_pos_right k (Nat.two_pow_pos _))
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ kp)
    · have m := squeeze (g i) _ n kp (Nat.le_trans t (maxSize g H mo origin _ le))
      exact Nat.le_trans m (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
  have b := Nat.mul_le_mul_right (q g H i) cap
  rw [Nat.mul_assoc,Nat.mul_comm (2^(g i/2))] at b
  constructor
  · apply Nat.le_trans b
    exact Nat.mul_le_mul_left k (Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_left _ (by split <;> decide)))
  · intro j hj lt
    have drop := Nat.mul_le_mul_left k (reserveDrop _ _ _ lt (mo j H hj))
    rw [Nat.mul_add] at drop
    change k*reserve _ _ + k*(q g H i*_) ≤ _ at drop
    change _ + k*reserve _ _ ≤ k*reserve _ _
    omega

theorem advance (sep : Gap A) (i : Nat) (le : i<H) :
    2^H*weight g H H ≤ total g H A i ∨
    ∃ j, i<j ∧ j≤H ∧ total g H A j ≤ total g H A i := by
  obtain ⟨n,hn,bnd,v⟩ := flatCost g H mo A sep i
  have credit := purchase g H A mo origin i n (by omega) bnd
  by_cases short : H<i+n
  · left
    have e := elapsed g H mo i (H-i)
    rw [Nat.add_sub_of_le (by omega)] at e
    have c := Nat.le_trans (Nat.mul_le_mul_right (q g H i) (show H-i≤n by omega)) credit.1
    exact Nat.le_trans (Nat.mul_le_mul_left (2^H) (show weight g H H ≤ weight g H i+bank g H A i by omega))
      (Nat.le_add_right _ _)
  right
  have up : i+n≤H := by omega
  refine ⟨i+n,by omega,up,?_⟩
  have e := elapsed g H mo i n
  by_cases same : g (i+n)=g i
  · have r := v up same
    have eq : bank g H A (i+n)=bank g H A i := by simp [bank,same]
    have p := Nat.mul_le_mul_left (2^H) e
    rw [Nat.mul_add] at p
    unfold total
    rw [eq,Nat.mul_add,Nat.mul_add (2^H) (weight g H i)]
    omega
  · have p := credit.2 _ up (by have := mo i (i+n) (by omega);omega)
    have q' := Nat.mul_le_mul_left (6*factorC A) (energyDown g H mo i (i+n) (by omega) up)
    exact Nat.add_le_add (Nat.mul_le_mul_left (2^H) (by omega)) q'

theorem initial (sep : Gap A) :
    weight g H H ≤ (4*(tiny A+3)+6*factorC A)*(2^(g H) * w g H 0) := by
  have endpt (fuel i : Nat) (ok : H≤i+fuel) (le : i≤H) :
      2^H*weight g H H ≤ total g H A i := by
    induction fuel generalizing i with
    | zero =>
      have eq : i=H := by omega
      subst i
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
    | succ n ih =>
      by_cases lt : i<H
      · rcases advance g H A mo origin sep i lt with f|⟨j,hj,up,f⟩
        · exact f
        · exact Nat.le_trans (ih j (by omega) up) f
      · have eq : i=H := by omega
        subst i
        exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos H)
  apply Nat.le_trans (endpt H 0 (by omega) (Nat.zero_le _))
  apply Nat.le_of_eq
  simp only [total,bank,value,weight,reserve,q,origin,Nat.sub_zero,Nat.zero_mod,
    Nat.zero_div,Nat.pow_zero,Nat.mul_one,clk,width,Nat.one_mul,Nat.zero_add,ite_true]
  rw [Nat.add_mul (4*(tiny A+3)) (6*factorC A),Nat.mul_add (2^H) (4*(tiny A+3)*_)]
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

def mass (g : Stream) (H : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => mass g H n + q g H (n+1)
def bill (g : Stream) (H : Nat) := 2^(g H)+mass g H H
def messages (g : Stream) (H : Nat) := need g 0 H
omit mo origin in
theorem shift (n : Nat) : weight g H n + q g H n = q g H 0 + mass g H n := by
  induction n with
  | zero => simp [mass,weight]
  | succ n ih => rw [weight,mass];omega

theorem threshold (sep : Gap A) :
    2^(g H)*messages g H ≤ bill g H ∧
    bill g H ≤ (1+4*(tiny A+3)+6*factorC A)*(2^(g H)*messages g H) := by
  have p := initial g H A mo origin sep
  have t := top g H mo origin
  have d := shift g H H
  have a : q g H H = 1 := by simp [q]
  have b : q g H 0 = 2^(g H) := by simp [q,origin]
  have m : w g H 0=messages g H := by simp [w,messages]
  rw [m] at p t
  unfold bill
  rw [Nat.add_assoc 1,Nat.add_mul 1,Nat.one_mul]
  have s := Nat.mul_pos (Nat.two_pow_pos (g H)) (live g H 0)
  rw [m] at s
  omega
end RCC16

#print axioms RCC16.purchase
#print axioms RCC16.advance
#print axioms RCC16.initial
#print axioms RCC16.shift
#print axioms RCC16.threshold
