import VClock
namespace RCC18.Margin
open RCC16 (Stream Mono)
open RCC18.Time
open RCC14.Deadline (width oddFan band)

def Flow (d f : Stream) (M : Nat) :=
  (∀ i, 1 ≤ f i ∧ f i ≤ M) ∧
  ∀ i, oddFan i*f (i+1) ≤ 2^(inc d i)*f i

def Uniform (d : Stream) := ∃ B, 0<B ∧ ∀ i, d i+B+2 ≤ d (i+B)

def volume (f : Stream) (i : Nat) := width i * f i
def scale (d : Stream) (i n : Nat) := 2^(d (i+n)-d i)

theorem concatenate (d : Stream) (mo : Mono d) (i n m : Nat) :
    scale d i (n+m) = scale d i n * scale d (i+n) m := by
  unfold scale
  rw [←Nat.pow_add,←Nat.add_assoc]
  have := mo i (i+n) (by omega)
  have := mo (i+n) (i+n+m) (by omega)
  congr 1;omega

theorem cancelOdd (n x y : Nat) (h : 2^n ∣ (2*y+1)*x) : 2^n ∣ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨z,e⟩ := h
    rw [Nat.pow_succ,Nat.mul_right_comm] at e
    have ex : x=x/2*2 := by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at e;omega
    have e' : 2^n ∣ (2*y+1)*(x/2) := by
      refine ⟨z,?_⟩
      apply Nat.eq_of_mul_eq_mul_right (by decide : 0<2)
      rw [Nat.mul_assoc,←ex,e]
    obtain ⟨v,p⟩ := ih (x/2) e'
    exact ⟨v,by rw [Nat.pow_succ,Nat.mul_right_comm,←p,←ex]⟩

theorem odd (n : Nat) : ∃ y, width n=2*y+1 := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨y,e⟩ := ih
    rw [widthStep, e]
    unfold oddFan
    split
    · exact ⟨3*y+1,by omega⟩
    · exact ⟨y,by omega⟩

theorem spread (i n : Nat) : 2^n * width i ≤ 3 * width (i+n) := by
  have t := Nat.mul_le_mul_left (2^n) (band i).1
  rw [Nat.mul_comm (2^n) (2^i),←Nat.pow_add] at t
  exact Nat.le_trans t (band _).2

variable {d f : Stream} {M : Nat} (mo : Mono d) (v : Flow d f M)
include v

theorem positive (i : Nat) : 0<volume f i := by
  obtain ⟨y,e⟩ := odd i
  exact Nat.mul_pos (by omega : 0<width i) (v.1 i).1

theorem one (i : Nat) :
    volume f (i+1) = scale d i 1 * volume f i ∨
    (3*M+1)*volume f (i+1) ≤ 3*M*(scale d i 1*volume f i) := by
  let a := oddFan i*f (i+1)
  let b := 2^(inc d i)*f i
  have e : volume f (i+1)=width i*a := by unfold volume a;rw [widthStep,Nat.mul_assoc]
  have g : scale d i 1*volume f i=width i*b := by unfold volume scale b inc;ac_rfl
  rw [e,g]
  rcases Nat.eq_or_lt_of_le (v.2 i) with t|t
  · exact Or.inl (congrArg _ t)
  · right
    have small : a≤3*M := Nat.mul_le_mul (by unfold oddFan;split <;> decide) (v.1 _).2
    have p := Nat.mul_le_mul_left (3*M) (show a+1≤b from t)
    rw [Nat.mul_succ] at p
    rw [Nat.mul_left_comm (3*M+1),Nat.mul_left_comm (3*M)]
    apply Nat.mul_le_mul_left
    rw [Nat.succ_mul];omega

include mo

theorem stepBlock (i n : Nat) :
    volume f (i+n) = scale d i n * volume f i ∨
    (3*M+1)*volume f (i+n) ≤ 3*M*(scale d i n*volume f i) := by
  induction n with
  | zero => left;simp [scale]
  | succ n ih =>
    rw [concatenate _ mo i n 1,←Nat.add_assoc]
    have e := one v (i+n)
    have up : volume f (i+n+1) ≤ scale d (i+n) 1 * volume f (i+n) := by
      unfold volume
      rw [widthStep,Nat.mul_assoc,Nat.mul_left_comm (scale _ _ _)]
      exact Nat.mul_le_mul_left _ (v.2 _)
    rcases ih with h|h
    · rw [Nat.mul_comm (scale d i n),Nat.mul_assoc,←h]
      exact e
    · right
      apply Nat.le_trans (Nat.mul_le_mul_left _ up)
      rw [Nat.mul_left_comm (3*M+1)]
      exact Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_of_eq (by ac_rfl))

theorem payment (H : Nat) (big : 3*M<2^H) (i : Nat) :
    (3*M+1)*volume f (i+H) ≤ 3*M*(scale d i H*volume f i) := by
  rcases stepBlock mo v i H with eq|paid
  · have div : scale d i H ∣ f (i+H) := by
      obtain ⟨y,t⟩ := odd (i+H)
      apply cancelOdd _ _ y
      rw [←t]
      exact ⟨volume f i,eq⟩
    have le := Nat.le_of_dvd (v.1 _).1 div
    have a := Nat.mul_le_mul_left (width (i+H)) le
    change _ ≤ volume f (i+H) at a
    rw [eq,Nat.mul_comm] at a
    have q := Nat.le_of_mul_le_mul_left a (Nat.two_pow_pos _)
    have r := Nat.le_trans (spread i H) (Nat.mul_le_mul_left 3 (Nat.le_trans q
      (Nat.mul_le_mul_left _ (v.1 _).2)))
    rw [←Nat.mul_assoc,Nat.mul_right_comm 3] at r
    obtain ⟨y,t⟩ := odd i
    exact False.elim (Nat.not_le_of_lt big (Nat.le_of_mul_le_mul_right r (by omega)))
  · exact paid

theorem repeated (H : Nat) (big : 3*M<2^H) (i j : Nat) :
    (3*M+j)*volume f (i+j*H) ≤ (3*M)*(scale d i (j*H)*volume f i) := by
  induction j with
  | zero => simp [scale]
  | succ j ih =>
    let A := 3*M
    let a := volume f (i+j*H+H)
    let r := scale d (i+j*H) H
    let x := volume f (i+j*H)
    have e : (A+1)*a ≤ A*(r*x) := payment mo v H big _
    have up : a ≤ r*x := by
      have pos := (v.1 0)
      apply Nat.le_of_mul_le_mul_left _ (show 0<A by unfold A;omega)
      rw [Nat.succ_mul] at e;omega
    have z := Nat.mul_le_mul_left j up
    rw [Nat.succ_mul j,concatenate _ mo,←Nat.add_assoc i]
    have s : (A+(j+1))*a ≤ r*((A+j)*x) := by
      rw [Nat.mul_left_comm r,show A+(j+1)=A+1+j by omega,Nat.add_mul (A+1) j,Nat.add_mul A j]
      omega
    exact Nat.le_trans s (Nat.le_trans (Nat.mul_le_mul_left r ih) (Nat.le_of_eq (by unfold r; ac_rfl)))

theorem forcesMargin : Uniform d := by
  let H := 3*M
  let A := 3*M
  let j := A*(12*M)
  let B := j*H
  have pos : 0<M := by have := v.1 0;omega
  have pa : 0<A := Nat.mul_pos (by decide) pos
  have pj : 0<j := Nat.mul_pos pa (Nat.mul_pos (by decide) pos)
  refine ⟨B,Nat.mul_pos pj pa,?_⟩
  intro i
  have cut : j*width (i+B) ≤ A*(scale d i B * (width i*M)) := by
    have e := repeated mo v H (Nat.lt_two_pow_self (n:=3*M)) i j
    apply Nat.le_trans (Nat.mul_le_mul (Nat.le_add_left j A)
      (Nat.le_mul_of_pos_right _ (v.1 (i+B)).1))
    exact Nat.le_trans e (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (v.1 i).2)))
  have c : 2^(B+2)*width i ≤ 12*width (i+B) := by
    have p := spread i B
    rw [Nat.pow_add,Nat.mul_right_comm]
    rw [show (2:Nat)^2=4 by decide];omega
  have r := Nat.le_trans (Nat.mul_le_mul_left (A*M) c)
    (show (A*M)*(12*width (i+B)) ≤ A*(scale d i B*(width i*M)) from
      Nat.le_trans (Nat.le_of_eq (by unfold j;ac_rfl : (A*M)*(12*width (i+B))=j*width (i+B))) cut)
  have e : 2^(B+2) ≤ scale d i B := by
    obtain ⟨y,t⟩ := odd i
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos pa pos) (by omega : 0<width i))
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl :
      A*M*width i * 2^(B+2) = A*M*(2^(B+2)*width i))) (Nat.le_trans r (Nat.le_of_eq (by ac_rfl)))
  have l : B+2 ≤ d (i+B)-d i := by
    apply Nat.le_of_not_lt
    exact fun p => Nat.not_le_of_lt (Nat.pow_lt_pow_of_lt (by decide : 1<2) p) e
  omega
end RCC18.Margin

#print axioms RCC18.Margin.concatenate
#print axioms RCC18.Margin.cancelOdd
#print axioms RCC18.Margin.odd
#print axioms RCC18.Margin.spread
#print axioms RCC18.Margin.positive
#print axioms RCC18.Margin.one
#print axioms RCC18.Margin.stepBlock
#print axioms RCC18.Margin.payment
#print axioms RCC18.Margin.repeated
#print axioms RCC18.Margin.forcesMargin
