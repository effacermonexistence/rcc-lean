import Phases
namespace RCC16
open RCC14.Deadline
abbrev Stream := Nat → Nat
def Mono (g : Stream) := ∀ i j, i≤j → g i ≤ g j
def radix (g : Stream) (t : Nat) := 2 * 2^(g (t+1)-g t)
def need (g : Stream) (t : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => (oddFan t*need g (t+1) n + (radix g t - 1))/radix g t
def Fits (g : Stream) (t : Nat) : Nat → Nat → Prop
  | 0,k => 1 ≤ k
  | n+1,k => ∃ v, oddFan t * v ≤ radix g t*k ∧ Fits g (t+1) n v

theorem radixPos (g i) : 0 < radix g i := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
theorem least (g t n k) : Fits g t n k ↔ need g t n ≤ k := by
  induction n generalizing t k with
  | zero => exact Iff.rfl
  | succ n ih =>
    have rp := radixPos g t
    rw [Fits,need,Nat.div_le_iff_le_mul rp,Nat.mul_comm k]
    constructor
    · rintro ⟨j,p,h⟩
      have := Nat.mul_le_mul_left (oddFan t) ((ih _ _).mp h);omega
    · intro h;exact ⟨_,by omega,(ih _ _).mpr (Nat.le_refl _)⟩

theorem ordinary (n t : Nat) : need (fun _ => 0) t n = cost oddFan t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [need,ih];rfl

variable (g : Stream) (H : Nat)
def w (g : Stream) (H i : Nat) := need g i (H-i)
def q (g : Stream) (H i : Nat) := 2^(g H-g i)
def value (g : Stream) (H i : Nat) := q g H i*(clk H i*w g H i)

theorem live (i : Nat) : 0<w g H i := by
  unfold w
  generalize H-i=n
  induction n generalizing i with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have v := ih (i+1)
    have b : 0<oddFan i := by unfold oddFan;split <;> decide
    have h := Nat.mul_pos b v
    rw [need]
    exact (Nat.le_div_iff_mul_le (radixPos g i)).mpr (by have := radixPos g i;rw [Nat.one_mul];omega)

theorem bundle (i : Nat) (hi : i<H) :
    oddFan i*w g H (i+1) ≤ radix g i*w g H i ∧
    radix g i*w g H i ≤ oddFan i*w g H (i+1)+radix g i-1 := by
  have p := radixPos g i
  have a : w g H i = (oddFan i*w g H (i+1)+(radix g i-1))/radix g i := by
    unfold w
    conv => lhs;rw [show H-i=H-(i+1)+1 by omega,need]
  have t := (Nat.div_le_iff_le_mul p).mp (Nat.le_of_eq a.symm)
  have d := (Nat.le_div_iff_mul_le p).mp (Nat.le_of_eq a)
  rw [Nat.mul_comm (w g H i)] at t d
  omega

theorem stepCost (mo : Mono g) (i : Nat) (hi : i<H) :
    value g H (i+1) ≤ value g H i ∧
    value g H i ≤ value g H (i+1)+q g H i*2^H := by
  have d : q g H (i+1)*radix g i = 2*q g H i := by
    unfold q radix
    rw [Nat.mul_left_comm,←Nat.pow_add,show g H-g (i+1)+(g (i+1)-g i)=g H-g i by
      have := mo i (i+1) (by omega);have := mo (i+1) H hi;omega]
  have transform : (q g H (i+1)*clk H i)*(radix g i*w g H i) = 2*value g H i := by
    unfold value
    rw [←Nat.mul_assoc,Nat.mul_right_comm (q g H (i+1)) (clk H i) (radix g i),d];simp only [Nat.mul_assoc]
  have shifted : (q g H (i+1)*clk H i)*(oddFan i*w g H (i+1)) = 2*value g H (i+1) := by
    unfold value
    rw [←Nat.mul_assoc,Nat.mul_assoc (q _ _ _),Nat.mul_comm (clk H i),tick _ _ hi]
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  have cap : (q g H (i+1)*clk H i)*radix g i ≤ 2*(q g H i*2^H) := by
    rw [Nat.mul_right_comm,d,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (rangeClk _ _ (by omega)).1)
  have r := bundle g H i hi
  have x := Nat.mul_le_mul_left (q g H (i+1)*clk H i) r.1
  have y := Nat.mul_le_mul_left (q g H (i+1)*clk H i)
    (show radix g i*w g H i ≤ oddFan i*w g H (i+1)+radix g i by omega)
  rw [Nat.mul_add] at y
  omega

def weight (g : Stream) (H : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => weight g H i + q g H i

theorem global (mo : Mono g) (i : Nat) (hi : i≤H) :
    value g H i ≤ value g H 0 ∧
    value g H 0 ≤ value g H i + weight g H i*2^H := by
  induction i with
  | zero => simp [weight]
  | succ t ih =>
    have x := ih (by omega)
    have y := stepCost g H mo t hi
    rw [weight,Nat.add_mul];omega

theorem top (mo : Mono g) (origin : g 0=0) :
    2^(g H)*w g H 0 ≤ 1+weight g H H := by
  have e := (global g H mo H (Nat.le_refl _)).2
  have x : value g H H ≤ 2^H := by
    simpa [value,w,q,need] using (rangeClk H H (Nat.le_refl H)).1
  have y : value g H 0 = (2^(g H)*w g H 0)*2^H := by
    simp [value,q,origin,clk,width,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos H)
  rw [Nat.add_mul,Nat.one_mul];omega

theorem maxSize (mo : Mono g) (origin : g 0=0) (t) (ht : t≤H) :
    w g H t ≤ 3 * w g H 0 * 2^(g t) := by
  have e := (global g H mo t ht).1
  have y : value g H 0 = q g H t * (2^H * (w g H 0 * 2^(g t))) := by
    unfold value q
    have d : 2^(g H-g 0) = 2^(g H-g t)*2^(g t) := by
      rw [←Nat.pow_add,origin,Nat.sub_zero,Nat.sub_add_cancel (mo _ _ ht)]
    rw [d];simp [clk,width,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [y] at e
  have b := Nat.le_of_mul_le_mul_left e (Nat.two_pow_pos _)
  have s := Nat.mul_le_mul_right (w g H t) (Nat.le_of_lt (rangeClk t H ht).2)
  rw [Nat.mul_assoc] at s
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos H)
  rw [Nat.mul_assoc 3,Nat.mul_left_comm _ 3];omega

end RCC16

#print axioms RCC16.radixPos
#print axioms RCC16.least
#print axioms RCC16.ordinary
#print axioms RCC16.live
#print axioms RCC16.bundle
#print axioms RCC16.stepCost
#print axioms RCC16.global
#print axioms RCC16.top
#print axioms RCC16.maxSize
