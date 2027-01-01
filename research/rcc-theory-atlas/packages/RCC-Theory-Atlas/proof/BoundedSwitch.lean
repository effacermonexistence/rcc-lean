import Dwell
namespace AtlasBound
open AtlasCoupling AtlasSwitch AtlasDwell

-- A trace may be cut before the current residence has reached k.
def feasible (k : Nat) :=
  ∃ C : Nat, ∀ x y n, Blocks k x y n → ∀ b t,
  energy (stay b t y) ≤ C*16^(n+t)*energy x

theorem short (b : Bool) (t : Nat) (z : State) (h : t<3) :
    energy (stay b t z) ≤ 2*16^t*energy z := by
  have once (y : State) : energy (stay b 1 y)≤18*energy y := by
    cases b
    · exact normBound 2 1 3 2 y
    exact normBound 2 3 1 2 y
  have c : t=0 ∨ t=1 ∨ t=2 := by omega
  rcases c with rfl|rfl|rfl
  · change energy z≤2*energy z;omega
  · have u := once z
    change energy (stay b 1 z)≤32*energy z;omega
  have u := once (stay b 1 z)
  have v := once z
  change energy (stay b 2 z)≤18*energy (stay b 1 z) at u
  change energy (stay b 2 z)≤512*energy z
  omega

theorem squeeze {x y : State} {t j : Nat} (h : costs x y t j) :
    energy y ≤ 16^t*energy x := by
  apply Nat.le_of_mul_le_mul_right _ (show 0<16^j from Nat.pow_pos (by decide))
  calc
    _ ≤ 15^j*16^t*energy x := h
    _ ≤ 16^j*16^t*energy x := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
    _ = _ := by ac_rfl

theorem enough (k : Nat) (h : 3≤k) : feasible k := by
  refine ⟨2,?_⟩
  intro x y n p b t
  obtain ⟨_,_,u⟩ := (AtlasDwell.exact k).mpr h _ _ _ p
  have tail : energy (stay b t y) ≤ 2*16^t*energy y := by
    by_cases e : t<3
    · exact short b t y e
    obtain ⟨_,_,j⟩ := segment b y t (by omega)
    apply Nat.le_trans (squeeze j)
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))
  rw [Nat.pow_add]
  exact Nat.le_trans tail (Nat.le_trans (Nat.mul_le_mul_left _ (squeeze u)) (Nat.le_of_eq (by ac_rfl)))

theorem legal (k : Nat) (h : k≤2) (n : Nat) :
    Blocks k (7,12) (twoPair n) (4*n) := by
  induction n with
  | zero => exact .start _
  | succ n ih =>
    rw [show 4*(n+1)=4*n+2+2 by omega,twoPair]
    exact .append false 2 (.append true 2 ih h) h

theorem gain (n : Nat) : (256+n)*256^n ≤ 256*257^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    calc
      _ = ((256+n)*256^n + 256^n)*256 := by
        rw [Nat.pow_succ,←Nat.mul_assoc,show 256+(n+1)=(256+n)+1 by omega,Nat.succ_mul]
      _ ≤ (256*257^n+257^n)*256 := Nat.mul_le_mul_right 256
        (Nat.add_le_add ih (Nat.pow_le_pow_left (by decide) n))
      _ = _ := by rw [Nat.pow_succ];omega

theorem necessary (k : Nat) (h : feasible k) : 3≤k := by
  obtain ⟨C,f⟩ := h
  apply Nat.le_of_not_gt
  intro small
  let n := 256*C
  have big : C*256^n < 257^n := by
    have c := gain n
    have eq : (256+n)*256^n=256*256^n+256*(C*256^n) := by unfold n;rw [Nat.add_mul,Nat.mul_assoc]
    have p : 0<256^n := Nat.pow_pos (by decide)
    omega
  have l := (twoGrow n).1
  have e := Nat.mul_le_mul l l
  have up : energy (twoPair n) ≤ C*16^(4*n)*193 :=
    f _ _ _ (legal k (by omega) n) true 0
  have scaled : 16^(4*n)=256^n*256^n := by
    rw [Nat.pow_mul,←Nat.mul_pow]
  rw [scaled] at up
  have r := (twoGrow n).2
  have a : 193*(257^n*257^n) ≤ energy (twoPair n) := by
    unfold energy
    rw [show 193*(257^n*257^n)=(7*257^n)*(7*257^n)+(12*257^n)*(12*257^n) by
      rw [show 193=7*7+12*12 by decide,Nat.add_mul];ac_rfl]
    exact Nat.add_le_add e (Nat.mul_le_mul r r)
  have lt : C*256^n*256^n < 257^n*257^n :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right big (Nat.pow_pos (by decide)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
  rw [←Nat.mul_assoc C,Nat.mul_comm _ 193] at up
  omega

theorem sharp (k : Nat) : feasible k ↔ 3≤k := ⟨necessary k,enough k⟩
end AtlasBound
