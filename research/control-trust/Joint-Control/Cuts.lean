import VMargin

namespace Challenge.Cuts
open RCC16 (Stream Mono)
open RCC14.Deadline (width oddFan band)
open RCC18.Time (inc count widthStep)
open RCC18.Raw (capacity radix)
open RCC18.Margin (spread odd cancelOdd)
abbrev slots (d : Stream) (k : Nat) := capacity (inc d) k
def W (d : Stream) (a b : Nat) := 2^(d b-d a)
def gap (d : Stream) (k i : Nat) :=
  oddFan i * slots d k (i+1) < W d i (i+1) * slots d k i
theorem pos (d a b) : 0<W d a b := Nat.two_pow_pos _
theorem parts {d : Stream} (md : Mono d) {a b c : Nat} (i : a≤b) (j : b≤c) :
    W d a c=W d a b*W d b c := by
  unfold W
  rw [←Nat.pow_add];congr 1
  have := md a b i
  have := md b c j
  omega
theorem fit (d k i) :
    oddFan i * slots d k (i+1) ≤ W d i (i+1) * slots d k i :=
  Nat.mul_div_le _ _

variable {d : Stream} {k : Nat}
theorem narrow (md : Mono d) (z : d 0=0) (a i : Nat) (s : 3*(2^d a*k)≤i) :
    slots d k i ≤ W d a i := by
  have high := Nat.lt_two_pow_self (n:=i)
  have := (band i).2
  have b : 2^d a*k ≤ width i := by omega
  obtain ⟨y,w⟩ := odd i
  apply Nat.le_of_mul_le_mul_left _ (show 0<width i by omega)
  apply Nat.le_trans (count d md z k i)
  have : 2^d i≤2^d a*W d a i := by
    unfold W;rw [←Nat.pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_trans (Nat.mul_le_mul_right k this)
  rw [Nat.mul_right_comm];exact Nat.mul_le_mul_right _ b

theorem spare (md : Mono d) (ok : ∀ i, 0<slots d k i) (s : Nat) :
    ∃ h, s≤h ∧ h<s+3*slots d k s ∧ gap d k h := by
  apply Classical.byContradiction
  intro abs
  have ex (n : Nat) (l : n ≤ 3*slots d k s) :
      width (s+n)*slots d k (s+n) = W d s (s+n)*(width s*slots d k s) := by
    induction n with
    | zero => simp [W]
    | succ n ih =>
      have f : oddFan (s+n)*slots d k (s+n+1)=W d (s+n) (s+n+1)*slots d k (s+n) :=
        Nat.le_antisymm (fit _ _ _) (Nat.le_of_not_lt (fun p => abs ⟨s+n,by omega,by omega,p⟩))
      rw [←Nat.add_assoc,widthStep,Nat.mul_assoc,f,parts md (Nat.le_add_right s n)
        (Nat.le_succ _),Nat.mul_left_comm (width _),ih (by omega)]
      ac_rfl
  let n := 3*slots d k s
  have h := ex n (Nat.le_refl _)
  have dv : W d s (s+n) ∣ width (s+n)*slots d k (s+n) := ⟨_,h⟩
  obtain ⟨y,q⟩ := odd (s+n)
  rw [q] at dv
  have down : W d s (s+n) ≤ slots d k (s+n) :=
    Nat.le_of_dvd (ok _) (cancelOdd _ _ _ dv)
  have b := Nat.mul_le_mul_left (width (s+n)) down
  rw [h,Nat.mul_comm (width (s+n))] at b
  have u := Nat.le_of_mul_le_mul_left b (pos _ _ _)
  have small := Nat.le_trans (spread s n) (Nat.mul_le_mul_left 3 u)
  rw [Nat.mul_comm (width s),←Nat.mul_assoc] at small
  obtain ⟨_,wt⟩ := odd s
  exact Nat.not_le_of_lt (Nat.lt_two_pow_self (n:=n))
    (Nat.le_of_mul_le_mul_right small (by omega))

structure Cut (d : Stream) (k a h b : Nat) : Prop where
  left : a≤h
  right : h+1≤b
  first : slots d k h ≤ W d a h
  hole : gap d k h
  last : slots d k b ≤ W d (h+1) b

theorem extend (md : Mono d) (z : d 0=0) (ok : ∀ i, 0<slots d k i) (a : Nat) :
    ∃ h b, Cut d k a h b := by
  obtain ⟨h,i,_,j⟩ := spare md ok (a+3*(2^d a*k))
  exact ⟨h,h+1+3*(2^d (h+1)*k),by
    exact ⟨by omega,by omega,narrow md z _ _ (by omega),j,narrow md z _ _ (by omega)⟩⟩
end Challenge.Cuts

#print axioms Challenge.Cuts.pos
#print axioms Challenge.Cuts.parts
#print axioms Challenge.Cuts.fit
#print axioms Challenge.Cuts.narrow
#print axioms Challenge.Cuts.spare
#print axioms Challenge.Cuts.extend
