import Nairne
import Deadline
namespace Oxford
open RCC14.Deadline
theorem sameW (n : Nat) : width n = P tri n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [width,ih,←concrete.rad]
    unfold mult P; split <;> simp_all [P,Nat.mul_comm]
theorem sameFan (n : Nat) : oddFan n = mult n := by
  unfold oddFan;rw [sameW];rfl

theorem cocycle (t i : Nat) : ∃ v : Nat, (v=1 ∨ v=3) ∧
    P tri (t+i) = P tri t * P tri i * v := by
  have lo := Nat.mul_le_mul (digits t).1 (digits i).1
  have hi := Nat.mul_lt_mul_of_pos_right (digits t).2 (show 0<2^i from Nat.pow_pos (by decide))
  have j := Nat.mul_lt_mul_of_pos_left (digits i).2 (show 0<3*3^tri t from Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  have p := (digits (t+i)).1
  have q := (digits (t+i)).2
  rw [←Nat.pow_add,←Nat.pow_add] at lo
  have a : tri t+tri i ≤ tri (t+i) := by
    apply Classical.byContradiction;intro ne
    have x := Nat.pow_le_pow_right (n:=3) (by decide) (show tri (t+i)+1 ≤ tri t+tri i by omega)
    rw [Nat.pow_succ] at x;omega
  have c : tri (t+i) ≤ tri t+tri i+1 := by
    apply Classical.byContradiction;intro ne
    have x := Nat.pow_le_pow_right (n:=3) (by decide) (show tri t+tri i+1+1 ≤ tri (t+i) by omega)
    rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_add] at x
    rw [Nat.pow_add] at p
    rw [show 3*3^tri t*(3*3^tri i) = 3^tri t*3^tri i*3*3 by ac_rfl] at j
    omega
  by_cases e : tri (t+i)=tri t+tri i
  · exact ⟨1,Or.inl rfl,by simp [P,e,Nat.pow_add]⟩
  · exact ⟨3,Or.inr rfl,by unfold P;rw [show tri (t+i)=tri t+tri i+1 by omega,Nat.pow_succ,Nat.pow_add]⟩

theorem bridge (t i v : Nat) (hv : v=1 ∨ v=3) (rel : P tri (t+i) = P tri t*P tri i*v) :
    v * sample i ≤ 6*cost oddFan t i ∧ cost oddFan t i ≤ v*sample i := by
  induction i generalizing t v with
  | zero =>
    have a : P tri 0=1 := rfl
    rw [Nat.add_zero,a,Nat.mul_one] at rel
    have w := Nat.eq_of_mul_eq_mul_left (show 0<P tri t from Nat.pow_pos (by decide))
      (show P tri t * v = P tri t * 1 by rw [←rel,Nat.mul_one])
    rw [w,cost,sample];decide
  | succ i ih =>
    obtain ⟨u,hu,h⟩ := cocycle (t+1) i
    have g := ih _ _ hu h
    have eq : mult t * u = mult i * v := by
      rw [show t+1+i=t+(i+1) by omega,rel,←concrete.rad,←concrete.rad] at h
      apply Nat.eq_of_mul_eq_mul_left (show 0<P tri t*P tri i from Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      calc
        _ = P tri t * mult t * P tri i * u := by ac_rfl
        _ = _ := by rw [←h];ac_rfl
    rw [cost,sameFan,sample]
    rcases hu with a|a <;> rcases hv with c|c <;>
      rcases concrete.fan t with d|d <;> rcases concrete.fan i with f|f <;>
      rw [a] at g <;> rw [a,c,d,f] at eq <;> rw [c,d,f] <;> omega

theorem rccLinear (gap : PowerGap) : ∃ c n : Nat, 0<c ∧ ∀ h, n≤h →
    h ≤ c*cost oddFan 0 h ∧ cost oddFan 0 h ≤ 4*h := by
  obtain ⟨c,n,hc,g⟩ := linear _ _ _ _ concrete gap
  refine ⟨c*6,n,Nat.mul_pos hc (by decide),?_⟩
  intro h p
  have w := bridge 0 h 1 (Or.inl rfl) (by simp [P,concrete.init])
  rw [Nat.one_mul] at w
  rw [Nat.mul_assoc]
  exact ⟨Nat.le_trans (g h p).1 (Nat.mul_le_mul_left c w.1),Nat.le_trans w.2 (g h p).2⟩
end Oxford
#print axioms Oxford.rccLinear
