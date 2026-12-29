import Transfer
namespace Oxford
theorem jumps (n : Nat) : ∃ j, n≤j ∧ X (j+1)=3*X j := by
  apply Classical.byContradiction; intro h
  have steady (t : Nat) (ht : n≤t) : tri (t+1)=tri t := by
    have p : ¬ 3 * 3^tri t ≤ 2^(t+1) := by
      intro p
      have q : 3^(tri t+1) ≤ 2^(t+1) := by rw [Nat.pow_succ];omega
      apply h
      refine ⟨idx t, by unfold idx;omega,?_⟩
      unfold X
      rw [next (n:=idx t) (Nat.succ_pos _),observe]
      simp [step,q]
    rw [tri,if_neg p]
  have flat (t : Nat) : tri (n+t) = tri n := by
    induction t with
    | zero => rfl
    | succ t ih => rw [←Nat.add_assoc,steady (n+t) (by omega),ih]
  let t := 3*3^tri n
  have z := (digits (n+t)).2
  rw [flat] at z
  have a : t ≤ n+t := by omega
  exact (Nat.not_lt_of_ge (Nat.le_trans a (Nat.le_of_lt Nat.lt_two_pow_self))) z

-- The ratio has arbitrarily late pairs separated by a fixed positive amount.
theorem jumpGap (g : PowerGap) :
    ∃ c : Nat, 0<c ∧ ∀ n, ∃ j, n≤j ∧ 2≤j ∧
      (j+1)*j + c*((j+1)*X j) ≤ c*(j*X (j+1)) := by
  obtain ⟨c,T,hc,p⟩ := nairne g
  refine ⟨c,hc,?_⟩
  intro n
  obtain ⟨j,h,w⟩ := jumps (n+T+2)
  refine ⟨j,by omega,by omega,?_⟩
  have a := Nat.mul_le_mul_left (j+1) (p j (by omega)).1
  calc
    _ ≤ (2*(j+1))*(c*X j) := by
      rw [Nat.mul_assoc 2, Nat.mul_left_comm c (j+1)]; omega
    _ ≤ (3*j)*(c*X j) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [w];ac_rfl

theorem bitsBound (g : PowerGap) :
    ∃ c T : Nat, ∀ h, T≤h →
    h.log2 ≤ (RCC14.Deadline.cost RCC14.Deadline.oddFan 0 h).log2 + c ∧
    (RCC14.Deadline.cost RCC14.Deadline.oddFan 0 h).log2 ≤ h.log2+2 := by
  obtain ⟨c,T,hc,p⟩ := rccLinear g
  refine ⟨c.log2+1,T+1,?_⟩
  intro h ht
  let w := RCC14.Deadline.cost RCC14.Deadline.oddFan 0 h
  obtain ⟨a,b⟩ := p h (by omega)
  change h ≤ c*w at a
  change w ≤ 4*h at b
  have u : w ≠ 0 := by intro q;rw [q,Nat.mul_zero] at a;omega
  have v : h ≠ 0 := by omega
  constructor
  · have z := Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n:=w)) hc
    have y := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n:=c))
      (show 0<2^(w.log2+1) from Nat.pow_pos (by decide))
    rw [←Nat.pow_add] at y
    have f := (Nat.log2_lt v).mpr (Nat.lt_trans (Nat.lt_of_le_of_lt a z) y)
    change h.log2 ≤ w.log2 + (c.log2+1)
    omega
  · have q := Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n:=h)) (by decide : 0<4)
    rw [show 4=2^2 by decide,←Nat.pow_add] at q
    have z := (Nat.log2_lt u).mpr (Nat.lt_of_le_of_lt b q)
    change w.log2 ≤ h.log2+2;omega
end Oxford
#print axioms Oxford.jumpGap
#print axioms Oxford.bitsBound
