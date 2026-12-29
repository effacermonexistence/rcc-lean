import Jumps
import Gap
import Matveev.StatementCheck
namespace Oxford

theorem establishedGap : PowerGap :=
  convertBound Matveev.StatementCheck.two_three

theorem X_linear : ∃ c n : Nat, 0<c ∧ ∀ j, n ≤ j → j ≤ c * X j ∧ X j ≤ 12*j :=
  nairne establishedGap

theorem X_oscillates : ∃ c : Nat, 0<c ∧ ∀ n, ∃ j, n≤j ∧ 2≤j ∧
      (j+1)*j + c*((j+1)*X j) ≤ c*(j*X (j+1)) :=
  jumpGap establishedGap

open RCC14.Deadline
theorem slots_linear : ∃ c n : Nat, 0<c ∧ ∀ h, n≤h →
    h ≤ c*cost oddFan 0 h ∧ cost oddFan 0 h ≤ 4*h :=
  rccLinear establishedGap

theorem bit_cost : ∃ c T : Nat, ∀ h, T≤h →
    h.log2 ≤ (cost oddFan 0 h).log2 + c ∧
    (cost oddFan 0 h).log2 ≤ h.log2+2 :=
  bitsBound establishedGap

theorem exact_linear : ∃ c n : Nat, 0<c ∧ ∀ h, n≤h →
    (∀ u, Fits oddFan 0 h u → h ≤ c*u) ∧ Fits oddFan 0 h (4*h) := by
  obtain ⟨c,n,p,H⟩ := slots_linear
  refine ⟨c,n,p,fun h a => ⟨fun u ok => ?_,(exactBudget _ _ _ _).mpr (H h a).2⟩⟩
  exact Nat.le_trans (H h a).1 (Nat.mul_le_mul_left c ((exactBudget _ _ _ _).mp ok))

end Oxford
#print axioms Matveev.StatementCheck.two_three
#print axioms Oxford.establishedGap
#print axioms Oxford.X_linear
#print axioms Oxford.X_oscillates
#print axioms Oxford.slots_linear
#print axioms Oxford.bit_cost
#print axioms Oxford.exact_linear
