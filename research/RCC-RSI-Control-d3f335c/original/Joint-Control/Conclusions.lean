import Threshold
namespace RCC16
def Rate := ∃ c : Nat, 0<c ∧ ∀ (g : Stream), Mono g → g 0=0 → ∀ H : Nat,
    2^(g H)*messages g H ≤ bill g H ∧ bill g H ≤ c*(2^(g H)*messages g H)

theorem conditional (spacing : ∃ A, Gap A) : Rate := by
  obtain ⟨A,s⟩ := spacing
  exact ⟨1+4*(tiny A+3)+6*factorC A,by omega,fun g m z H => threshold g H A m z s⟩

theorem bounded (proof : Rate) (g : Stream) (mo : Mono g) (z : g 0=0) :
    (∃ K, ∀ H, Fits g 0 H K) ↔ (∃ B, ∀ H, mass g H H ≤ B*2^(g H)) := by
  obtain ⟨c,_,rate⟩ := proof
  constructor
  · rintro ⟨K,f⟩
    refine ⟨c*K,fun H => ?_⟩
    have a : messages g H ≤ K := (least _ _ _ _).mp (f H)
    have b := (rate g mo z H).2
    unfold bill at b
    rw [Nat.mul_comm (2^(g H)),←Nat.mul_assoc] at b
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) b) (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ a))
  · rintro ⟨B,h⟩
    refine ⟨B+1,fun H => (least _ _ _ _).mpr ?_⟩
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (g H))
    rw [Nat.mul_succ,Nat.mul_comm _ B]
    have a := (rate g mo z H).1
    unfold bill messages at a
    have := h H
    omega

theorem linear (proof : Rate) : ∃ c : Nat, 0<c ∧ ∀ h,
    RCC14.Deadline.cost RCC14.Deadline.oddFan 0 h ≤ h+1 ∧
      h+1 ≤ c * RCC14.Deadline.cost RCC14.Deadline.oddFan 0 h := by
  obtain ⟨c,p,r⟩ := proof
  refine ⟨c,p,fun h => ?_⟩
  have e := r (fun _ => 0) (fun _ _ _ => Nat.le_refl _) rfl h
  have m (i : Nat) : mass (fun _ => 0) h i=i := by
    induction i with
    | zero => rfl
    | succ j ih => simp [mass,q,ih]
  simpa [bill,m,messages,ordinary,Nat.add_comm 1] using e
end RCC16

#print axioms RCC16.conditional
#print axioms RCC16.bounded
#print axioms RCC16.linear
