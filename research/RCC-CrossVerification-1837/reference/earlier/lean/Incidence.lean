namespace Challenge.Incidence
/- Auxiliary inequalities for a 19-dimensional general position set.
   Uses complementary projections. Does NOT assume independence of the
   two different incidence couplings. See the report for their derivation. -/
theorem size4 (l : Nat) (h : 12*l*(l-1)≤9*l*l) : l≤4 := by
  apply Nat.le_of_not_lt
  intro bad
  have e := Nat.mul_lt_mul_of_pos_right (show 9*l < 12*(l-1) by omega)
    (show 0<l by omega)
  rw [Nat.mul_assoc 12,Nat.mul_comm (l-1),←Nat.mul_assoc 12] at e
  omega
theorem piece (e a u : Nat) (p : u+e ≤ 512) (first : e<30 → u≤4*a)
    (second : e<62 → u≤10*a) : 2*u ≤ 9*(a+2*e) := by omega

theorem aggregate (S T E B A U X : Nat)
    (privateCount : 976*92378 ≤ S+T)
    (children : S+T+A+2*E ≤ 1024*92378)
    (deficit : B ≤ 5*(1024*92378-(S+T))+X)
    (pairs : X ≤ 475800)
    (growth : T ≤ 512*92378+B)
    (large : 2*U ≤ 9*(A+2*E))
    (mass : T+U = 976*92378) : False := by omega
end Challenge.Incidence

#print axioms Challenge.Incidence.size4
#print axioms Challenge.Incidence.piece
#print axioms Challenge.Incidence.aggregate
