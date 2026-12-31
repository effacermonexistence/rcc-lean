import FaultJoin
namespace ParameterBox
open Geometric EnergyGate

-- No common rational denominator, no independence, no averaging.
def contained (g u : Law) :=
  g.first ≤ u.first ∧ g.p*u.q ≤ u.p*g.q

theorem compare (g u : Law) (d h : Nat) (within : contained g u)
    (ok : below u d h) : below g d h := by
  have eq := Nat.pow_le_pow_left within.2 d
  rw [Nat.mul_pow,Nat.mul_pow] at eq
  have a := Nat.mul_le_mul within.1 eq
  have b := Nat.mul_lt_mul_of_pos_right ((cutoff ..).mp ok)
    (show 0<g.q^d from Nat.pow_pos g.scale)
  apply (cutoff ..).mpr
  apply Nat.lt_of_mul_lt_mul_right (a:=u.q^d)
  calc
    g.first*g.p^d*u.q^d ≤ u.first*u.p^d*g.q^d := by
      simpa only [Nat.mul_assoc] using a
    _ < h*u.q^d*g.q^d := b
    _ = h*g.q^d*u.q^d := Nat.mul_right_comm .. 

-- Transfer to smaller isolation/flight bounds and lower stored energy.
theorem harder (g u : Law) (c l C L d h : Nat)
    (within : contained g u) (bc : c≤C) (bl : l≤L)
    (ok : tailSafe u C d L h) : tailSafe g c d l h := by
  have old := (cutoff ..).mpr ((condition ..).mp ok)
  have new := compare g u (d-C-L) h within old
  exact (condition ..).mpr ((cutoff ..).mp (staysBelow g (d-C-L) h (d-c-l) new (by omega)))

theorem rectangle (u : Law) (C L d h : Nat) :
    (∀ g : Law, contained g u → ∀ c l, c≤C → l≤L → tailSafe g c d l h) ↔
    tailSafe u C d L h := by
  constructor
  · intro h;exact h u ⟨Nat.le_refl _,Nat.le_refl _⟩ C L (Nat.le_refl _) (Nat.le_refl _)
  intro ok g z c l a b
  exact harder g u c l C L d h z a b ok

-- Illustrative joint corner: 1200 ohm, 1200 microfarad, 4200 mV.
-- This parameter conversion is derived in the paper, not an ODE proof.
def corner : Law := ⟨10584,279936,321641,by decide,by decide⟩
theorem boxIff (d : Nat) :
    (∀ g : Law, contained g corner → ∀ c l, c≤3 → l≤2 → tailSafe g c d l 100) ↔
    39≤d := by
  rw [rectangle,condition,← cutoff]
  have no : ¬below corner 33 100 := by rw [cutoff];decide +kernel
  have yes : below corner 34 100 := by rw [cutoff];decide +kernel
  constructor
  · intro ok
    by_cases low : d<39
    · exact (no (staysBelow corner (d-3-2) 100 33 ok (by omega))).elim
    omega
  intro late;exact staysBelow corner 34 100 (d-3-2) yes (by omega)

theorem boardIff (s : Pair.Layout) (d : Nat) (ok : 5≤d) :
    (∀ g : Law, contained g corner → routed (Pair.model s) 3 2 d g 100) ↔
    Trip.covered (Pair.model s) 3 ∧ 39≤d := by
  constructor
  · intro h
    have p := h corner ⟨Nat.le_refl _,Nat.le_refl _⟩
    exact ⟨((combined _ _ _ _ _ _ ok).mp p).1,(boxIff d).mp
      ((rectangle corner 3 2 d 100).mpr p.2.2)⟩
  rintro ⟨cut,late⟩ g v
  exact (combined _ _ _ _ _ _ ok).mpr ⟨cut,(condition ..).mp
    ((boxIff d).mpr late g v 3 2 (Nat.le_refl _) (Nat.le_refl _))⟩

theorem witness :
    tailSafe exampleStore 3 27 2 100 ∧ ¬tailSafe corner 3 27 2 100 := by
  refine ⟨sufficient,?_⟩
  rw [condition];decide +kernel

-- If the worst corner is excluded, its deadline need not be necessary.
theorem strictSubset :
    contained exampleStore corner ∧
    27<39 ∧ tailSafe exampleStore 3 27 2 100 := by
  exact ⟨by unfold contained;decide +kernel,by decide,sufficient⟩
end ParameterBox
