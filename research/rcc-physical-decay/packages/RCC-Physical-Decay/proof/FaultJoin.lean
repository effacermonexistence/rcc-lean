import EnergyGate
namespace FaultJoin
open EnergyGate
def layout : Pair.Layout := { Pair.target with a:=2, b:=3 }

theorem full (s : Pair.Layout) (d : Nat) (post : 5≤d) :
    routed (Pair.model s) 3 2 d exampleStore 100 ↔
    (s.backlog=.both ∧ s.delegated=.both ∧ s.a≤3 ∧ s.b≤3 ∧
       s.separateClock=true ∧ (s.separatePower=true ∨ s.lossOff=true)) ∧
      27≤d := by
  rw [combined _ _ _ _ _ _ post,← Trip.deadline,Pair.design,
    ← condition,first]

theorem ok : routed (Pair.model layout) 3 2 27 exampleStore 100 :=
  (full _ _ (by decide)).mpr (by decide +kernel)

theorem lostClock :
    ¬ routed (Pair.model {layout with separateClock:=false}) 3 2 27 exampleStore 100 := by
  rw [full _ _ (by decide)]
  decide

theorem bypass :
    ¬ routed (Pair.model {layout with delegated:=.last}) 3 2 27 exampleStore 100 := by
  rw [full _ _ (by decide)]
  decide

theorem unsafeTime :
    ¬ routed (Pair.model layout) 3 2 26 exampleStore 100 := fun h => earlier h.2.2

-- Effect threshold is independently specified. A second parallel
-- reservoir must be accounted for, even if each passes separately.
theorem sumFail :
    (8000:Nat)*375^22 < 100*458^22 ∧
    ¬ ((8000+8000:Nat)*375^22 < 100*458^22) := by decide +kernel

-- Monotonic certificate reuse: a larger energy bound, larger
-- retention numerator, shorter verified drain, or smaller allowed
-- threshold yields a harder test, with the same denominator.
def test (initial p q wait h : Nat) :=
  decide (initial*p^wait < h*q^wait)

theorem refineBound {a b p k q w h H : Nat}
    (level : a≤b) (ratio : p≤k) (margin : h≤H)
    (safe : test b k q w h=true) : test a p q w H=true := by
  apply decide_eq_true
  have high := of_decide_eq_true safe
  have v := Nat.mul_le_mul level (Nat.pow_le_pow_left ratio w)
  exact Nat.lt_of_le_of_lt v (Nat.lt_of_lt_of_le high (Nat.mul_le_mul_right _ margin))

-- Decimal display is not the decision procedure.
theorem boundaries :
    test 8000 375 458 21 100=false ∧ test 8000 375 458 22 100=true ∧
    test 8000 5 6 24 100=false ∧ test 8000 5 6 25 100=true ∧
    test 100 1 1 20 100=false := by decide +kernel
end FaultJoin
