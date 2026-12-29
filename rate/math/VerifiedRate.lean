module
public import RateCore
public import Series
public import Numeric
public import Layer6

/- No logarithm hypothesis, no oracle constant, no unchecked tactics. -/
@[expose] public section
namespace RCC16

theorem powerSpacing : ∃ A, Gap A :=
  Math.dyadic Matveev.StatementCheck.two_three

theorem verifiedRate :
    ∃ c : Nat, 0 < c ∧ ∀ g : Stream, Mono g → g 0 = 0 → ∀ H,
      2^(g H)*messages g H ≤ bill g H ∧
      bill g H ≤ c*(2^(g H)*messages g H) :=
  conditional powerSpacing

theorem exactThreshold (g : Stream) (m : Mono g) (z : g 0 = 0) :
    (∃ K, ∀ H, Fits g 0 H K) ↔ (∃ B, ∀ H, mass g H H ≤ B*2^(g H)) :=
  bounded verifiedRate g m z

theorem verifiedLinear :
    ∃ c : Nat, 0<c ∧ ∀ h, RCC14.Deadline.cost RCC14.Deadline.oddFan 0 h ≤ h+1 ∧
      h+1 ≤ c * RCC14.Deadline.cost RCC14.Deadline.oddFan 0 h :=
  linear verifiedRate

theorem realRate :
    ∃ c : ℕ, 0<c ∧ ∀ g : Stream, Mono g → g 0=0 → ∀ H : Nat,
    (messages g H : ℝ) ≤ 1 + ∑ i ∈ Finset.range H, term g i ∧
    1 + ∑ i ∈ Finset.range H, term g i ≤ c * (messages g H : ℝ) :=
  sandwich verifiedRate

theorem infiniteBudget (g : Stream) (m : Mono g) (z : g 0=0) :
    (∃ K, ∀ H, Fits g 0 H K) ↔ Summable (term g) :=
  (exactThreshold g m z).trans (sumIff g m)

end RCC16

#check RCC16.verifiedRate
#check RCC16.exactThreshold
#check RCC16.verifiedLinear
#print axioms Matveev.StatementCheck.two_three
#print axioms RCC16.Math.dyadic
#print axioms RCC16.powerSpacing
#print axioms RCC16.verifiedRate
#print axioms RCC16.exactThreshold
#print axioms RCC16.verifiedLinear

#check RCC16.realRate
#check RCC16.infiniteBudget
#print axioms RCC16.realRate
#print axioms RCC16.infiniteBudget
