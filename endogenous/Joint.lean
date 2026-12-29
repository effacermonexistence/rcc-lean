module
public import Transfer17
public import VerifiedRate

@[expose] public section
namespace RCC17
open RCC16

/- No free gap or rate hypothesis. All choices are made once. -/
theorem jointLaw {W X : Type} (v : W → X) (a : W → Path)
    (m : Nat) (g : Stream) (rich : Full a) (mo : Mono g) (zero : g 0=0) :
    (∃ k, Delivery v a g m k (fun _ => True)) ↔
    (∀ x, ¬Pack (fun w => v w=x) a (m+1)) ∧ Summable (term g) := by
  rw [weightedLaw verifiedRate v a g m rich mo zero,sumIff g mo]

theorem autonomousIff {W X : Type} (v : W → X) (a : W → Path)
    (g : Stream) (rich : Full a) (mo : Mono g) (zero : g 0=0) :
    (∃ k, Delivery v a g 1 k (fun _ => True)) ↔
    (∀ w u, v w=v u → a w=a u) ∧ Summable (term g) := by
  rw [jointLaw v a 1 g rich mo zero,←hintIff,oneHint]

theorem insufficientTotal (k b : Nat) :
    ¬∀ h, ∃ g : Stream, Mono g ∧ g 0=0 ∧ g h ≤ b ∧ messages g h ≤ k :=
  Cost.noFixedSupplement verifiedRate k b

theorem physicalRate :
    ∃ c : ℕ, 0<c ∧ ∀ g : Stream, Mono g → g 0=0 → ∀ H : Nat,
    (messages g H : ℝ) ≤ 1 + ∑ i ∈ Finset.range H, term g i ∧
    1 + ∑ i ∈ Finset.range H, term g i ≤ c * (messages g H : ℝ) := realRate

end RCC17
#check RCC17.jointLaw
#check RCC17.autonomousIff
#check RCC17.insufficientTotal
#print axioms RCC17.jointLaw
#print axioms RCC17.autonomousIff
#print axioms RCC17.insufficientTotal
#print axioms RCC17.physicalRate
