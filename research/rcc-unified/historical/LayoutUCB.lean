import Trade
import UCB
namespace LayoutUCB
open UCB SplitExample
variable {D : Type} (F : Family D)
variable (fee : D → Nat → Nat → Nat → Nat)
-- Layout is an independent feasibility condition for this extension only.
def buys (b : Nat) := ∃ d, F.allowed d ∧ wins (F.game d) ∧
  ∃ n m k, fits n m k ∧ F.price d + fee d n m k ≤ b
theorem layout
 (mono : ∀ d a b c n m k,a≤n → b≤m → c≤k → fee d a b c≤fee d n m k) (b : Nat) :
 buys F fee b ↔ ∃ d,F.allowed d ∧ cert (F.game d) ∧
  min (F.price d + fee d 2 1 4) (F.price d + fee d 3 1 2) ≤ b := by
 unfold buys
 apply exists_congr
 intro d
 rw [boundary]
 exact and_congr_right fun _ => and_congr_right fun _ =>
   cheapest (fun n m k => F.price d + fee d n m k)
    (fun a b c n m k u v w => Nat.add_le_add_left (mono d a b c n m k u v w) _) b
#print axioms layout
end LayoutUCB
