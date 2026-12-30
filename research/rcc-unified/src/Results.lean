import Balance
namespace Reveal.Delay
open Tree

-- Step w is blind. p more steps follow a single symbol with K outcomes.
theorem exampleLate :
    achievable 8 2 3 1 5 6 ∧ ¬achievable 8 2 3 1 5 5 := by
  rw [exactCode _ _ _ _ _ _ (by decide) (by decide),
    exactCode _ _ _ _ _ _ (by decide) (by decide)]
  decide

theorem lateEight : achievable 8 8 3 1 5 2 ∧ ¬achievable 8 8 3 1 5 1 := by
  rw [exactCode _ _ _ _ _ _ (by decide) (by decide),
    exactCode _ _ _ _ _ _ (by decide) (by decide)]
  decide

def pair (a p : Nat) : Tree Nat :=
  slots 2 (.fork (slots p (.tip a)) (slots p (.tip (a+1))))
def four (a p : Nat) : Tree Nat := slots 2 (.fork (pair a p) (pair (a+2) p))
def progressive (p : Nat) : Tree Nat := .tick (.fork (four 0 p) (four 4 p))
theorem pairOcc (a p i) : (pair a p).occ i=if a≤i ∧ i<a+2 then 1 else 0 := by
  rw [pair,liftOcc,occ,liftOcc,liftOcc,occ,occ]
  split <;> split <;> split <;> omega
theorem fourOcc (a p i) : (four a p).occ i=if a≤i ∧ i<a+4 then 1 else 0 := by
  rw [four,liftOcc,occ,pairOcc,pairOcc]
  split <;> split <;> split <;> omega
theorem unique (p) : simple (progressive p) := by
  intro i;rw [progressive,occ,occ,fourOcc,fourOcc];split <;> split <;> omega

theorem spread :
    (∃ p,(progressive 1).protects (fun _ => 3) 1 p) ∧
    ¬(∃ p,(progressive 0).protects (fun _ => 3) 1 p) := by
  rw [physical,optimum (unique 1),physical,optimum (unique 0)]
  decide
end Reveal.Delay
