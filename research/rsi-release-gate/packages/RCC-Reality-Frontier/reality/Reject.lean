import Boundary
import Rotation
open Reality Boundary Rotation
example : Safe delayed (fun _ => false) (some 3) := by
  exact (delayedIff (fun _ => false) none).mpr rfl
example : ∃ f, ∀ w, Safe (guard false) f w ∧ Live (guard false) f w := by
  exact informed
example : Safe (gate true) idle (fun _ => false) := by
  exact protection (fun _ => false)
example : inspect 2 none = inspect 2 (some 1) := by
  exact sameTests 2
