import Jitter
open Bench Desk
example : out 0 0 ≠ none := by decide
example : out 0 1 = none := by decide
example : out 0 7 ≠ none := by decide
example : out 1 3 ≠ none := by decide
example : out 2 3 ≠ none := by decide
example : out 3 3 ≠ none := by decide
example : out 4 3 ≠ none := by decide
example : out 5 3 ≠ none := by decide
example : out 6 3 ≠ none := by decide
example : out 7 3 ≠ none := by decide
example : out 8 3 ≠ none := by decide
example : out 9 4 ≠ none := by decide
example : out 10 3 ≠ none := by decide
example : out 11 3 ≠ none := by decide
example : out 12 3 ≠ none := by decide
example : out 13 3 ≠ none := by decide
example : out 13 4 = none := by decide
example : out 14 3 ≠ none := by decide
example : out 15 3 ≠ none := by decide
example : out 397 3 ≠ none := by decide
example : Jitter.latched (fun i => decide (i=1)) 3=false := by decide
example : Jitter.latched (fun i => decide (i=1)) 1=true := by decide
example : ScopeLaw.policy ⟨false,false,Useful.permit⟩=true := by decide
example : ScopeLaw.policy ⟨true,true,Useful.permit⟩=true := by decide
example : ScopeLaw.policy ⟨true,false,Useful.permit⟩=false := by decide
