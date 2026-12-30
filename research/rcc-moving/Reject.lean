import Moving
open Moving
example (b : Nat) : controls true b := noBudget b
example : ¬ controls false 1 := flipWorks
