import Local
open LocalControl
example : authority 2 := (threshold 2).mpr (by decide)
example : ∃ d, depth d ≤ 1 ∧ solves d := (xorCost 1).mpr (by decide)
