import Adjoint
open Residence
example : check model 16 2 = true := by decide +kernel
example : check model 16 3 = false := by decide +kernel
example : check [burst] 1 1 = true := by decide +kernel
example : check [⟨1,0,0,1⟩] 1 1 = false := by decide +kernel
example : check parity 4 2 = true := by decide +kernel
example : checkBlock swap 3 64 = true := by decide +kernel
example : checkBlock swap 2 16 = false := by decide +kernel
example : hold swap 7 (0,1) = (0,128) := by decide +kernel
