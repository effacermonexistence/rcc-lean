import Examples
open Link
example : emit 4 7 (lastFrame 0) .commit=none := by decide
example : emit 4 8 (lastFrame 0) .commit=some m := by decide
example : emit 4 1 (step 4 8 0 old (.offer ⟨1,1,0,0⟩)) .commit=some m := by decide
example : emit 4 4 (step 4 8 3 protectedRestart (.offer m)) .commit=some m := by decide
example : emit 4 4 (step 4 8 3 erasedRestart (.offer m)) .commit=none := by decide
example : unitReplica+unitReplica≤1 := by decide
example : emit 0 6 (lastFrame 0) .commit=some m := by decide
example : emit 4 4 (step 4 8 3 (lastFrame 0) .halt) .commit=some m := by decide
example : emit 4 4 (step 4 8 3 (lastFrame 0) .disconnect) .commit=some m := by decide
example : emit 4 4 (step 4 8 3 (lastFrame 0) .reboot) .commit=some m := by decide
example : emit 4 4 (step 4 8 3 (lastFrame 0) .arm) .commit=some m := by decide
example : emit 4 5 (step 4 8 4 (lastFrame 0) .commit) .commit=some m := by decide
example : HandoffTest.absolute 0 8 90 92=true := by decide
example : HandoffTest.sliding 8 90 92=false := by decide
example : emit 4 6 (lastFrame 0) .commit=none := by decide
example : Fixture.model.fx 2=[] := by decide +kernel
example : Fixture.model.fx 12≠[] := by decide +kernel
