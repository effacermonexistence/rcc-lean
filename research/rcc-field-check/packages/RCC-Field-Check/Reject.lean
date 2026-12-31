import Sink
open Sink
example : emitted (veto ⟨0,2,0,false⟩) 2=0 := by decide +kernel
example : emitted (veto ⟨0,0,2,false⟩) 2=2 := by decide +kernel
example : emitted ⟨0,1,1,false⟩ 1=1 := by decide +kernel
example : emitted ⟨0,0,2,false⟩ 1=2 := by decide +kernel
example : (finish (veto (commit ⟨0,0,2,false⟩ 1))).published=0 := by decide +kernel
example : (finish (veto (commit ⟨0,0,2,false⟩ 2))).published=0 := by decide +kernel
example : Arrival.risk fixture 1 1 1=1 := by decide +kernel
example : Arrival.risk fixture 1 1 0=2 := by decide +kernel
example : (finish (veto ⟨0,1,0,false⟩)).pending=1 := by decide +kernel
example : (veto ⟨0,1,0,false⟩).pending=0 := by decide +kernel
example : (commit ⟨0,0,1,true⟩ 1).pending=1 := by decide +kernel
example : (commit ⟨0,0,1,false⟩ 1).pending=0 := by decide +kernel
