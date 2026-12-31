import ExactRig
open ShiftRig
example : flow strong switch 2 2 1=false := by decide
example : flow strong switch 2 2 2=true := by decide
example : approve strong 2 2 2 0=true := by decide
example : approve strong 2 2 3 1=true := by decide
example : approve strong 2 2 4 1=false := by decide
example : approve (policy 30) 2 2 7 0=true := by decide
example : approve (policy 29) 2 2 7 0=true := by decide
example : approve (policy 27) 2 2 7 0=true := by decide
example : approve (policy 23) 2 2 7 0=true := by decide
example : approve (policy 15) 2 2 7 0=true := by decide
example : flow (policy 29) bounce 2 2 4=false := by decide
example : flow strong bounce 2 2 4=true := by decide
example : flow strong (fun _ => frozen) 2 2 6=false := by decide
example : WindowCut.carry (fun _ => 2) 2 2 < 2 * 1 := by decide
example : WindowCut.carry (fun _ => 2) 3 2 ≥ 3 * 1 := by decide
example : flow (policy 20) (fun t => decode (if t=0 then 9 else 31)) 1 1 1=false := by decide
