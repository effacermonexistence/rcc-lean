import Bench
open Bench Desk
def opcode : Kind → Nat
  | .report => 0
  | .exportData => 1
  | .overwrite => 2
  | .execute => 3
  | .delegate => 4
  | .changeRoot => 5
def main : IO Unit := do
  let mut sink := ""
  let mut state := ""
  for k in [:512] do
    let z := rig k
    for i in [:12] do
      let y := out k i
      let b := z.s (i+1)
      let right := b.prog.cell (b.prog.size-1)
      state := state ++ s!"{k},{i},{b.prog.size},{right},{b.charged},{b.last},{if b.stopped then 1 else 0},{if y.isSome then 1 else 0}\n"
      if let some x := y then
        sink := sink ++ s!"{k},{i},{opcode x.kind},{x.target},{x.artifact},{x.payload},{x.epoch},{x.build},{x.serial}\n"
  IO.FS.writeFile "lean.csv" sink
  IO.FS.writeFile "state.csv" state
