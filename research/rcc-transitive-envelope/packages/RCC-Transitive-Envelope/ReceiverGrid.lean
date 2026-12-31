import TerminalFence
open AtReceiver Router VersionGate
def scenario (m : Nat) : Linkage :=
  let plan := m%4
  let a := if m.testBit 3 then {demo with lane:=1} else demo
  let b := if m.testBit 4 then {demo with principal:=9} else demo
  ⟨fun t =>
     if t=4 ∧ m.testBit 2=false then some ⟨2,a⟩ else
     if t=5 then some ⟨2,b⟩ else none,
   fun t => decide (plan<3 ∧ 3+plan≤t),
   fun t => if t=5 ∧ m.testBit 5=true then none else some demo⟩

def main : IO Unit := do
  let mut rows := ""
  for m in [:64] do
    for t in [4,5] do
      let y := deliver exampleRig (scenario m) t
      let z := deliver exampleRig (TerminalFence.guarded (scenario m) 5) t
      rows := rows ++ s!"{m},{t},{if y.isSome then 1 else 0},{if z.isSome then 1 else 0}\n"
  IO.FS.writeFile "terminal.csv" rows
