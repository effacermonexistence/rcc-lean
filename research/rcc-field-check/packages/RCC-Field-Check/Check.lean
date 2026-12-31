import Sink
open Sink

-- A row is (direct, staged, staged with per-batch allowance 1).
-- Final visibility after draining is computed for BOTH normal controls
-- and for the before- and after-commit veto controls.
def row (n : Nat) (early late : Bool) : List Nat :=
  let before : State := ⟨0,0,n,false⟩
  let cutoff := fun (a : State) => if early then veto a else a
  let readout := fun m =>
    let b := commit (cutoff before) m
    (finish (if late then veto b else b)).published
  let direct : State := ⟨0,n,0,false⟩
  [(finish (cutoff direct)).published, readout 2, readout 1]

def main : IO Unit := do
  let mut results := ""
  for m in [:5] do
    let splitPair := m==0 || m==3
    for t in [:(if splitPair then 2 else 1)] do
      let early := m==2 || (m==3 && t==1)
      let late := m==4
      let vals := [m,t] ++ row (if splitPair then 1 else 2) early late
      results := results ++ String.intercalate "," (vals.map toString) ++ "\n"
  IO.FS.writeFile "expect.csv" results
