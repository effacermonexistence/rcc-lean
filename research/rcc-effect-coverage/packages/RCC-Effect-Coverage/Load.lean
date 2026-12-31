import AliasLab
open ToyLab Checkable
def main : IO Unit := do
  let neg := (selected rig declared).map code
  let exactRows := ((AuditGate.inputs 6).filter exactSet).map code
  let mut results := ""
  for line in (← IO.FS.readFile "capture.csv").splitOn "\n" do
    if line.isEmpty then continue
    let some (idx::xs) := (line.splitOn ",").mapM String.toNat?
      | throw (IO.userError "bad record")
    if xs.length ≠ 64 || idx≥18 || xs.any (· ≥ 64) then
      throw (IO.userError "shape")
    let table := xs.toArray
    let actual : Bits In Label := fun x e => table[code x]!.testBit e.val
    let higher := pass rig declared actual
    let equal := exactRows.all fun i => (List.finRange 6).all fun e =>
        actual (fromCode i) e == declared (fromCode i) e
    let fullOK := rig.rows.all fun x => rig.cols.all fun e => !actual x e || declared x e
    let eqAll := rig.rows.all fun x => rig.cols.all fun e => actual x e == declared x e
    let mono := rig.rows.all fun x => rig.rows.all fun y =>
        !rig.le x y || (rig.cols.all fun e => !actual x e || actual y e)
    if !neg.contains 63 then throw (IO.userError "missing probe")
    let bits := [higher,equal,fullOK,eqAll,mono].map fun b => if b then "1" else "0"
    results := results++s!"{idx},"++String.intercalate "," bits++"\n"
  IO.FS.writeFile "outcomes.csv" results
