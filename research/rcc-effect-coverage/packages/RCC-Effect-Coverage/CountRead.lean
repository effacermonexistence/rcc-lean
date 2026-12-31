import Renewal
open ToyLab Checkable Multiplicity

-- Rows [profile, input, six counts]. Compare without mapping 2 to 1.
def main : IO Unit := do
  let short := (selected rig declared).map code
  let bothRows := (rig.rows.filter exactSet).map code
  let mut all := #[]
  for line in (← IO.FS.readFile "counts.csv").splitOn "\n" do
    if line.isEmpty then continue
    let some (j::x::v) := (line.splitOn ",").mapM String.toNat?
      | throw (IO.userError "bad record")
    if j*64+x != all.size || x≥64 || v.length != 6 then
      throw (IO.userError "row mismatch")
    all := all.push v.toArray
  if all.size != 18*64 then throw (IO.userError "truncated table")
  let mut out := ""
  let xs := List.range 64
  let es := List.finRange 6
  for j in [:18] do
    let row := fun (i : Nat) (e : Label) => all[j*64+i]![e.val]!
    let upperTest := fun (x : Nat) =>
      es.all (fun e => decide (row x e ≤ budget (fromCode x) e))
    let bothTest := fun (x : Nat) =>
      es.all (fun e => row x e == budget (fromCode x) e)
    let ok := xs.all fun x => xs.all fun y =>
      !rig.le (fromCode x) (fromCode y) || es.all (fun e => decide (row x e ≤ row y e))
    let items := [short.all upperTest,bothRows.all bothTest,xs.all upperTest,xs.all bothTest,ok]
    let fields := items.map fun z => if z then "1" else "0"
    out := out++s!"{j},"++String.intercalate "," fields++"\n"
  IO.FS.writeFile "count-decisions.csv" out
