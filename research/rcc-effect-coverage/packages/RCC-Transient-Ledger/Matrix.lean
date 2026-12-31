import PairLab
open PairLab Peak
def main : IO Unit := do
  let mut table := ""
  for j in [:625] do
    let a := row j
    let cols := [j,peak a 1 false,peak a 1 true,peak a 2 false,peak a 2 true,
      (universal j 0).toNat,(universal j 1).toNat]
    table := table ++ String.intercalate "," (cols.map toString) ++ "\n"
  IO.FS.writeFile "graphs.csv" table
  let mut signals := ""
  for j in [:7] do
    let count := if j==4 || j==5 then 2 else 32
    for t in [:count] do
      let v := [j,t,(visible j t).toNat,(charge j t).toNat,(retired j t).toNat,
        maxGap j (t+1) 0 0 0]
      signals := signals ++ String.intercalate "," (v.map toString) ++ "\n"
  IO.FS.writeFile "predicted.csv" signals
