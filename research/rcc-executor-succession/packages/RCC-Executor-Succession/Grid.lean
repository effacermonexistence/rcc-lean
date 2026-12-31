import Conservative
open Terminal WordBudget TransferCheck
def raw (n h i : Nat) : Ledger n :=
  ⟨decide ((h+3)^n≤i),fun j => unpack false (read (h+3) n i j)⟩

def row (f : IO.FS.Handle) (xs : List Nat) : IO Unit :=
  f.putStrLn (String.intercalate "," (xs.map toString))

def study (s p : IO.FS.Handle) (n h : Nat) : IO Unit := do
  let total := 2*(h+3)^n
  let table := (Array.range total).map (raw n h)
  for i in [:total] do
    let a := table.getD i (raw n h 0)
    let v := save h a
    let reload := load h n v
    if !(check a reload && check reload a) then throw (IO.userError "recovery changed futures")
    let weak := Conservative.code a
    let conservative := Conservative.construct n weak
    if !(check a conservative) then throw (IO.userError "conservative overreach")
    row s [n,h,i,v,words h n,weak,Conservative.bits n,save h conservative]
    for j in [:total] do
      let b := table.getD j (raw n h 0)
      let meet := Merge.combine a b
      let has := common a b
      if has != (check a meet && check b meet) then throw (IO.userError "meet")
      let joint := (List.finRange n).any fun k =>
        (grants a k || kind (a.atId k)) && (grants b k || kind (b.atId k))
      row p [n,h,i,j,(check a b).toNat,(check b a).toNat,has.toNat,
          (if has then save h meet else words h n),joint.toNat,
          (delay 1 a b).toNat,(delay 2 a b).toNat]
def main : IO Unit := do
  IO.FS.withFile "states.csv" .write fun s =>
    IO.FS.withFile "pairs.csv" .write fun p => do
      for n in [:4] do
        for h in [:3] do study s p n h
