import LimitLab
open VersionRead UniformWindow BlindFleet

def row (f : IO.FS.Handle) (xs : List Nat) :=
  f.putStrLn (String.intercalate "," (xs.map toString))
def modeAt (n : Nat) : Mode :=
  let c : ReadCut.Budget := ⟨n%2,(n/2)%2,(n/4)%2,(n/8)%2,(n/16)%2⟩
  let g := 1+(n/32)%4
  let j := if g=3 ∨ g=4 then 1 else 0
  ⟨c,g,j,(n/5)%2,(n/3)%3⟩
def rosterAt (i : Nat) :=
  match i with
  | 0 => [narrow,broad]
  | 1 => [late,noisy]
  | 2 => [late,distinctLevel]
  | 3 => [late,slow]
  | _ => [SegmentRule.refresh]
def parseRaw (l k : Nat) : Meter.Raw :=
  (List.range l).map fun i =>
    let d := (k/(5^i))%5
    if d=4 then none else some d
def asNat : Option Bool → Nat
  | none => 2
  | some false => 0
  | some true => 1

def main : IO Unit := do
  IO.FS.withFile "pairs.csv" .write fun f => do
    for u in [:128] do
      for v in [:128] do
        let i := modeAt u
        let j := modeAt v
        row f [u,v,(decide (i.drift+j.drift<i.gain)).toNat,depth i j,
          price i j,(accepts [i,j] 6).toNat]
  IO.FS.withFile "read.csv" .write fun f => do
    for u in [:5] do
      for n in [:6] do
        for k in [:(5^n)] do
          row f [u,n,k,asNat (decideAt (rosterAt u) 0 (parseRaw n k))]
  IO.FS.withFile "cycles.csv" .write fun f => do
    for h in [1:41] do
      let g := LongCycle.cycles h
      let ix := (List.range (ScopeCut.bound g)).find? fun k =>
        let i := g.mode (LongCycle.left h k)
        let j := g.mode (LongCycle.right h k)
        pass i j 1
      row f [h,g.count,ScopeCut.bound g,ix.getD (ScopeCut.bound g)+1]
