import Working
open Anchor Ingredients Extension Admission NovelSurface
namespace Grid
def vector {n} (v : Nat) : Sites n := fun i => v.testBit i.val
def encode {n} (v : Sites n) : Nat :=
  (List.finRange n).foldl (fun u i => if v i then u+2^i.val else u) 0
def footprint (variant : Nat) : Extension.Map 5 3 := fun i =>
  vector (if i.val=4 then variant else [1,2,2,4][i.val]?.getD 0)
def rules (m : Nat) : Book 5 :=
  let rs : List (Rule 5) :=
    [⟨[0],1⟩,⟨[1],2⟩,⟨[2],4⟩,⟨[1,2],3⟩,⟨[3],1⟩,⟨[2,4],0⟩,⟨[],4⟩,⟨[0,3],2⟩]
  (rs.zipIdx.filter fun g => m.testBit g.2).map Prod.fst

-- Separate sweep, variable numbers of local nodes including a fresh terminal.
def chain (k : Nat) : Book (k+2) :=
  (List.finRange (k+1)).map (fun i =>
    ⟨[⟨i.val,by omega⟩],⟨i.val+1,by omega⟩⟩)
def proj (k : Nat) : Extension.Map (k+2) 3 := fun i =>
  vector (if i.val=0 then 1 else 2)
def added (k : Nat) : Labels (k+2) 2 := fun i j => decide (i.val=k+1 ∧ j=1)

end Grid
def main : IO Unit := do
  let mut a := ByteArray.empty
  for variant in [:8] do
    let shape := Grid.footprint variant
    for m in [:256] do
      let rs := Grid.rules m
      let cs := verify shape base.base rs
      a := a.push (if cs then 1 else 0)
      for labels in [known,newLabel] do
        a := a.push (if accept base shape rs seed labels then 1 else 0)
      for x in [:32] do
        let s : Sites 5 := Grid.vector x
        let reach := DenseEval.table rs s 5
        let got := project shape (DenseEval.view reach)
        let cmp := DenseEval.table base.base (project shape s) 3
        a := a.push (Grid.encode got).toUInt8
        a := a.push (Grid.encode (DenseEval.view cmp)).toUInt8
  IO.FS.writeBinFile "mapping.bin" a
  let mut b := ByteArray.empty
  for budget in [:6] do
    for expiry in [:5] do
      for immediate in [:5] do
        for u in [:5] do
          for v in [:5] do
            for du in [:6] do
              for dv in [:6] do
                let ok := Fanout.share ⟨budget,expiry⟩ immediate [⟨u,du⟩,⟨v,dv⟩]
                b := b.push (if ok then 1 else 0)
  IO.FS.writeBinFile "split.bin" b
  let mut c := ByteArray.empty
  for k in [:32] do
    let s : Sites (k+2) := Grid.vector 1
    let rs := Grid.chain k
    let path := DenseEval.table rs s (k+2)
    let yes := accept base (Grid.proj k) rs s (fun _ _ => false)
    let no := accept base (Grid.proj k) rs s (Grid.added k)
    c := ((c.push (if yes then 1 else 0)).push (if no then 1 else 0)).push
       (if path[k+1] then 1 else 0)
  IO.FS.writeBinFile "growing.bin" c
