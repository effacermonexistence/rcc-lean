import Witness
open Anchor Handoff

def bitsN (n x : Nat) : Sites n := fun i => x.testBit i.val
def graph (n x : Nat) : Edges n := fun i j => x.testBit (i.val*n+j.val)
def directed (x : Nat) : Edges 3 := fun i j =>
  if i=j then false else x.testBit (2*i.val+(if j.val<i.val then j.val else j.val-1))

def main : IO Unit := do
  let mut data := ByteArray.empty
  for e in [:512] do
    for r in [:8] do
      for s in [:8] do
        let l : Layout 3 := ⟨bitsN 3 s,bitsN 3 r,graph 3 e⟩
        let q := red l
        let code := (q 0).toNat+2*(q 1).toNat+4*(q 2).toNat+8*(viable l).toNat
        data := data.push code.toUInt8
  IO.FS.writeBinFile "maps.bin" data
  let mut changes := ByteArray.empty
  for e in [:64] do
    for f in [:64] do
      let a := directed e
      let b := directed f
      let lib : Drift.Library 3 := ⟨bitsN 3 1,bitsN 3 4,a,[b]⟩
      let fixed := viable (Drift.version lib a) && viable (Drift.version lib b)
      let moving := viable (Drift.worst lib)
      changes := changes.push (fixed.toNat+2*moving.toNat).toUInt8
  IO.FS.writeBinFile "switch.bin" changes
  let mut edits := ByteArray.empty
  for m in [:16] do
    for s in [:4] do
      for r in [:4] do
        for a in [:4] do
          for b in [:4] do
            let l : Layout 2 := ⟨bitsN 2 s,bitsN 2 r,graph 2 0⟩
            let y := clearance l (bitsN 2 a) (bitsN 2 b) (graph 2 m)
            edits := edits.push y.toNat.toUInt8
  IO.FS.writeBinFile "handoff.bin" edits
