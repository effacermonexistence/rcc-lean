import ExactRig
open ShiftRig

-- Byte record false/true flags are 0/1. The grid includes transient
-- and unreachable states to expose mismatches beyond a reference history.
def main : IO Unit := do
  let mut table := ByteArray.empty
  for mask in [:32] do
    let p := policy mask
    for src in [:32] do
      let s : State := ⟨src%4,src/4%4,src.testBit 4⟩
      for msg in [:72] do
        let u := decode msg
        let j := step p s u
        let y := j.a+4*j.b+(if j.away then 16 else 0)
        let mut bits := 0
        for a in [1,2,3] do
          for b in [1,2,3] do
            bits := bits*2+if conducts p j u a b then 1 else 0
        table := (((table.push y.toUInt8).push (if blackout u then 1 else 0)).push
          (bits/256).toUInt8).push bits.toUInt8
  IO.FS.writeBinFile "transition.bin" table
  let mut rows := ByteArray.empty
  for n in [1,2,3,4] do
    for k in [:n+1] do
      for a in [1,2,3] do
        for b in [1,2,3] do
          for c in [1,2,3] do
            for d in [1,2,3] do
              let l := fun i => [a,b,c,d][i]?.getD 0
              if [a,b,c,d].drop n |>.all (· == 1) then
                for r in [1,2,3,4,5,6,7,8,9] do
                  let limit := WindowCut.carry l r n
                  rows := rows.push (if limit<r*k then 1 else 0)
                  for t in [:r] do
                    let mut bitmap := 0
                    for i in [:n] do
                      bitmap := bitmap*2+WindowCut.rotate l r t i
                    rows := rows.push bitmap.toUInt8
  IO.FS.writeBinFile "contracts.bin" rows
  let mut rulings := ByteArray.empty
  for mask in [:32] do
    for a in [1,2,3] do
      for b in [1,2,3] do
        for q in [:3] do
          for d in [1,2,3,4,5,6,7] do
            if q≤d then
              rulings := rulings.push (if approve (policy mask) a b d q then 1 else 0)
  IO.FS.writeBinFile "rulings.bin" rulings
