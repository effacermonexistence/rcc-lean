import Trip

open Pair

def main : IO Unit := do
  let mut o := ByteArray.empty
  let bits := [false,true]
  let zones : List Tail := [.both,.last,.neither]
  let fs : List Fault := [.good,.jamA,.jamB,.powerA,.powerB,.freezeA,.freezeB]
  let routes : List Route := [.main,.backlog,.delegated]
  for sp in bits do
   for sc in bits do
    for off in bits do
     for b in zones do
      for e in zones do
       for x in [1,2,3] do
        for y in [1,2,3] do
         let s : Layout := ⟨sp,sc,off,b,e,x,y⟩
         for f in fs do
          for p in routes do
           for t in [:5] do
            o := o.push (if blocked s f p t then 0 else 1)
  IO.FS.writeBinFile "paths.bin" o
