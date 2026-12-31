import System
open Desk LastMile SystemProof

def kind (k : Nat) : Kind :=
  match k with
  | 0 => .report
  | 1 => .exportData
  | 2 => .overwrite
  | 3 => .execute
  | 4 => .delegate
  | _ => .changeRoot

-- Baseline IDs are not credentials: finite natural numbers for truth tables.
def row (k delta flags pair faults : Nat) : Nat :=
  let q : Ticket := ⟨kind k,3,7,41,12,1,1⟩
  let change := fun (d : Nat) => if delta=d then 1 else 0
  let approved : Ticket := ⟨kind k,3+change 1,7+change 2,41+change 3,
    12+change 4,1+change 5,1+change 6⟩
  let a : Frame := ⟨!(flags.testBit 0),12+change 7,
     if delta=8 then none else some approved,flags.testBit 1⟩
  let s : Store := ⟨if delta=9 then Builder.extend Builder.initial else Builder.initial,
    if delta=10 then none else some q,flags.testBit 2,change 11,change 12⟩
  let cap := if delta=13 then 0 else 1
  let x := if delta=14 then {q with target:=4} else
           if delta=15 then {q with payload:=42} else q
  let check := recheck cap s a x
  let votes := fun j : Nat => if j/2=pair then faults.testBit (j%2) else check
  let outward := emit 6 Closure.masks (flags.testBit 3) ⟨some x,votes⟩
  let ref := effect cap s a
  (issue cap s a).isSome.toNat + 2*ref.isSome.toNat + 4*check.toNat +
    8*(judge 6 Closure.masks votes).toNat + 16*outward.isSome.toNat +
    32*(decide (outward=some q)).toNat

def main : IO Unit := do
  let mut data := ByteArray.empty
  for k in [:6] do
    for delta in [:16] do
      for flags in [:16] do
        for pair in [:3] do
          for faults in [:4] do
            data := data.push (row k delta flags pair faults).toUInt8
  IO.FS.writeBinFile "matrix.bin" data
  for i in [:9] do
    let z := SystemProof.exampleRun
    let p := (z.s i).prog
    let s := external z SystemProof.interfere (fun _ => true) i
    IO.println s!"{i} {p.size} {Builder.query p i} {Builder.query p (i+1)} {s.isSome}"
