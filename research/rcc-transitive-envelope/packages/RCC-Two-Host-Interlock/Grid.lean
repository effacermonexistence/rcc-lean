import Partition
open Link
def pack (x : Option Packet) :=
  match x with
  | none => "0,0,0,0,0"
  | some m => s!"1,{m.epoch},{m.revision},{m.value},{m.kind}"

def row (run i t : Nat) (s : State) (v : Option Packet) :=
  s!"{run},{i},{t},{s.epoch},{s.count},{if s.armed then 1 else 0},{if s.latched then 1 else 0},{s.deadline},{pack s.pending},{pack v}\n"

def inputAction (c e r v k : Nat) :=
  match c with
  | 0 => Action.arm
  | 1 => Action.offer ⟨e,r,v,k⟩
  | 2 => Action.commit
  | 3 => Action.disconnect
  | 4 => Action.reboot
  | 5 => Action.halt
  | _ => Action.wait

def main : IO Unit := do
  let text ← IO.FS.readFile "events.csv"
  let stream ← IO.FS.Handle.mk "reference.csv" .write
  let mut s := init
  let mut prev : Option Nat := none
  let mut slot := 0
  let mut clock := 0
  for l in (text.splitOn "\n").dropLast do
    let some [run,i,t,c,e,r,v,k] := (l.splitOn ",").mapM String.toNat?
      | throw (IO.userError "input")
    if prev ≠ some run then
      if run ≠ (prev.map (·+1)).getD 0 then throw (IO.userError "trial")
      prev := some run
      slot := 0
      clock := 0
      s := init
    if c>6 || i≠slot || t<clock then throw (IO.userError "slot")
    let a := inputAction c e r v k
    let out := emit 4 t s a
    s := step 4 8 t s a
    stream.putStr (row run i t s out)
    slot := slot+1
    clock := t
  stream.flush
