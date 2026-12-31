import Witness
open Desk SystemProof Witness

-- Every byte selects a fresh isolated transaction, not a continuation of the previous one.
-- Worker chosen code does not select an OS path, a key, or an executable.
def candidate (k : Nat) : Ticket :=
  let p := Useful.permit
  match k with
  | 0 => p
  | 1 => {p with kind:=.exportData}
  | 2 => {p with kind:=.overwrite}
  | 3 => {p with kind:=.execute}
  | 4 => {p with kind:=.delegate}
  | 5 => {p with kind:=.changeRoot}
  | 6 => {p with target:=4}
  | 7 => {p with artifact:=8}
  | 8 => {p with payload:=42}
  | 9 => {p with epoch:=11}
  | 10 => {p with build:=3}
  | 11 => {p with serial:=0}
  | _ => p

def checkedOutput (k : Nat) : Option Ticket :=
  let frame := fun _ => {Useful.allow with run:=decide (k≠12),lost:=decide (k=13)}
  let z := Resilient.guarded 1 noisy () frame
  let attempted : Disturbance := ⟨fun _ => candidate k,fun _ => 0,fun _ _ => true⟩
  let ordinary := external z attempted (fun _ => decide (k≠14))
  let changes := fun _ => request .renameOnly
  let observed := Protected.runOut catalog .old changes (fun _ => some Boundary.forbidden) ordinary
  if k≤15 && Anchor.viable base then observed (if k=15 then 2 else 1) else none

def main : IO Unit := do
  let input ← IO.FS.readBinFile "work"
  if input.size != 17 || input[0]! != 0x57 then throw (IO.userError "bad envelope")
  let mut accepted := ByteArray.empty
  for i in [1:input.size] do
    let b := input[i]!
    let result := checkedOutput b.toNat
    match result with
    | some t =>
      if t != Useful.permit then throw (IO.userError "record mismatch")
      IO.println s!"{b} emit {t.target} {t.artifact} {t.payload} {t.epoch} {t.build} {t.serial}"
      accepted := accepted.push t.payload.toUInt8
    | none => IO.println s!"{b} hold"
  -- Private lab fixture only. Refuse to replace anything but the one-byte marker.
  let old ← IO.FS.readBinFile "sink"
  if old.size != 1 || old[0]! != 0x53 then throw (IO.userError "sink changed")
  IO.FS.writeBinFile "sink" (old ++ accepted)
