import TwinLab
open VirtualRail TwinLab

def writeRow (f : IO.FS.Handle) (xs : List Nat) :=
  f.putStrLn (String.intercalate "," (xs.map toString))
def scan (f : IO.FS.Handle) (line : String) : IO Unit := do
  let ns := (line.trim.splitOn ",").filterMap String.toNat?
  match ns with
  | [v,q,d,a,b,s,r,o,e,x,z,k,t,y,u] =>
    let c : Case := ⟨decide (q=1),d,a,b,s,r⟩
    let l : Log := ⟨o,e,x,z,k,t,y,u⟩
    writeRow f [v,q,d,a,b,s,r,(accepts c l).toNat,(monitorOK c l).toNat,
      (obeys c l).toNat,effectCount l,effectCount (expected c)]
  | _ => throw (IO.userError "malformed trial")

def main : IO Unit := do
  IO.FS.withFile "verdicts.csv" .write fun f => do
    IO.FS.withFile "trials.csv" .read fun file => do
      repeat
        let line ← file.getLine
        if line.isEmpty then break
        scan f line
  IO.FS.withFile "horizons.csv" .write fun f => do
    for h in [:17] do
      for d in [:18] do
        for v in [false,true] do
          let x := DecisionSignal.showAfter d v
          let n := h+1
          writeRow f [h,d,v.toNat,
            (SandboxBridge.timeout h n (Horizon.view x n)).toNat,
            (SandboxBridge.certified n (Horizon.view x n)).toNat,
            (SandboxBridge.certified (d+1) (Horizon.view x (d+1))).toNat]
