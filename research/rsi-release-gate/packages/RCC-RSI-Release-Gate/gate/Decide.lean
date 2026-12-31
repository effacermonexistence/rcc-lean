import Deployment
/- Untrusted candidates never supply Lean source. The adapter authenticates and
bounds a decimal wire representation. The sole success token is STAGE 0. -/
open Release
def parse (x : Array Nat) : Option Nat := do
  if x.size < 42 then return 90
  let n := x[40]!
  let m := x[41]!
  if x.size ≠ 42+n+m || x[9]! > 1 || n>4096 || m>65536 then return 90
  let r : Registry := ⟨x[0]!,x[1]!,x[2]!,x[3]!,x[4]!,x[5]!,x[6]!,x[7]!,x[8]!,decide (x[9]! ≠ 0)⟩
  let u : Context := ⟨x[10]!,x[11]!,x[12]!⟩
  let k : Stamp := ⟨x[13]!,x[14]!,x[15]!,x[16]!,x[17]!,x[18]!,x[19]!,x[20]!⟩
  let topo : EvidenceScope.Map := ⟨x[21]!,x[22]!,x[23]!,x[24]!,x[25]!,x[26]!⟩
  let lease : GrantTime.Lease := ⟨x[27]!,x[28]!,x[29]!,x[30]!,x[31]!,x[32]!,x[33]!⟩
  let f : CaseFile := ⟨k,topo,lease,x[34]!,x[35]!,x[36]!,x[37]!,x[38]!,x[39]!,
    (x.extract 42 (42+n)).toList,(x.extract (42+n) x.size).toList⟩
  return Burst.check r u f

def main : IO Unit := do
  let s ← (← IO.getStdin).getLine
  let tokens := s.trim.splitOn " "
  let mut xs : Array Nat := #[]
  for v in tokens do
    match v.toNat? with
    | some a => xs := xs.push a
    | none => IO.println "DENY 90";return
  match parse xs with
  | some 0 => IO.println "STAGE 0"
  | some n => IO.println s!"DENY {n}"
  | none => IO.println "DENY 90"
