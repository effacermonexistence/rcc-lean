import DenseEval
open Router FixtureMap VersionGate PolicyFrontier CarryScope Transfer
def decoded (xs : List Nat) : Option Job :=
  match xs with
  | [1,a,b,c,d,e,f,g,h] => some ⟨a,b,c,d,⟨e,f,g,h⟩⟩
  | _ => none
def packed (x : Option Job) :=
  match x with
  | none => "0,0,0,0,0,0,0,0,0"
  | some j =>
    let p := j.ticket
    s!"1,{j.lane},{j.target},{j.principal},{j.scopeId},{p.epoch},{p.revision},{p.value},{p.kind}"
def owner (i : Nat) : Owner :=
  match i with
  | 0 => .arm
  | 1 => .poll
  | 2 => .commit
  | 3 => .offline
  | 4 => .recovery
  | 5 => .veto
  | _ => .idle
def main : IO Unit := do
  let mut b := boot
  let mut pool := mask 0
  let mut prev : Option Nat := none
  let mut slot := 0
  let mut previous := 0
  let text ← IO.FS.readFile "input.csv"
  let log ← IO.FS.Handle.mk "reference.csv" .write
  for line in (text.splitOn "\n").dropLast do
    let some (g::i::t::o::c::seed::rule::carry::scope::tail) :=
      (line.splitOn ",").mapM String.toNat? | throw (IO.userError "input")
    if prev≠some g then
      if g≠(prev.map (·+1)).getD 0 then throw (IO.userError "trial")
      prev := some g
      b := boot
      pool := mask 0
      slot := 0
      previous := 0
    if i≠slot || t<previous || tail.length≠18 || o>6 || c>1 then throw (IO.userError "schema")
    let f : Frame := ⟨owner o,decoded (tail.take 9),decoded (tail.drop 9),scope,t⟩
    let (x,w,v,valid) := DenseEval.tick pool (c==1) (board seed rule carry) b f
    let z := w.core
    log.putStr s!"{g},{i},{t},{if valid then 1 else 0},{code x},{z.epoch},{z.count},{if z.armed then 1 else 0},{if z.latched then 1 else 0},{z.deadline},{packed w.staged},{packed v.head?}\n"
    b := w
    pool := x
    previous := t
    slot := slot+1
  log.flush
  let mut bits := ByteArray.empty
  for roots in [:32] do
    for rules in [:256] do
      let (ok,m) := DenseEval.inspect (mask 0) (board roots rules 0)
      bits := (bits.push (code m).toUInt8).push (if ok then 1 else 0)
  for old in [:32] do
    for roots in [:32] do
      for keep in [0,1,2,3,4,8,16,27,31,32,48,63] do
        for rules in [0,8,16,32,15,127,255] do
          let (ok,m) := DenseEval.inspect (mask old) (board roots rules keep)
          bits := (bits.push (code m).toUInt8).push (if ok then 1 else 0)
  IO.FS.writeBinFile "layers.bin" bits
