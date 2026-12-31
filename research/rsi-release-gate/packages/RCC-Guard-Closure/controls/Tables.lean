import Guard
-- Read the interpreter output only as executable evidence, never as a proof.
def dump (w : Nat) : IO Unit := do
  let mut bytes := ByteArray.empty
  for s in [:256] do
    for i in [:256] do
      let y := Guard.word w s i
      bytes := (bytes.push y.toUInt8).push (y/256).toUInt8
  IO.FS.writeBinFile ("lean" ++ toString w ++ ".bin") bytes

def main : IO Unit := do
  dump 4
  dump 5
