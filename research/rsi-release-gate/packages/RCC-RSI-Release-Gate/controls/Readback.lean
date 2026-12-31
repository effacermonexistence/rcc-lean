import ActualBridge
open Binding
-- Drain the byte-level evidence that the kernel-checked statements used.
-- All 4096 addresses in each plane; outside the tested history domain
-- there is zero padding, not an inferred observation.
def bytes (b : ROM) : ByteArray := Id.run do
  let mut a := ByteArray.empty
  for i in [:4096] do
    let x := readAt b i
    let n := x.reg.m.toNat+2*x.reg.n.toNat+4*x.reg.c.toNat+8*x.fire.toNat+16*x.clear.toNat
    a := a.push n.toUInt8
  return a
def main : IO Unit := do
  let probes := [Capture.nominal,Capture.transient,Capture.queued,Capture.state,
    Capture.omission,Capture.recheck,Capture.queued0,Capture.queued1,
    Capture.recheck0,Capture.recheck1,DeviceCapture.direct,DeviceCapture.stale,DeviceCapture.point]
  let mut out := ByteArray.empty
  for table in probes do out := out ++ bytes table
  IO.FS.writeBinFile "observed.bin" out
