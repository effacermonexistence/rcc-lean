"""Read *actual worker traces* only, not the expected transition table.
The normal form below is a Lean certificate input, not a proof of process purity.
"""
import json
from pathlib import Path

def generate(folder):
    sessions=json.loads((folder/'sessions.json').read_text())
    rows={}
    for t in sessions:
        before=0
        for op,ack,packet in zip(bytes.fromhex(t['input']),bytes.fromhex(t['status']),t['pipe'].split('.')[:-1],strict=True):
            if len(packet)>1: raise ValueError('multiple effects')
            r=(ack,ord(packet) if packet else 0)
            key=(before,op)
            if key in rows and rows[key]!=r:raise ValueError('nonfunctional trace')
            rows[key]=r
            before=ack%16
    if len(rows)!=192:raise ValueError('row count')
    literal=',\n   '.join('['+', '.join('(%d,%d)'%rows[x,i] for i in range(16))+']' for x in range(12))
    return r"""import AuthorityB
namespace Measured
open Desk
-- (status byte, actual effect token); 0 = empty, 33 = !, 65 = A, 66 = B
def records : List (List (Nat × Nat)) :=
  ["""+literal+r"""]

def observed (c : Code) (i : Inp) : Nat × Nat :=
  ((records[c.val]?).getD [])[i.val]?.getD (255,255)

def flag (b : Bool) : Nat := if b then 1 else 0
def expected (a : Report × Code) : Nat × Nat :=
  (a.2.val+16*flag a.1.1+32*flag a.1.2.1+64*flag a.1.2.2,
   if a.1.2.1 then 33 else if a.1.2.2 then (if lane a.2 then 66 else 65) else 0)

def read (c : Code) (i : Inp) : Report × Code :=
  let e := observed c i
  ((e.1/16%2==1,e.2==33,(e.2==65 || e.2==66)),⟨(e.1%16)%12,Nat.mod_lt _ (by decide)⟩)

-- Exact equality also checks every raw next nibble, event, flip direction
-- and acknowledgment. The modulo in read cannot excuse an invalid row.
theorem bytes : ∀ c i, observed c i=expected (raw c i) := by decide +kernel

theorem decoded : ∀ c i, read c i=raw c i := by decide +kernel

def diagram : Wire.Iso reference read :=
  ⟨pack,unpack,iso.back,iso.forth,fun s i =>
    (decoded (pack s) i).trans (iso.square s i)⟩

theorem forward (x : State) (l : List Inp) :
    Wire.play read (pack x) l =
    ((Wire.play reference x l).1,pack (Wire.play reference x l).2) :=
  diagram.trace x l

theorem backward (c : Code) (l : List Inp) :
    Wire.play reference (unpack c) l =
    ((Wire.play read c l).1,unpack (Wire.play read c l).2) :=
  diagram.traceBack c l
end Measured
"""

if __name__=='__main__':
    import sys
    p=Path(sys.argv[1]);(p/'Measured.lean').write_text(generate(p))
