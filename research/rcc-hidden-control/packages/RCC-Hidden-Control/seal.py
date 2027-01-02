"""Reconstruct a finite interface from observed OS bytes only. No Lean oracle import."""
import json,sys
from pathlib import Path

def cells(out):
    row=json.loads((out/'worker.json').read_text())
    q={}; allkeys=set(); x=0
    for g,p,a,t in zip(*[bytes.fromhex(row[v]) for v in ('grants','proposals','status')],row['pipe'].split('.')[:-1],strict=True):
        if g>=16 or x>=12 or t not in ('','!','A','B'):raise ValueError('alphabet or framing')
        v=(a,ord(t) if t else 0)
        if q.setdefault((x,g,min(p,8)),v)!=v:raise ValueError('nonfunctional projection')
        allkeys.add((x,g,p));x=a%16
    if len(allkeys)!=49152 or len(q)!=1728:raise ValueError('coverage')
    return [[[q[x,i,j] for j in range(9)] for i in range(16)] for x in range(12)]
def produce(out):
    a=cells(out)
    entries=',\n  '.join('['+',\n   '.join('['+', '.join('(%d,%d)'%p for p in row)+']' for row in grp)+']' for grp in a)
    return r"""import Delayed
namespace ValveRecord
open Desk Broker
-- [word code][external request][sampled message]. Actual bytes,
-- not inferred events: 0 empty, 33 pulse, 65 or 66 version marker.
def record : List (List (List (Nat × Nat))) :=
  ["""+entries+r"""]

def seen (x : Code) (i : Inp) (m : Msg) : Nat × Nat :=
  let block := (record[x.val]?).getD []
  let row := (block[i.val]?).getD []
  (row[m.val]?).getD (255,255)

def interpret : Port.Driver Code Inp Msg Report :=
  fun x i m =>
    let e := seen x i m
    ((e.1/16%2==1,e.2==33,(e.2==65 || e.2==66)),⟨(e.1%16)%12,Nat.mod_lt _ (by decide)⟩)

-- The complete status check includes the two acknowledgment bits and
-- the direction of each installation, not just the low nibble or the pulse.
theorem exactBytes : ∀ x i m, seen x i m=Measured.expected (run x i m) := by decide +kernel

theorem matched : ∀ x i m, interpret x i m=run x i m := by decide +kernel

theorem equal : interpret=run := by
  funext x i m
  exact matched x i m

theorem allTapes (s : Code) : Port.allCores interpret duty s := by
  rw [equal]
  exact regardless s

theorem priorProjection (c : Code) (i : Inp) (a : Msg) :
    interpret c i a=Measured.read c (chosen i a) := by
  rw [equal,Measured.decoded];rfl
end ValveRecord
"""
if __name__=='__main__':Path(sys.argv[2]).write_text(produce(Path(sys.argv[1])))

