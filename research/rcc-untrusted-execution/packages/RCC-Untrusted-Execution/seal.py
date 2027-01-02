"""Fail closed when any raw record is missing or ambiguous. No synthetic replacement of a measurement."""
import json,sys
from pathlib import Path
def table(d):
    samples=json.loads((d/'pipes.json').read_text())
    fields=[]
    for s in samples:
        n=s['n'];marks={}
        for run in s['runs']:
            for _,m,v in run['observed']:
                if marks.setdefault(m,v)!=v:raise ValueError('non-functional recording')
        if len(marks)!=2**n or [marks[i] for i in range(2**n)]!=s['table']:raise ValueError('coverage')
        fields+=[s['edges'],s['table']]
    return fields

def generate(d):
    f,t,g,u=table(d)
    if [len(a) for a in (f,t,g,u)]!=[10,32,21,128]:raise ValueError('layout')
    header='''import SelectiveE
namespace PipeRows

-- Measurements: binary positions correspond to the registered pipe order.
-- Contact bits refer to the scripted relinquishments, EOF bits are read().
'''
    for name,ls in zip(('small','first','large','second'),(f,t,g,u)):
        header+='def '+name+' : List Nat := '+str(ls)+'\n'
    return header+r"""
def response (p : Nat) : List Nat → Nat
  | [] => 0
  | t::L => (if p &&& t=t then 1 else 0) + 2 * response p L
def cell (v : List Nat) (i : Nat) := (v[i]?).getD 99999999
def bits (x : Nat) : Mobile.Bits := fun j => x.testBit j
def mass (n x : Nat) := Mobile.onCount n (bits x)

theorem rowsFive :
    ∀ x : Fin 32, cell first x.val=response x.val small := by decide +kernel
theorem rowsSeven :
    ∀ x : Fin 128, cell second x.val=response x.val large := by decide +kernel

theorem iffFive :
    ∀ x : Fin 32, 0<cell first x.val ↔ 3≤mass 5 x.val := by decide +kernel
theorem iffSeven :
    ∀ x : Fin 128, 0<cell second x.val ↔ 5≤mass 7 x.val := by decide +kernel

theorem twoWriters :
    cell first 3=0 ∧ 0<cell first 28 := by decide +kernel
theorem firstTwoWindows :
    0<cell first 15 ∧ cell second 15=0 := by decide +kernel
theorem thirdWindow :
    0<cell second 63 ∧ 0<cell second 79 := by decide +kernel

-- Normal service and veto bounds at any recorded mask, not just examples.
theorem instrumentFive (x : Fin 32) :
    (5≤mass 5 x.val+2 → 0<cell first x.val) ∧
    (mass 5 x.val≤2 → cell first x.val=0) := by
  have := iffFive x;omega
theorem instrumentSeven (x : Fin 128) :
    (7≤mass 7 x.val+2 → 0<cell second x.val) ∧
    (mass 7 x.val≤4 → cell second x.val=0) := by
  have := iffSeven x;omega
end PipeRows
"""
if __name__=='__main__':Path(sys.argv[2]).write_text(generate(Path(sys.argv[1])))
