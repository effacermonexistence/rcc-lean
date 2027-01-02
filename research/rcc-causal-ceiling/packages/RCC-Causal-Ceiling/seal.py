"""Build proof data from accepted events and actual effect streams. No constants from the optimizer."""
from pathlib import Path
import json,sys
def check(c):
    if not c:raise ValueError('bad recording')
names=dict(R='root',P='pair',L='leaf',H='handoff',N='note')
def seq(kinds):return '['+','.join(names[k] for k in kinds)+']'
def witness(v,k):
    model=v['request']
    check(model['mode']=='base')
    pending=[(0,model['seed'])];num=1
    bits=[]
    for (_,j,op,_),(kind,kids,count,c) in zip(model['script'],v['status']['claims'],strict=True):
        if not count:
            check(c==0)
            continue
        check(count==1)
        i=pending.index((j,kind))
        left=seq(x for n,x in pending[:i]);right=seq(x for n,x in pending[i+1:])
        edge=f'(Rewrite.issue (R:=rules) {left} {right} (x:={names[kind]}) (u:={seq(kids)}) (c:={c}) (by decide +kernel))'
        bits.append((c,edge))
        pending[i:i+1]=list(enumerate(kids,num));num+=len(kids)
    paid=len(v['pipe']);check(paid==sum(c for c,_ in bits) and v['pipe']=='!'*paid)
    rest=seq(x for _,x in pending)
    term='(.nil '+rest+')';value=0
    for c,e in reversed(bits):
        term=f'(.step (a:={c}) (b:={value}) {e}\n    {term})'
        value+=c
    return f"theorem {k} : Walk (Rewrite rules) {seq(model['seed'])} {paid} {rest} :=\n    {term}\n\n"
def generate(out):
    read=lambda f:json.loads((out/f).read_text())
    data=read('spends.json');panels=read('masks.json');links=read('link.json')
    s='import ArbitraryCore\nimport ScopeGrowth\nnamespace TrialCost\nopen Workshop Workshop.Kind TraceBudget Lineage\n\n'
    for name in ('maximum','omission','race','alternate'):
        s+=witness(data[name],name+'Path')
    for r in panels:
        t={}
        for q in r['runs']:
            for _,b,m in q['observed']:check(t.setdefault(b,m)==m)
        check([t[j] for j in range(1<<r['n'])]==r['table'])
        n=r['n'];before={5:'first',7:'second'}[n]
        s+=f"def fresh{n} : List Nat := {r['table']}\n"
        s+=f"theorem recorded{n} : fresh{n}=PipeRows.{before} := by decide +kernel\n\n"
    s+='def decisions : List (Nat × Nat × Nat) := '+str([(r['n'],r['read'][1][1],r['read'][1][2]) for r in links])+'\n'
    s+=r"""
theorem handoff :
    decisions=[(7,15,0),(7,124,1048576),(6,60,0),(6,15,1),(7,127,2097151)] := by decide +kernel

theorem joint (i : Fin 128) :
    (Coupling.afford (Rewrite rules) [root] (PipeRows.mass 7 i.val) →
      PipeRows.cell fresh7 i.val=0) ∧
    (Coupling.afford (Rewrite rules) [pair] (7-PipeRows.mass 7 i.val) →
      0<PipeRows.cell fresh7 i.val) := by
  rw [recorded7]
  exact previousBoard i
end TrialCost
"""
    return s
if __name__=='__main__':Path(sys.argv[2]).write_text(generate(Path(sys.argv[1])))
