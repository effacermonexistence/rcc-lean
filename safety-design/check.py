from pathlib import Path
from subprocess import run
from itertools import product
import re
def names(file):
    ns=[]
    code=Path(file+'.lean').read_text()
    if re.search(r'\b(sorry|admit|axiom)\b',code): raise ValueError(file)
    for line in code.splitlines():
        if line.startswith('namespace '): ns.append(line.split()[1])
        if line.startswith('end '): ns.pop()
        if line.startswith('theorem '): yield '.'.join(ns+[line.split()[1]])
old=[n for f in ['Team','Growth','Stop','Control','Boundary','Delay','Threshold','Channels','Lifetime','Bridge','Shared','Capability','Calibration','Transfer','Frontier','PlantOrder','Cone','Assurance','Link','Limit','Projection'] for n in names(f)]
new=[n for f in ['Lease','Design'] for n in names(f)]
audit='import Design\n'+''.join('#print axioms '+n+'\n' for n in old+new)
if audit!=Path('Audit.lean').read_text():raise ValueError('audit index')
log=run(['lean','Audit.lean'],text=True,capture_output=True,check=True).stdout
print(log,end='')
lines=log.strip().splitlines()
if len(lines)!=len(old+new):raise ValueError(len(lines))
for n,l in zip(old+new,lines):
    if not l.startswith("'"+n+"' "):raise ValueError(l)
    if l.endswith('does not depend on any axioms'):continue
    if 'depends on axioms: [' not in l or set(l.split('[')[1].rstrip(']').split(', '))-{'propext','Classical.choice','Quot.sound'}:raise ValueError(l)
print('inherited',len(old),'new',len(new),'new axiom-free',sum('does not depend' in l for l in lines[len(old):]))
# Direct simulation through the first violation or a repeated backlog.
n=0
for q,r,v,T,D,M in product(range(6),range(8),range(8),range(1,6),range(7),range(25)):
    seen=set()
    x=q
    while x not in seen and T<=D and x+r*T<=M:
        seen.add(x)
        x=max(0,x+r-v)
    actual=None if x in seen else len(seen)
    expected=0 if T>D or q+r*T>M else None if r<=v else (M-q-r*T)//(r-v)+1
    if actual!=expected:raise ValueError((q,r,v,T,D,M,actual,expected))
    if T<=D and q<=M and ((actual is None)!=(r<=min(v,(M-q)//T))):raise ValueError('rate')
    n+=1
print('queue cases',n)
# Every two-state graph with costs 0,1,2 or absent, start 0, budget 0..4.
# Compare bounded path exploration to enumerating rank values.
n=0
for edges in product([-1,0,1,2],repeat=4):
    for b in range(5):
        seen={(0,0)}
        while True:
            more={(t,k+edges[2*s+t]) for s,k in seen for t in range(2) if edges[2*s+t]>=0}
            ok=all(k<=b for _,k in more)
            if not ok or more<=seen:break
            seen|=more
        W={0,1} if edges[1]>=0 else {0}
        cert=any(all(edges[2*s+t]+v[t]<=v[s] for s in W for t in range(2) if edges[2*s+t]>=0) for v in product(range(b+1),repeat=2))
        if ok!=cert:raise ValueError((edges,b))
        n+=1
print('rank cases',n)
for c in ['example : (model (flat 3 2 5 4 18)).control := equalityWorks',
          'example : Fits (flow 2 4 3 3 4 23) 6 := worked.1']:
    p=run(['lean','--stdin'],input='import Design\nopen Human.Boundary\n'+c+'\n',text=True,capture_output=True)
    if p.returncode==0 or 'type mismatch' not in p.stdout.lower():raise ValueError(p.stdout+p.stderr)
print('rejected invalid proof substitutions',2)
