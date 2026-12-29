from itertools import product
from subprocess import run
import re
from pathlib import Path
for name in ('Team','Growth','Examples','Coalition'):
    if re.search(r'\b(sorry|admit|axiom)\b',Path(name+'.lean').read_text()): raise ValueError(name)
audit=run(['lean','Audit.lean'],text=True,capture_output=True,check=True).stdout
print(audit,end='')
lines=audit.strip().splitlines()
if len(lines)!=22: raise ValueError(len(lines))
for l in lines:
    if l.endswith('does not depend on any axioms'): continue
    if 'depends on axioms: [' not in l or set(l.split('[')[1].rstrip(']').split(', '))-{'propext','Quot.sound','Classical.choice'}: raise ValueError(l)
print('axiom-free',sum('does not depend' in l for l in lines))
# Direct graph check by searching for a non-gain lasso, vs a local certificate.
# 2 states, initial state 0. Entries are closed-loop successor sets.
def direct(edges,ok,gain):
    def walk(s,trail):
        if s not in ok or not edges[s]: return False
        if s in trail: return True
        return all(walk(t,trail+[s]) for t in edges[s])
    if not walk(0,[]):return False
    for s in {0}|edges[0]:
        if s in edges[s] and (s,s) not in gain:return False
    return not (1 in edges[0] and 0 in edges[1] and (0,1) not in gain and (1,0) not in gain)
def cert(edges,ok,gain):
    for W in [{0},{0,1}]:
        if not W<=ok or not all(edges[s] and edges[s]<=W for s in W): continue
        for rank in product(range(2),repeat=2):
            if all((s,t) in gain or rank[t]<rank[s] for s in W for t in edges[s]):return True
    return False
sub=[set(),{0},{1},{0,1}]
checks=0
for e0,e1,ok,mask in product(sub,sub,sub,range(16)):
    gain={(i,j) for i,j in product(range(2),repeat=2) if mask>>(2*i+j)&1}
    args=((e0,e1),ok,gain)
    if direct(*args)!=cert(*args):raise ValueError(args)
    checks+=1
print('two-state checks',checks)
for cross,share,expected in [(0,0,1),(1,0,0),(1,1,1)]:
    n=4 if share else 2
    count=0
    for a,b in product(range(1<<n),repeat=2):
        def good(x,y):
            i,j=(2*x+y,2*y+x) if share else (x,y)
            return ((a>>i)&1,(b>>j)&1)==((y,x) if cross else (x,y))
        count+=all(good(x,y) for x,y in product(range(2),repeat=2))
    if count!=expected:raise ValueError(count)
    print('cross',cross,'share',share,'policies',1<<(2*n),'winning',count)
for c in ['example : ∃ p, (task true false).Growing State.level p := sharingOK',
          'example : ∃ p, (system true).Growing State.level p := rotatingOne']:
    p=run(['lean','--stdin'],input='import Coalition\nopen Team.Examples Team.Coalition\n'+c+'\n',text=True,capture_output=True)
    if p.returncode==0 or 'type mismatch' not in p.stdout.lower():raise ValueError(p.stdout+p.stderr)
print('negative controls rejected: 2')
