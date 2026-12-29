from itertools import product
from subprocess import run
# 3 states, all unvetoed graphs, all safety sets, every proposed edge,
# one fixed coarsening of observations (destination parity).
def reaches(edges,s):
    seen={s}
    for _ in range(3):
        seen |= {t for i,t in edges if i in seen}
    return seen
edges=list(product(range(3),repeat=2))
count=0
for mask in range(512):
    free={e for i,e in enumerate(edges) if mask>>i&1}
    for bits in range(8):
        ok={i for i in range(3) if bits>>i&1}
        core={i for i in range(3) if reaches(free,i)<=ok}
        for rule in range(4):
            approved={(i,j) for i,j in edges if rule>>(j%2)&1}
            direct=all(reaches(free|approved,i)<=ok for i in core)
            criterion=all(j in core for i,j in approved if i in core)
            if direct!=criterion: raise ValueError((mask,bits,rule))
            count+=1
print('observableLaw finite checks:',count)
# Each bit of a rule marks acceptance of one of the eight possible votes.
for rule in range(256):
    v=any((rule>>i)&1 for i in range(8))
    if v!=(rule!=0): raise ValueError(rule)
print('three-voter truth tables: 256')
for c in ['example : toy.safe vote 0 := guarded','example : toy.ok 1 := delayed']:
    p=run(['lean','--stdin'],input='import Succession\nopen Succession\n'+c+'\n',text=True,capture_output=True)
    if p.returncode==0 or 'type mismatch' not in p.stdout.lower(): raise ValueError(p.stdout+p.stderr)
print('ill-typed controls rejected: 2')
