"""Small abstract consistency checks. Inputs are finite truth tables."""
from itertools import product
from subprocess import run
# Families of nonempty supports for two policies, three formal coordinates.
cnt=0
for x,y in product(range(128),repeat=2):
    families=[[i for i in range(1,8) if k>>(i-1)&1] for k in (x,y)]
    def loss(p):
        return all(any(a & ~p==0 for a in fam) for fam in families)
    bad=[p for p in range(8) if loss(p)]
    union={a|b for a in families[0] for b in families[1]}
    if min(map(int.bit_count,bad),default=None)!=min(map(int.bit_count,union),default=None):
        raise ValueError((x,y))
    for p in bad:
        direct=not any(q!=p and q&~p==0 for q in bad)
        single=all(not loss(p^(1<<i)) for i in range(3) if p>>i&1)
        if direct!=single:raise ValueError((x,y,p))
    cnt+=1
print('support family pairs',cnt)
# Two Boolean nodes, two arbitrary output functions, all paths of length 2.
def value(fn,s):
    return (fn>>s)&1
def dep(fn):
    return sum(1<<i for i in range(2) if any(value(fn,s)!=value(fn,s^(1<<i)) for s in range(4)))
count=0
for fn in product(range(16),repeat=2):
    deps=list(map(dep,fn))
    def update(s):
        return value(fn[0],s)+2*value(fn[1],s)
    for init,read,first,second in product(range(4),range(2),range(4),range(4)):
        mid=update(init)
        nominal=update(mid)
        modified=update(mid^first)^second
        trimmed=update(mid^(first&deps[read]))^(second&(1<<read))
        if (trimmed^modified)&(1<<read):raise ValueError('projection')
        if (nominal^modified)&(1<<read) and not (first&deps[read] or second&(1<<read)):
            raise ValueError('cone')
        count+=1
print('causal trace checks',count)
# A different failure for each policy need not imply a common one.
n=0
for x,y in product(range(16),repeat=2):
    n+=bool(x and y and not (x&y))
print('quantifier separations among 256 toy pairs',n)
for claim in ['example : Limit.pair.failed (fun j => j = true) := Limit.distinct.1',
              'example : Limit.broad.lost 0 := Limit.notCompact.2 0']:
    p=run(['lean','--stdin'],input='import Projection\n'+claim+'\n',capture_output=True,text=True)
    if p.returncode==0 or 'type mismatch' not in p.stdout.lower():raise ValueError(p.stdout+p.stderr)
print('causal negative controls',2)
