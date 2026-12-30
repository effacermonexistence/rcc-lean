"""Independent finite checks. python check.py /path/to/RCC-Control-Integration"""
from itertools import product, combinations
from functools import lru_cache
import json,sys,pathlib
root=pathlib.Path(sys.argv[1]).resolve()
sys.path[:0]=[str(root),str(root/'original')]
import meta,pricing
spec=json.loads((root/'fixtures/prune.json').read_text())
def cost(faults):
    return min(mask.bit_count() for mask in range(8) if all(mask&~(x|y) for x in faults for y in faults))
old=meta.solve(spec)[1]['cost']
new=pricing.price(spec)['cost']
base=cost([1,2,4]); l,r=cost([1,2]),cost([4])
assert old==base==3 and new==1+max(l,r)==2
print('price old/repaired/no-test/left/right',old,new,base,l,r)
# Exhaustive monotone OR-feasibility trial traces, static lane sublibraries.
# Each binary trial is a hit on a subset of lanes. The target is the full set.
def complexity(n,restricted,kind):
    full=(1<<n)-1
    family={'all':tuple(range(full+1)), 'drops':tuple([full]+[full^(1<<i) for i in range(n)]),
        'paired':tuple(x for x in range(full+1) if all((x>>i&1)==(x>>(i+1)&1) for i in range(0,n-1,2)))}[restricted]
    # For bit and intersection-vector answers, a failing sublibrary that
    # matches the full answer implies every superset matches. Keep maximal negatives.
    if n>4:
        family=tuple(x for x in family if x==full or not any(x!=y and y!=full and x&y==x for y in family))
    @lru_cache(None)
    def solve(B,mode):
        if full not in B or len(B)==1:return 0
        if mode==-1:return float('inf')
        best=float('inf')
        for m in range(1,full+1):
            groups={}
            for x in B:
                v=x&m
                if mode==1: v=x
                elif kind!='vector':v=bool(v)
                groups.setdefault(v,[]).append(x)
            nxt={'break':-1,'unlock':1}.get(kind,0)
            if nxt==mode and len(groups)==1:continue
            best=min(best,1+max(solve(tuple(G),nxt) for G in groups.values()))
        return best
    return solve(family,0)
for n in range(2,9):
    v=[complexity(n,s,k) for s,k in [('all','bit'),('drops','bit'),('paired','bit'),('all','vector'),('all','break'),('all','unlock')]]
    print('lanes',n,'all, deletion, pairs, vector, destructive, unlock-vector',v)
    assert v==[n,n,(n+1)//2,1,float('inf'),2]

# Greatest postfixed set, ignoring impossible signals by treating empty as winning.
W=tuple(product([0,1],repeat=2))
Bs=[frozenset(s) for n in range(5) for s in combinations(W,n)]
def synth(b,chaos):
    X={(n,B) for n in range(b+1) for B in Bs}
    def decisions(n,B):
        for a in (0,1):
            if all(a==x^r for x,r in B) and (b,frozenset((y,r) for x,r in B for y in (0,1))) in X:
                yield ('act',a)
        if n:
            for i in (0,1):
                for f in product([0,1],repeat=2):
                    U=[set(),set()]
                    for x,r in B:
                        z=f[x if i==r else 0]
                        for t in ((0,1) if chaos else (1-r,)): U[z].add((x,t))
                    if all((n-1,frozenset(u)) in X for u in U):yield ('ask',i,f)
    while True:
        Y={p for p in X if next(decisions(*p),None) is not None}
        if Y==X:break
        X=Y
    return (b,frozenset([(0,0),(1,0)])) in X
for b in range(13):
    r=[synth(b,c) for c in [False,True]]
    print('budget',b,'predictable, hidden',r)
    assert r==[b>0,False]
print('PASS')
