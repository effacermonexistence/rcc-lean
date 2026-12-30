"""Independent recursion over true pulses and remaining potential work.
No assumption of early shared pulses or evenly balanced group sizes."""
from functools import lru_cache
from itertools import product
from collections import Counter
import json
assert __debug__
@lru_cache(None)
def feasible(t,n,h):
    if not any(n):return True
    if t[0]=='end':return False
    if t[0]=='bit':
        a=t[1]
        return feasible(t[2],n[:a],h) and feasible(t[3],n[a:],h)
    for i,x in enumerate(n):
        if x and feasible(t[1],n[:i]+(x-1,)+n[i+1:],h):return True
    return h>0 and feasible(t[1],tuple(max(x-1,0) for x in n),h-1)
def slots(k,t):
    for _ in range(k):t=('act',t)
    return t
def tree(parts,p):
    if len(parts)==1:return slots(p,('end',))
    return ('bit',parts[0],slots(p,('end',)),tree(parts[1:],p))
def partitions(n,k,low=1):
    if n>=low and k:yield (n,)
    if k>1:
        for a in range(low,n//2+1):
            for rest in partitions(n-a,k-1,a):yield (a,)+rest
counts=Counter()
for n in range(1,6):
    for B,H,w,p in product(range(1,4),range(4),range(5),range(5)):
        cache={}
        for k in range(1,n+1):
            for cells in partitions(n,k):
                if cells not in cache:
                    t=slots(w,tree(cells,p))
                    cache[cells]=feasible(t,(B,)*n,H)
                    counts['partition_checks']+=1
            q,m=divmod(n,k)
            h=min(H,B)
            def cost(size):return max(0,size*(B-h)-max(0,p-max(0,h-w)))
            formula=B<=w+p and (k-m)*cost(q)+m*cost(q+1)<=max(0,w-h)
            assert formula==any(cache.values()),(n,k,B,H,w,p)
            counts['code_checks']+=1
        feasible.cache_clear()
def staged(p):
    t=slots(p,('end',))
    for k in [1,2,4]:t=slots(1 if k==4 else 2,('bit',k,t,t))
    return t
def ok(n,B,H,trees):
    return next(5+p for p in range(20) if any(feasible(t,(B,)*n,H) for t in trees(p)))
for k in [1,2,8]:
    counts['one_symbol_'+str(k)]=ok(8,3,1,lambda p:(slots(5,tree(c,p)) for c in partitions(8,k)))
counts['staged']=ok(8,3,1,lambda p:[staged(p)])
assert [counts['one_symbol_'+str(k)] for k in [1,2,8]]==[17,11,7]
assert counts['staged']==6
counts['mismatches']=0
print(json.dumps(counts,indent=1,sort_keys=True))
