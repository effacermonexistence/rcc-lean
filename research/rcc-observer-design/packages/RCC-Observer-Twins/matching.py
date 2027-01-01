"""External falsification test. Python 3.12, no dependencies or theorem-based pruning."""
from itertools import combinations_with_replacement, permutations, product
from functools import lru_cache
import json
# Worlds 0,1 have one label; 2,3 the other. Each coordinate truth partition
# is a partial matching of K(2,2). Its nonempty replies are 4-bit support sets.
tests=((1,2,4,8),(5,2,8),(9,2,4),(6,1,8),(10,1,4),(5,10),(9,6))
def outcomes(c):
    return tests[c]+(0,)  # support 0: any reply matching no true prediction

@lru_cache(maxsize=250000)
def Q(bag,allow,h):
    if max(allow[:2])<0 or max(allow[2:])<0:return 0
    best=99
    for i,c in enumerate(bag):
        if i and c==bag[i-1]:continue
        rest=bag[:i]+bag[i+1:]
        worst=Q(rest,allow,h-1) if h else 0
        for r in outcomes(c):
            left=tuple(max(-1,a-int(not (r&(1<<x)))) for x,a in enumerate(allow))
            worst=max(worst,Q(rest,left,h))
            if 1+worst>=best:break
        best=min(best,1+worst)
    return best

def equals(c,i,j):
    return any(r&(1<<i) and r&(1<<j) for r in tests[c])
def fork(S):
    return any(all(equals(c,x,y) or equals(c,x,z) for c in S)
       for x,y,z in [(0,2,3),(1,2,3),(2,0,1),(3,0,1)])
def distance(S):
    return min(sum(not equals(c,i,j) for c in S) for i,j in product((0,1),(2,3)))

def go():
    stats={}; sep={}; n=0; hits=0; sharp=0
    for m in range(1,9):
        for S in combinations_with_replacement(range(7),m):
            d=distance(S);f=fork(S)
            for b,h in [(1,0),(1,1),(2,0)]:
                n+=1
                cost=Q(S,(b,)*4,h)
                if (cost<99)!=(d>=2*b+h+1):raise ValueError(('feasibility',S,b,h))
                if cost==99:continue
                hits+=1;sharp+=int(f)
                if cost>3*b+h+2 or (f and cost!=3*b+h+2):raise ValueError((S,b,h,cost,f))
                key=f'b={b},h={h},fork={f}'
                hist=stats.setdefault(key,{})
                hist[str(cost)]=hist.get(str(cost),0)+1
                sep.setdefault((m,d,b,h),{}).setdefault((cost,f),S)
    pairs=[]
    for (m,d,b,h),v in sorted(sep.items()):
        if m>6:continue
        for (c,f),(u,r) in permutations(v,2):
            if c<u and not f and r:
                pairs.append(dict(size=m,d=d,b=b,h=h,without_fork=list(v[c,f]),q1=c,with_fork=list(v[u,r]),q2=u))
    return dict(cases=n,feasible=hits,feasible_forks=sharp,table=stats,tests=tests,distinct_cost_witnesses=pairs[:3])
if __name__=='__main__':print(json.dumps(go(),sort_keys=True,indent=2))
