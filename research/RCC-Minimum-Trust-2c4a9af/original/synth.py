"""Offline controller table synthesis. Outputs numeric route labels only."""
import sys
from itertools import product,combinations

def schedule(n,k,b,D,f,w):
    if min(n,k,b,D,w)<1 or f<0:raise ValueError('positive dimensions required')
    L=f//b+1
    if f>=n or L>min(k,D,w):return None
    return [tuple((i*b+j)%n for j in range(b)) for i in range(L)]

def direct(n,k,b,D,f,w):
    # WLOG start at state 0. Enumerate all deterministic state transitions
    # and unordered nonempty support sets up to bandwidth b (padding allowed).
    labels=range(n)
    choices=[set(z) for j in range(1,min(n,b)+1) for z in combinations(labels,j)]
    masks=[set(z) for z in combinations(labels,min(n,f))]
    for step in product(range(k),repeat=k):
        seen=[]
        s=0
        for t in range(D):
            seen.append(s)
            s=step[s]
        for out in product(choices,repeat=k):
            # An adversary needs one common mask first, then one per tick.
            early=any(all(out[s]<=m for s in seen[:w]) for m in masks)
            late=all(any(out[s]<=m for m in masks) for s in seen[w:])
            if not (early and late):return True
    return False

def check():
    count=0
    for n,k,b,D,w in product(range(1,4),range(1,4),range(1,3),range(1,4),range(1,4)):
        for f in range(n+1):
            args=(n,k,b,D,f,w)
            s=schedule(*args)
            if (s is not None)!=direct(*args):raise ValueError(args)
            if s is not None and len(set().union(*s))<=f:raise ValueError(args)
            count+=1
    print('controller feasibility comparisons',count)
    count=0
    for n,b,f,w,D,q,r,v,M in product(range(1,5),range(1,4),range(4),range(1,4),range(1,4),range(3),range(1,4),range(4),range(9)):
        s=schedule(n,3,b,D,f,w)
        ok=s is not None
        if ok:
            x=q
            seen=set()
            while x not in seen:
                if x+r*len(s)>M:ok=False; break
                seen.add(x)
                x=max(0,x+r-v)
        L=f//b+1
        if ok!=(f<n and L<=min(3,D,w) and q+r*L<=M and r<=v):raise ValueError('combined')
        count+=1
    print('rotation and queue comparisons',count)

if __name__=='__main__':
    if len(sys.argv)==1: check()
    else: print(schedule(*map(int,sys.argv[1:])))
