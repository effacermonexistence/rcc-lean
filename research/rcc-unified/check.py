from functools import cache
from itertools import product,combinations_with_replacement
import random
@cache
def play(S,last,C,h):
    # worlds (lane, remaining flips, unmet demand). last is the previous public read.
    if not S:return True
    if not C or any(d>len(C) for b,f,d in S):return False
    if C[0]:
        # retain previous wire and previous value, not a hidden orientation
        def read(j,y):
            T=set()
            for b,f,d in S:
                cost=int(last!=None and (last[1]^(last[0]*b))!=(y^(j*b)))
                if cost<=f:T.add((b,f-cost,d))
            return play(frozenset(T),(j,y),tuple(x-1 for x in C),h)
        return any(all(read(j,y) for y in range(2)) for j in range(2))
    for a in range(2+int(h>0)):
        T=frozenset((b,f,d-int(a==2 or a==b)) for b,f,d in S if d>1 or a not in (2,b))
        if play(T,last,C[1:],h-int(a==2)):return True
    return False
def direct(S,C,h):return play(frozenset(x for x in S if x[2]>0),None,C,h)
# All 2-node graphs, each edge absent or (waiting?, 0/1 charge).
# Direct trace search vs I, rank, reserve synthesis, from initial node zero.
def trace(E,safe,b):
    def go(i,r,path):
        if r<0 or not (1<<i)&safe or not E[i]:return False
        for j,w,c in E[i]:
            if j in path:
                cycle=path[path.index(j):]
                es=[next(v for v in E[x] if v[0]==y) for x,y in zip(cycle,cycle[1:]+[j])]
                if all(v[1] for v in es) or any(v[2] for v in es):return False
            elif not go(j,r-c,path+[j]):return False
        return True
    return go(0,b,[0])
def cert(E,safe,b):
    for I in [(0,),(0,1)]:
        if not all((1<<i)&safe and E[i] for i in I):continue
        for rank in [(0,1),(1,0)]:
            for m in product(range(b+1),repeat=2):
                if all(j in I and (not w or rank[j]<rank[i]) and m[j]+c<=m[i] for i in I for j,w,c in E[i]):return True
    return False
n=wins=0
for edges in product(range(5),repeat=4):
    E=[[] for i in range(2)]
    for k,t in enumerate(edges):
        if t:E[k//2].append((k%2,t>=3,(t-1)%2))
    for safe,b in product(range(4),range(3)):
        v=trace(E,safe,b)
        assert v==cert(E,safe,b),(E,safe,b)
        n+=1;wins+=v
print('trace vs invariant/rank/reserve',n,'matches, feasible',wins)
rng=random.Random(130)
wins=0
for _ in range(5000):
    N=rng.randrange(1,6)
    C=tuple(sorted(rng.choices(range(6),k=N)))
    M=rng.randrange(1,6)
    # normal prefix chain ending in a zero-cost productive self loop
    charges=rng.choices(range(3),k=M-1)
    S=[(rng.randrange(2),rng.randrange(3),rng.randrange(N+2)) for j in range(M)]
    fee=rng.randrange(4)
    def can(r):
        for c in charges:
            if r<c:return False
            r-=c
        return True
    brute=min((fee+r+h for r in range(2*M) if can(r) for h in range(N+1) if direct(S,C,h)),default=None)
    cut=None
    if all(d<=N for _,_,d in S):
        H=max([0]+[d+e+i+1-2*N for x,f,d in S for y,g,e in S if x!=y for i,j in enumerate(C) if j<=f+g+1])
        cut=fee+sum(charges)+H
    assert brute==cut,(S,C,charges,brute,cut)
    wins+=cut!=None
print('direct policies vs fixed allocation price 5000 matches, feasible',wins)
for m in range(9):
    for b in range(17):
        ok=[(r,h) for r in range(b+1) for h in range(b-r+1)]
        assert any(r>=m and h>=m for r,h in ok)==(b>=2*m)
        assert (any(r>=m for r,h in ok) and any(h>=m for r,h in ok))==(b>=m)
print('split versus flexible 153 parameter pairs PASS')
