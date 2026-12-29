"""Independent finite diagnostics, not evidence of empirical AI safety."""
from functools import lru_cache
from itertools import product,combinations
from math import ceil
import json
assert __debug__
def leases():
    @lru_cache(None)
    def search(l,q,r,u,b):
        if not l and not q:return 0
        xs=[(i,j) for i in range(l) for j in range(q+r+1)] if l else [(0,j) for j in range(max(q-u,0)+1)]
        choices=[search(i,j,r,u,b) for i,j in xs]
        if b:choices.append(search(l,q,r,u,b-1))
        return 1+max(choices)
    n=t=0
    for l,q,r in product(range(10), range(15),range(8)):
        assert search(l,q,r,1,0)==l*(r+1)+q
        n+=1
    for l,q,r,u,b in product(range(5),range(7),range(5),range(1,5),range(4)):
        assert search(l,q,r,u,b)==(b+l+ceil((l*r+q)/u) if l+q else 0)
        t+=1
    return dict(original=n,extended=t,errors=0)
def adaptive():
    regimes=cases=machines=transcripts=0
    populations=[(n,k,1,m) for n,k,m in product((1,2,3),(1,2),(1,2,3))]
    populations+=[(2,2,2,2),(3,1,2,2),(3,2,2,1),(4,2,2,2)]
    for n,k,b,m in populations:
        # State 0 is initial by relabeling. Output table indexed only by state;
        # update table indexed by state and full reply row. A fresh attack
        # support may be chosen for each hypothesized external command.
        bits=list(product((0,1),repeat=m*b))
        rows=[[sum(v[i*b+j]<<j for j in range(b)) for i in range(m)] for v in bits]
        # For one fixed path, all corrupt identities required by each possible
        # true command can be enumerated directly. Never assume a majority rule.
        for w in range(1,m+1):
            regimes+=1
            budget=list(product(range(n+1),repeat=2))
            found=set()
            memo={}
            for upd in product(range(k),repeat=k*2**b):
                trace=[]
                for reply in rows:
                    s=0;p=[]
                    for row in reply:
                        p.append(s);s=upd[(s<<b)+row]
                    trace.append(p)
                for emit in product(range(n),repeat=b*k):
                    machines+=1
                    signature=(tuple(tuple(emit[s*b+j] for j in range(b)) for s in range(k)),tuple(map(tuple,trace)))
                    if signature in memo:continue
                    memo[signature]=1
                    conflict=set()
                    for v,walk in zip(bits,trace):
                        by=[set() for _ in range(2*(m-w+1))]
                        for i,s in enumerate(walk):
                            for j in range(b):
                                at=i*b+j
                                by[max(0,i-w+1)*2+1-v[at]].add(emit[s*b+j])
                        transcripts+=1
                        conflict.add(tuple(max(map(len,by[cmd::2])) for cmd in [0,1]))
                    for a,d in budget:
                        if not any(x<=a and y<=d for x,y in conflict):
                            found.add((a,d))
            expect={(a,d) for a,d in budget if a+d<min(n,k*b,m*b,w*b)}
            assert found==expect,(n,k,b,m,w,found,expect)
            cases+=len(budget)
    return dict(scenarios=regimes,budget_tests=cases,controllers_enumerated=machines,
        tapes_after_memoization=transcripts,errors=0)
def modes():
    # k labels, all independent wires queried once. Enumerate the real
    # report supports; construct all partitions without relying on interval greedy.
    count=ok=0
    for C in range(1,6):
        rows=list(product((0,1),repeat=C))
        modes=list(product(range(C+1),repeat=2))
        can={i:({r for r in rows if sum(r)<=i[0]},{r for r in rows if C-sum(r)<=i[1]}) for i in modes}
        for j in range(1,5):
            parts={tuple(int(k==l) for k in range(j) for l in range(j)):j}
            for k in range(1,j+1):
                for tags in product(range(k),repeat=j):
                    sig=tuple(int(a==b) for a in tags for b in tags)
                    parts[sig]=min(k,parts.get(sig,k))
            for scenario in combinations(modes,j):
                count+=1
                intervals=[set(range(a,C-d)) for a,d in scenario]
                if any(not f for f in intervals): price=None
                else:
                    price=max(len(t) for k in range(j+1) for t in combinations(intervals,k)
                        if all(x.isdisjoint(y) for x,y in combinations(t,2)))
                conflicts=tuple(bool(can[x][0]&can[y][1]) for x in scenario for y in scenario)
                truth=min((v for pair,v in parts.items() if not any(x and y for x,y in zip(pair,conflicts))),default=None)
                assert price==truth,(C,scenario,truth,price)
                ok+=truth is not None
    return dict(scenarios=count,feasible=ok,errors=0)
def windows():
    n=0
    for a,v in product(product(range(3),repeat=4),repeat=2):
        for q in range(4):
            Q=q
            for t in range(5):
                worst=max((q if i==0 else 0)+sum(a[i:t])-sum(v[i:t]) for i in range(t+1))
                assert Q==worst
                n+=1
                if t<4: Q=max(0,Q+a[t]-v[t])
    return dict(prefixes=n,errors=0)
def first():
    plans=list(product([None,0,1],repeat=2))
    count=0
    for obs in product(range(2),repeat=4):
        policies=set()
        def read(w,i):return obs[2*w+i]
        for trigger in product((0,1),repeat=2):
            policies.add(tuple(next((i for i in range(2) if trigger[read(w,i)]),None) for w in range(2)))
        for plan in plans:
            forbidden={read(w,i) for w,n in enumerate(plan) for i in range(2 if n is None else n)}
            needs={read(w,n) for w,n in enumerate(plan) if n!=None}
            assert (plan in policies)==not_intersects(needs,forbidden)
            count+=1
    return dict(finite_horizon_plans=count,errors=0)
def not_intersects(a,b):return not (a&b)
if __name__=='__main__':
    print(json.dumps(dict(leases=leases(),adaptive=adaptive(),regime_cost=modes(),
            windows=windows(),first=first()),indent=2))

