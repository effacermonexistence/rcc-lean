"""Exact finite search (exponential). Binary packets. Schedules are public and fixed."""
from functools import lru_cache
from itertools import combinations, product
from math import prod
def words(w):return tuple(product(*(range(b) for b in w)))
def ceil(n,m):return (n+m-1)//m

@lru_cache(None)
def families(w,M):
    size=prod(w)
    if size>9 or M>9:raise ValueError("outside small-window implementation")
    full=(1<<size)-1
    # Drop empty, duplicate and included cells. Practical for small pending windows.
    def visit(row,after,covered):
        if covered==full:yield row
        if len(row)>=M:return
        for s in range(after,full+1):
            if any((s & p)==p for p in row):continue
            yield from visit(row+(s,),s+1,covered|s)
    return tuple(visit((),1,0))
@lru_cache(None)
def span(cell,w,z):
    ix={p:j for j,p in enumerate(words(w[1:]+(z,)))}
    goals=[0]*w[0]
    for i,p in enumerate(words(w)):
        if cell>>i & 1:
            for j in range(z):
                goals[p[0]] |= 1<<ix[p[1:]+(j,)]
    return tuple(goals)
@lru_cache(None)
def cover(G):
    d={0:0}
    for s in G:
        for y,c in list(d.items()):
            d[s|y]=min(d.get(s|y,len(G)+1),c+1)
    return d
@lru_cache(None)
def price(goal,G):
    return min(v for mask,v in cover(G).items() if goal & mask==goal)
@lru_cache(None)
def cost(F,G,w,z):
    return max(sum(price(goal,G) for goal in span(cell,w,z)) for cell in F)
def trial(B,R,K,M,L):
    assert min(K,M)>0 and len(B)>=len(R)+L
    if L==0:return all(b<=r for b,r in zip(B,R))
    reach=families(B[:L],min(K,M))
    for t,r in enumerate(R):
        reach=tuple(G for G in families(B[t+1:t+1+L],M)
                 if any(cost(F,G,B[t:t+L],B[t+L])<=r for F in reach))
        if not reach:return False
    return True
def scalar(B,R,K,M):
    f=min(B[0],K,M)
    for t,r in enumerate(R):
        f=min(M,B[t+1],r//ceil(B[t],f))
        if not f:return False
    return True
def fan(N):
    q=1
    for j in range(1,N+1):
        b=3 if q*3<=2**j else 1
        yield b
        q*=b

# Compute reachable graph and greatest sure-safe fixed point.
# T(s,a): iterable (public letter, due answer, next private summary).
def safety(T,B):
    B=frozenset(B)
    def valid(C):
        for p in product(*(T[s] for s in sorted(C))):
            ans={}; children={}
            ok=True
            for s,a in zip(sorted(C),p):
                if not T[s][a]:ok=False;break
                for o,y,t in T[s][a]:
                    if o in ans and ans[o]!=y:ok=False;break
                    ans[o]=y
                    children.setdefault(o,set()).add(t)
                if not ok:break
            if ok:yield (p,ans,{o:frozenset(c) for o,c in children.items()})
    todo={B}; graph={}
    while todo:
        C=todo.pop()
        graph[C]=list(valid(C))
        for _,_,ch in graph[C]:
            todo.update(v for v in ch.values() if v not in graph)
    ranks={}; R=set(graph);n=0
    while True:
        n+=1
        cert={C:next((m for m in graph[C] if all(v in R for v in m[2].values())),None) for C in R}
        lost={C for C in R if cert[C] is None}
        if not lost:break
        ranks.update({C:n for C in lost});R-=lost
    for C in R:
        assert cert[C] in graph[C] and all(v in R for v in cert[C][2].values())
    for C,n in ranks.items():
        assert all(any(ranks.get(v,n)>=1 and ranks.get(v,n)<n for v in ch.values()) for _,_,ch in graph[C])
    return B in R,ranks.get(B),cert

def pipeline(delay,grace):
    # new bit x every step. In grace=1 case first answer is a special star,
    # then answer predecessor. Channel is either immediate or one packet late.
    T={}
    for prev,cur,old in product((-1,0,1),(0,1),(-1,0,1)):
        T[prev,cur,old]={msg:[(old if delay else msg,prev if grace else cur,(cur,x,msg))
                              for x in (0,1)] for msg in (0,1)}
    return safety(T,[(-1,x,-1) for x in (0,1)])[:2]
def main():
    n=0;hits=0
    for b in product((1,2,3),repeat=5):
        for r in product((1,2,4),repeat=4):
            for K,M in product((1,2,3),repeat=2):
                u=trial(b,r,K,M,1)
                assert u==scalar(b,r,K,M)
                hits+=u;n+=1
    print('one-preview, general families vs scalar:',n,'comparisons;',hits,'feasible')
    B=tuple(fan(30))
    assert B[:3]==(1,3,1)
    for h in range(24):
        for M in (1,2):
            r=tuple(2 if j==h and B[j]==3 else 16 for j in range(25))
            assert trial(B,r,1,M,1)==(M==2 or B[h]==1)
    print('single-starved-site test: all 48 horizon checks passed')
    print('current allowed vs one preview, (2,2):',trial(B,(2,2),1,2,0),trial(B,(2,2),1,2,1))
    assert not trial(B,(2,2),1,2,0) and trial(B,(2,2),1,2,1)
    obs=[pipeline(d,g) for d,g in product((0,1),repeat=2)]
    assert obs==[(True,None),(True,None),(False,1),(True,None)]
    print('immediate/no slack, immediate/grace, late/no slack, late/grace:',obs)
    one={0:{0:[(0,0,1)]},1:{0:[(0,0,2)]},2:{0:[(0,0,2),(0,1,2)]}}
    assert safety(one,[0])[:2]==(False,3)
    print('first unavoidable failure after two forced successes: 3')
    for n in range(1,501):
        w=prod(fan(n))
        h=2*sum(1 for b in fan(n) if b==3)
        assert (1<<n)//w in (1,2) and w*w==3**h and 5*n<=4*(h+2)
    print('bill properties n=1..500 OK')
if __name__=='__main__':main()
