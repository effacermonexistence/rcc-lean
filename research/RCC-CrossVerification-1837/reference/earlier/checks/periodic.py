"""Infinite success certificates. Exact; very expensive for large preview L.
No fixed horizon or floating-point rounding in the decision step."""
from itertools import count,product
from functools import lru_cache
from online import families, cost, fan

@lru_cache(None)
def floor_alpha(n):
    if n<0:return -1-floor_alpha(-n)
    m=3;k=0
    while m<=1<<n:
        k+=1
        m*=3
    return k

@lru_cache(None)
def patterns(n):
    # Steps at every left endpoint of the n-symbol cylinder partition.
    w=set()
    for x in range(n+1):
        w.add(tuple(3 if floor_alpha(i+1-x)!=floor_alpha(i-x) else 1 for i in range(n)))
    assert len(w)==n+1
    return w

def letters(B,h,L,C,offset=0):
    return tuple((B[t:t+L+1],C[(t+offset)%len(C)]) for t in range(h))

@lru_cache(None)
def returns(u,L,C):
    n=len(u)
    for g in (2**s for s in count()):
        # Starting one position after a hit, the next hit starts
        # at one of the first g positions of every shifted word.
        for b in patterns(n+g-1+L):
            if any(not any(w[i:i+n]==u for i in range(g))
                   for w in (letters(b,n+g-1,L,C,phase) for phase in range(len(C)))):break
        else:break
    V=set()
    for b in patterns(n+g+L):
        for phase in range(len(C)):
            w=letters(b,n+g,L,C,phase)
            if w[:n]==u:
                j=next(i for i in range(1,g+1) if w[i:i+n]==u)
                V.add(w[n:n+j])
    assert V
    return V

@lru_cache(None)
def step(F,B,c,M):
    ans=set()
    for G in families(B[1:],M):
        if cost(F,G,B[:-1],B[-1]) <= 1<<min(c,(3*M).bit_length()):
            ans.add(G)
    return frozenset(ans)

def drive(S,w,M):
    for B,c in w:
        S=frozenset(G for F in S for G in step(F,B,c,M))
        if not S:break
    return S

def solve(L,K,M,C,start=()):
    # start and the repeating period C contain bit counts.
    assert K>=1 and M>=1 and C and min(start+C)>=0
    if L==0:
        ok=all(1<<c>=b for b,c in zip(fan(len(start)),start)) and min(C)>=2
        return (ok,0,())
    b=tuple(fan(len(start)+L))
    reach=families(b[:L],min(K,M))
    if start:reach=drive(reach,letters(b,len(start),L,start),M)
    if not reach:return (False,0,())
    # Cheap failure screen only: NEVER infer success from this test.
    b=tuple(fan(len(start)+100+L))[len(start):]
    now=reach
    for n,symbol in enumerate(letters(b,100,L,C),1):
        now=drive(now,(symbol,),M)
        if not now:return (False,n,())
    for n in count(1):
        b=tuple(fan(len(start)+L+n))[len(start):]
        u=letters(b,n,L,C)
        if not drive(reach,u,M):return (False,n,())
        image={drive([f],u,M) for f in families(b[:L],M)}-{frozenset()}
        V=returns(u,L,C)
        if all(drive(row,v,M) for row in image for v in V):
            return (True,n,tuple(sorted(len(v) for v in V)))

if __name__=='__main__':
    B=tuple(fan(300))
    for n in range(1,21):
        assert patterns(n)=={B[t:t+n] for t in range(280)}
    ct=0
    for p in (1,2,3):
        for c in product((0,1,2,3),repeat=p):
            for M in (1,2,3):
                actual,h,V=solve(1,1,M,c)
                # Full ternary pairs occur in each periodic phase, so
                # 1-bit packets sometimes fail even after a unary step.
                if M==1:assert actual==(min(c)>=2)
                if min(c)>=2:assert actual
                if sum(c)<=len(c):assert not actual
                ct+=1
    print('Infinite calendar L=1 decision checks',ct)
    for L,K,M,c,t in [(1,1,2,(2,1),()),(1,1,3,(2,2),(1,1)),
                      (1,1,1,(2,2),(1,1)),(2,1,1,(2,1),()),
                      (2,1,2,(2,1),()),(2,1,2,(1,1),()),(2,1,2,(2,),(0,1)),
                      (2,2,2,(2,),(0,1))]:
        print('L K M period initial -> feasible, prefix length past transient, return lengths:',L,K,M,c,t,solve(L,K,M,c,t))

def pareto(L,C,start=(),maxM=None):
    """Pareto-minimal pairs; None = theoretical cap. For small instances only."""
    from math import prod
    if L==0:
        return [(1,1)] if solve(0,1,1,C,start)[0] else []
    m=max(prod(w) for w in patterns(L))
    if m>9:raise ValueError("outside small-window implementation")
    upper=(1<<m)-1
    if maxM is not None: upper=min(maxM,upper)
    out=[]
    for K in range(1,prod(fan(L))+1):
        for M in range(1,upper+1):
            if solve(L,K,M,C,start)[0]:
                out.append((K,M))
                upper=M-1
                break
    return out
if __name__=='__main__':
    for c,t,expected in [((2,1),(),[(1,2)]),((1,),(),[]),((2,),(0,1),[]),((2,),(),[(1,1)])]:
        ans=pareto(1,c,t)
        print('Pareto L=1:',c,t,ans)
        assert ans==expected
    # Even at K=1, no M suffices for the following first two packets:
    # they contain only two distinguishable records for three trits.
    assert pareto(2,(2,),(0,1),2)==[(2,2)]
    print('Pareto L=2 (0,1,2,2,...): [(2,2)] plus counting obstruction for K=1')
