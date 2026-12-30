"""Compare direct legal-debit search and witness pair covering; no Lean imports."""
from functools import cache
from itertools import combinations,product
assert __debug__
@cache
def keep(f,C,t,h,r):
    # r remaining reference steps. With a zero row only a resting test can pass.
    if any(u==0 for u,a in C):return True
    if not r:return bool(C)
    if not t:return False
    D=[(u,a) for u,a in C if f[u]==f[t]]
    if not D:return False
    for d in range(1,min(u for u,a in D)+1):
        for c in range(min(a for u,a in D)+1):
            if d>t or c>h:return False
            if not keep(f,tuple((u-d,a-c) for u,a in D),t-d,h-c,r-1):return False
    return True
def pairs(f,C,t,h,r):
    if any(not u for u,a in C):return True
    P=[(u,v) for u,a in C for v,b in C if u<=t and u<=v and b<=h]
    for j in range(r):
        for L in combinations(range(1,t),j):
            if not any(all(f[u-i]==f[t-i]==f[v-i] for i in (0,)+L if i<u) for u,v in P):
                return False
    return True
U=list(product(range(1,5),range(2)))
tot=ok=0
for bits in product(range(2),repeat=4):
    f=(0,)+bits
    for mask in range(256):
        C=tuple(z for i,z in enumerate(U) if mask>>i&1)
        for t,h in U:
            for r in range(1,5):
                b=keep(f,C,t,h,r)
                assert b==pairs(f,C,t,h,r),(f,C,t,h,r)
                tot+=1;ok+=b
    keep.cache_clear()
print(f'{tot} comparisons: {ok} inherit, {tot-ok} separate, 0 discrepancies')
for n in range(1,101):
    u=n+1
    def read(x):return x%u==0 or sum(divmod(x,u))==u
    for i in range(n):
        assert [d for d in range(u) if read(u-d)!=read(u*(i+2)-d)]==[i+1]
print('5050 fan rows: singleton offsets verified')
# Independent union search for suites vs pooled mask. Replacement budgets
# include smaller, equal and larger times; paired harms alternate 0 and 1.
def rejected(f,u,h,L):
    return sum(1<<i for i,(t,j) in enumerate(U) if t<u or j<h or
               any(f[u-d]!=f[t-d] for d in (0,)+L))
suites=0
for bits in product(range(2),repeat=4):
    f=(0,)+bits
    for u,h in U:
        sets=[{rejected(f,u,h,L) for L in combinations(range(1,u),min(b,u-1))} for b in range(7)]
        for ks in product(range(3),repeat=3):
            split={0}
            for k in ks:split={a|b for a in split for b in sets[k]}
            def maximal(s):return {v for v in s if not any(v!=w and v|w==w for w in s)}
            assert maximal(split)==maximal(sets[sum(ks)]),(bits,u,h,ks)
            suites+=1
print(f'{suites} heterogeneous suite comparisons (maximal rejected subsets): 0 discrepancies')
for n in range(1,13):
    C=tuple((i+2,0) for i in range(n))
    f=tuple(int(x==1) for x in range(n+3))
    assert keep(f,C,n+2,0,n) and not keep(f,C,n+2,0,n+1)
print('12 reset boundaries verified')
# Independent worst-case search by debits only. One minimum harm (0/1)
# per occupied timer. Allow one timer beyond the proposed deadline.
best={(t,r):0 for t in range(1,5) for r in range(6)}
tried=0
for bits in product(range(2),repeat=5):
    f=(0,)+bits
    for state in product((-1,0,1),repeat=5):
        C=tuple((i+1,h) for i,h in enumerate(state) if h>=0)
        for t in range(1,5):
            for h in range(2):
                tried+=1
                first=next((i for i in range(6) if not keep(f,C,t,h,i+1)),None)
                if first is None:continue
                for r in range(len(C),6):best[t,r]=max(best[t,r],first)
    keep.cache_clear()
for (t,r),value in best.items():
    assert value==(t-1 if r>=t else min(r,max(0,t-2))),(t,r,value)
print(f'{tried} direct depth scans, {len(best)} worst-case boundaries verified')
for t in range(1,5):print('t =',t,':',[best[t,r] for r in range(6)])
# Matched instance: enumerate all read masks and independent restart
# allocations. No special-casing which target needs which offset.
def common(n):
    U=n+1
    def sensor(x):
        q,r=divmod(x,U)
        return (r!=0) and ((q+r==U)!=(r==1))
    candidates=[U*(i+2) for i in range(n)]
    def masks(C):
        result=[set() for _ in range(n+1)]
        for b in range(n+1):
            for J in combinations(range(1,U),b):
                def survives(t):
                    return any(all(sensor(x-d)==sensor(y-d)==sensor(t-d)
                        for d in (0,)+J if d<x)
                        for x,a in C for y,c in C if x<=t and x<=y and c==0)
                result[b].add(sum(1<<i for i,t in enumerate(candidates) if not survives(t)))
        return result
    goal=(1<<n)-1
    for C,eff in [([(U,0)],sum),([(x,int(x!=U)) for x in range(2,U+1)],max)]:
        R=masks(C)
        for ks in product(range(n+1),repeat=3):
            acc={0}
            for k in ks:
                acc={x|y for x in acc for y in R[k]}
            assert (goal in acc)==(eff(ks)>=n),(n,C,ks)
    return 2*(n+1)**3
print(sum(common(n) for n in range(1,8)),'same-instance schedules checked: 0 discrepancies')
