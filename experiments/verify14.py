"""No network, training, model calls, or hidden labels. Python 3.9+."""
from itertools import product,combinations
from functools import lru_cache
from pathlib import Path
from math import comb,ceil
import sys,json
ROOT=Path(__file__).parent
if not __debug__:raise SystemExit("Run with assertions enabled")

def parts(n,k):
    if not n:
        yield ()
        return
    for p in parts(n-1,k):
        for x in range(min(k,2+max(p,default=-1))):
            yield p+(x,)

def demands(n,d):
    R=range(n)
    for j in (1,2):
        for A in combinations(R,j):
            for s in range(min(n-j,d)+1):
                for B in combinations([i for i in R if i not in A],s):
                    yield A,B

def hits(p,A,B):
    c=p[A[0]]
    return all(p[i]==c for i in A) and all(p[i]!=c for i in B)

def independent_check(n,d,k,w):
    for p in w:assert len(p)==n and len(set(p))<=k
    for a in range(n):
        for b in range(a,n):
            cells=[{i for i in range(n) if p[i]==p[a]} for p in w if p[b]==p[a]]
            outside=sorted(set(range(n))-{a,b})
            for j in range(1+min(d,len(outside))):
                for B in combinations(outside,j):
                    assert any(S.isdisjoint(B) for S in cells)

def opt(n,d,k):
    # Exact branch and bound. Keep just inclusion-maximal coverage vectors.
    ds=list(demands(n,d))
    mask={}
    for p in parts(n,k):
        h=sum(1<<i for i,(a,b) in enumerate(ds) if hits(p,a,b))
        if h:mask[h]=p
    options=[x for x in mask if not any(x!=y and x|y==y for y in mask)]
    order=sorted([[x for x in options if x>>i&1] for i in range(len(ds))],key=len)
    if order and not order[0]:return None
    def bits(x):return bin(x).count('1')
    pivots=sorted([(1<<i,[x for x in options if x>>i&1]) for i in range(len(ds))], key=lambda p:len(p[1]))
    @lru_cache(None)
    def solve(rem,budget):
        if not rem:return ()
        if not budget:return None
        taken=0; lo=0
        for bit,choices in pivots:
            if not bit&rem:continue
            if not lo:first=choices
            if not bit&taken:
                for z in choices:taken|=z
                lo+=1
                if lo>budget:return None
        if bits(rem)>budget*max(bits(x&rem) for x in options):return None
        for z in sorted(first,key=lambda s:-bits(s&rem)):
            r=solve(rem&~z,budget-1)
            if r is not None:return (mask[z],)+r
    for q in range(len(options)+1):
        w=solve((1<<len(ds))-1,q)
        if w is not None:
            independent_check(n,d,k,w)
            return w
    raise AssertionError("exhaustion")

def form(m,d,k):
    if not m:return 0
    if d==0 or m==1:return 1
    if k==1:return None
    if d==m-2 and m>=3:
        return ceil(comb(m,2)/(k-1)) if m>2*k else m-1+m%2
    if d>=m-1:
        if m>2*k:return ceil(comb(m+1,2)/(k-1))
        if m==2*k:return m-1+ceil(m/(k-1))
        return m
    return -1

def check_reduction():
    # Direct safe selector search, not the support formula.
    count=0
    for m in range(1,5):
        for B in product([0,1],repeat=m):
            for a,b in product(range(m),repeat=2):
                for p in parts(m,m):
                    guards=[p[z] for z in range(m) if B[z]]
                    def possible(hazards):
                        return any(g[p[a]] and not any(g[x] for x in hazards)
                                   for g in product([0,1],repeat=max(p)+1))
                    diff=possible(guards) and not possible(guards+[p[b]])
                    assert diff==hits(p,[a,b],[i for i in range(m) if B[i]])
                    count+=1
    return count

def code():
    # The dimension-10 cyclic/puncturing idea is classical, not a new code claim.
    s=[1,0,0,0,0]
    for i in range(26):s.append(s[i]^s[i+2])
    gen=[sum(s[(i*d+j)%31]<<i for i in range(30)) for d in (1,3) for j in range(5)]
    words=[0]
    for row in gen:words.extend([w^row for w in words])
    assert len(set(words))==1024
    for x,y in combinations(words[1:],2):assert x&y
    # Independent, nonlinear verification. For each pair, intersect the
    # agreement-side columns and check that ONLY the pair survives.
    full=(1<<1000)-1
    cols=[sum(1<<i for i,x in enumerate(words[:1000]) if (x>>j)&1) for j in range(30)]
    sides=[[c if x>>j&1 else full^c for j,c in enumerate(cols)] for x in words[:1000]]
    for i in range(1000):
        for j in range(i,1000):
            keep=full
            for x,y in zip(sides[i],sides[j]):
                if x==y:keep&=x
            assert keep==(1<<i)|(1<<j)
    return [format(x,'030b') for x in gen]

def bounds():
    U=[1,2]
    for n in range(2,19):
        i=n//2;j=n-i
        A=2**i;B=2**j
        U.append(max(min(B-y,U[j]*x)+min(A-x,U[i]*y)
                     for x in range(A+1) for y in range(B+1)))
    assert U[18]==998
    N=(1000+comb(1000,2))*1001
    assert N*3**69>=4**69 and N*3**70<4**70
    assert comb(12,6)<999<=comb(13,6)
    return U

def advice(fan):
    w=1
    for f in fan[::-1]:w=(w*f+1)//2
    return w

def direct(fan,k):
    # Direct finite allocations over unequal quotas.
    if not fan:return k>0
    if not k:return False
    def place(left,u):
        if not left:return True
        return any(direct(fan[1:],i) and place(left-1,u-i) for i in range(1,u+1))
    return place(fan[0],2*k)

def deadlines():
    for n in range(5):
        for b in product((1,2,3),repeat=n):
            w=advice(b)
            if w<=5:
                assert direct(b,w) and not direct(b,w-1)
    p=1;f=[];rows=[]
    for i in range(1,4097):
        f.append(3 if 3*p<=2**i else 1)
        p*=f[-1]
        assert p<=2**i<=3*p
        if i in (4,5,8,16,64,256,1024,4096):
            u=advice(f)
            assert i<(6*u+1)*(3*u).bit_length()
            rows.append([i,u,(u-1).bit_length()])
    for z in product(range(-2,3),repeat=6):
        w=0
        for i,x in enumerate(z,1):
            w=max(0,w+x)
            assert w==max(sum(z[j:i]) for j in range(i+1))
    return rows

def run():
    tests=[]
    for n in range(7):
        for d in range(max(1,n)):
            for k in range(1,max(2,n)+1):
                if n==6 and d in (1,2,3) and k>=3:continue
                w=opt(n,d,k)
                q=len(w) if w is not None else None
                t=form(n,d,k)
                assert t==-1 or q==t,(n,d,k,q,t)
                tests.append(dict(m=n,d=d,k=k,q=q,witness=w))
    stats=dict(exact=tests,realizations=check_reduction(),upper_bounds=bounds(),basis=code(),deadline=deadlines())
    txt=json.dumps(stats,separators=(',',':'))+'\n'
    f=ROOT/'certificates.json'
    if sys.argv[1:]==['--create']:
        with f.open('x') as fp:fp.write(txt)
    assert txt==f.read_text()
    print('Small exact searches:',len(tests),'realizations:',stats['realizations'],'1000 words / 500500 cell intersections: OK')
    print('Split bound:',stats['upper_bounds'],'deadline (depth, slots, bits):',stats['deadline'])
if __name__=='__main__':run()
