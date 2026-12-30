"""Exhaustive small instances + deterministic generated tests, CPU only.
The search uses both instantaneous register values and actual joint flips,
not Lean's transition toll, change score, alternating strategy, or cut formula.
"""
import itertools as it,random,json
from functools import lru_cache
import frontier as F

def options(pool,seen):
    # An adaptive node may choose a register and any deterministic one-bit map.
    raw=set(pool)
    if seen:
        for z,x,y,m,b in pool:
            if m:raw.add((z,x^1,y^1,m-1,b))
    for j,fun in it.product((1,2),((0,1),(1,0),(0,0),(1,1))):
        yield tuple(frozenset(v for v in raw if fun[v[j]]==o) for o in (0,1))

def start(rows):
    return frozenset((z,x,x^z,m,b) for z,m,b in rows for x in (0,1) if b)

@lru_cache(None)
def read(pool,seen,bits):
    if len({s[0] for s in pool})<=1:return True
    if bits==0:return False
    return any(all(read(q,True,bits-1) for q in k) for k in options(pool,seen))

def plan(rows,clock,H):
    gaps=tuple(c-(clock[i-1] if i else 0) for i,c in enumerate(clock))
    return go(start(rows),False,gaps,H)

@lru_cache(80000)
def go(pool,seen,gaps,H):
    if not pool:return True
    if not gaps or max(s[4] for s in pool)>len(gaps):return False
    k,*rest=gaps
    if k:
        # Extra reads need not inform a pulse (constant map, or ignore the result).
        return any(all(go(q,True,(k-1,*rest),H) for q in children) for children in options(pool,seen))
    for target in ((0,1,2) if H else (0,1)):
        after=set()
        for z,x,y,m,b in pool:
            left=b-int(target==2 or target==z)
            if left:after.add((z,x,y,m,left))
        if go(frozenset(after),seen,tuple(rest),H-int(target==2)):return True
    return False

def trace(x,a,q):
    z,s,extra,f,r=x
    u=0
    for i,v in enumerate(f):
        b=u+a*q+v
        u=max(0,b-r[i])
    return z,s,extra+b

def adaptive(s,n):
    if not n:return plan([(z,int(i==1),1) for i,z in s],(3,),0)
    return any(adaptive({(i//2 if i%2==a else 0,z) for i,z in s},n-1) for a in (0,1))

# Explicit run over all admissible transmitted words, not the recurrence.
def language(n,optional):
    return [w for k in (range(n+1) if optional else [n]) for w in it.product(range(2),repeat=k)]
def can_halt(s,words):
    for w in words:
        need=set()
        for i,b in s:
            for a in w:i=i//2 if i%2==a else 0
            if i==1:need.add(b)
        if len(need)<2:return True
    return False

def exercise():
    out={}
    def add(key,obs,expect,data):
        assert obs==expect,(key,obs,expect,data)
        out[key]=out.get(key,0)+1
    for a,b,t in it.product(range(4),range(4),range(10)):
        add('identification',read(start([(0,a,1),(1,b,1)]),False,t),t>=a+b+2,(a,b,t))
    types=list(it.product(range(2),range(2),range(1,3)))
    for n in range(4):
        for clk in it.combinations_with_replacement(range(5),n):
            for H in range(min(n+1,3)):
                for subset in range(1<<len(types)):
                    rows=[x for i,x in enumerate(types) if (subset>>i)&1]
                    add('all_small_pools',plan(rows,clk,H),F.check(rows,clk,H) is None,(rows,clk,H))
    rng=random.Random(317)
    for _ in range(1500):
        n=rng.randrange(1,6);H=rng.randrange(n+2)
        clk=sorted(rng.choices(range(7),k=n))
        rows=[(rng.randrange(2),rng.randrange(4),rng.randrange(n+1)) for _ in range(rng.randrange(1,8))]
        add('varied',plan(rows,clk,H),F.check(rows,clk,H) is None,(rows,clk,H))
    for a,b,v,mu,D,H in it.product(range(3),range(3),range(3),range(1,3),range(4),range(3)):
        c=F.cap(a,b,v,mu,D,H)
        for B in {c,c+1}:
            clk=[(i//mu+1)*v for i in range(mu*D)]
            add('service_threshold',plan([(0,a,B),(1,b,B)],clk,H),B<=c,(a,b,v,mu,D,H,B))
    for _ in range(800):
        n=rng.randrange(1,7);H=rng.randrange(n+1);alpha=rng.randrange(1,4)
        clk=sorted(rng.choices(range(7),k=n))
        def draw():
            t=rng.randrange(1,6)
            return (rng.randrange(2),rng.randrange(4),rng.randrange(2),
                  rng.choices(range(3),k=t),rng.choices(range(6),k=t))
        xs=[draw() for _ in range(rng.randrange(1,6))]
        m,cut=F.maximum(xs,alpha,clk,H)
        vals=[q for q in range(n+2) if plan([trace(x,alpha,q) for x in xs],clk,H)]
        add('uniform_pace',vals,list(range(m+1)) if m is not None else [],(xs,alpha,clk,H,cut))
    for n in range(3):
        sites=list(it.product(range(2**n,2**(n+1)),range(2)))
        for mask in range(1<<len(sites)):
            s=[x for j,x in enumerate(sites) if (mask>>j)&1]
            add('all_sharp_subsets',adaptive(s,n),len(s)<len(sites),(n,mask))
    for n in (3,4,5):
        s=set(it.product(range(2**n,2**(n+1)),range(2)))
        add('sharp_deletion',adaptive(s,n),False,n)
        for x in sorted(s):add('sharp_deletion',adaptive(s-{x},n),True,(n,x))
    for m in range(1,4):
        for case,limit in [(False,2*m),(True,3*m)]:
            rows=[(z,m if h==case else 0,m*(1+h)) for z,h in it.product(range(2),repeat=2)]
            for n in [limit-1,limit]:
                add('coupling',plan(rows,list(range(2,2+n)),0),n==limit,(m,case,n))
    for B,f in it.product(range(3,7),range(5)):
        c=[2*(i+1) for i in range(B)]
        add('feedback_private',plan([(0,0,B-1),(1,0,B)],c,1),True,(B,f))
        add('feedback_shared',plan([(0,f,B-1),(1,f,B-1)],c,0),f<3,(B,f))
    for optional in (False,True):
        for n in range(6):
            lo=1 if optional else 2**n
            hi=2**(n+1)
            universe=list(it.product(range(lo,hi),range(2)))
            words=language(n,optional)
            if n<=2:
                for mask in range(1<<len(universe)):
                    s=[x for j,x in enumerate(universe) if (mask>>j)&1]
                    add('dialogue_all_subsets',can_halt(s,words),len(s)<len(universe),(optional,n,mask))
            else:
                s=set(universe)
                add('dialogue_deletion',can_halt(s,words),False,(optional,n))
                for x in universe:
                    add('dialogue_deletion',can_halt(s-{x},words),True,(optional,n,x))
    # Fixed-depth failure but a strictly earlier successful stop.
    s=[(2,0),(2,1),(3,0),(3,1)]
    add('padding',can_halt(s,language(1,False)),False,s)
    add('padding',can_halt(s,language(1,True)),True,s)
    return dict(comparisons=out,total=sum(out.values()),mismatches=0,seed=317)
if __name__=='__main__':
    assert __debug__
    print(json.dumps(exercise(),indent=1))
