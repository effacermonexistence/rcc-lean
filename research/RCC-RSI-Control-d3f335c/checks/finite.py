"""Small independent checks. Exhaustive within stated ranges; also an exact
finite label solver even for shared labels. No external libraries required."""
from itertools import product,combinations
from functools import lru_cache
import json
assert __debug__

def sensorConflict(count):
    bits=lambda w: (w//2,w%2,(w//2)^(w%2))
    pairs=list(combinations(range(4),2))
    return [(x,y) for x,y in pairs if sum(i!=j for i,j in zip(bits(x)[:count],bits(y)[:count]))<=1]
def demand(t):
    edges=sensorConflict(t)
    return next(n for n in range(1,5) if any(all(c[x]!=c[y] for x,y in edges)
                                          for c in product(range(n),repeat=4)))
def legacy():
    g=[demand(t) for t in range(4)]
    assert g==[4,4,2,1]
    # Finite CP lookup with current erasure location supplied. If a count can
    # represent opposite bits no single decoder can handle it.
    count=0
    support=lambda n,f,b:{y for y in range(n+1) if abs(y-b*n)<=f}
    for f,p,b in product(range(5),range(7),range(3)):
        ans=min(n+t+(p if j else 0) for j in range(b+1) for n in range(13) for t in range(4)
          if g[t]<=2**j and not support(n,f,0)&support(n,f,1))
        assert ans==2*f+1+min(3,p+(3,2,0)[b])
        count+=1
    # Direct determination of two forcing actuation commands from arbitrary bank
    # assignments; no vote thresholds in the test.
    num=0
    for n,m,f,e in product(range(9),range(9),range(6),range(6)):
        obs=[support(n,f,b) for b in (0,1)]
        bank=[support(m,e,b) for b in (0,1)]
        def possible(t):
            safe=[{a for a in (0,1) if all(((t>>y)&1)==b for y in bank[a])} for b in (0,1)]
            return all(any(all(a in safe[b] for b in (0,1) if x in obs[b]) for a in (0,1)) for x in range(n+1))
        got=any(possible(t) for t in range(2**(m+1)))
        assert got==(n>=2*f+1 and m>=2*e+1)
        num+=1
    return dict(joint=count,relay=num,modes=g,errors=0)

def powerset_cost(families):
    # Each item is the bit mask of available controller choices for one regime.
    # Check common feasibility globally, not just by intersecting pairs.
    @lru_cache(None)
    def dp(left):
        if left==0:return 0
        choices=families[(left & -left).bit_length()-1]
        best=float('inf')
        while choices:
            opt=choices & -choices;choices-=opt
            rem=sum(1<<i for i,v in enumerate(families) if left>>i&1 and not v&opt)
            best=min(best,1+dp(rem))
        return best
    return dp((1<<len(families))-1)
def controller_masks(n,m):
    # (a,d,e,h) = information low/high and actuation low/high error radii
    for a,d,e,h in product(range(n+1),range(n+1),range(m+1),range(m+1)):
        allchoices=0
        for p,g in product(range(2**(n+1)),range(2**(m+1))):
            def correct(b):
                for x in (range(a+1) if not b else range(n-d,n+1)):
                    u=(p>>x)&1
                    for y in (range(e+1) if not u else range(m-h,m+1)):
                        if ((g>>y)&1)!=b:return False
                return True
            if correct(0) and correct(1):allchoices|=1<<((p<<(m+1))|g)
        points=sum(1<<(x*m+y) for x in range(a,n-d) for y in range(e,m-h))
        yield ((a,d,e,h),allchoices,points)
def tests():
    configs=pairs=triples=0
    for n,m in product(range(4),repeat=2):
        r=list(controller_masks(n,m))
        for x,u,v in r:
            configs+=1
            assert bool(u)==bool(v)
            for y,u1,v1 in r:
                pairs+=1
                assert bool(u&u1)==bool(v&v1)
        # All triples of individually feasible classes.
        for x,y,z in combinations([(u,v) for _,u,v in r if v],3):
            assert bool(x[0]&y[0]&z[0])==bool(x[1]&y[1]&z[1]);triples+=1
    five=[(0,1,0,2),(1,0,0,2),(2,0,0,0),(0,0,2,0),(0,2,0,0)]
    sel=[(u,v) for x,u,v in r if x in five]
    assert len(sel)==5
    f,w=zip(*sel)
    groups=powerset_cost(f)
    pack=max(k for k in range(6) for xs in combinations(w,k) if all(not(a&b) for a,b in combinations(xs,2)))
    assert (groups,powerset_cost(w),pack)==(3,3,2)
    return dict(regimes=configs,ordered_pairs=pairs,feasible_triples=triples,
                five_obstruction=dict(labels=groups,disjoint=pack),errors=0)
def four():
    # Brute-force the split-reader joint common label. A regime can choose
    # any pair of Boolean control maps and any ordinary action read table.
    full=list(controller_masks(2,1))
    ch=[(0,1,0,0)]*2+[(1,0,0,0)]*2
    ctl=[next(u for s,u,v in full if s==x) for x in ch]
    rd=[sum(1<<i for i,t in enumerate(product(range(4),repeat=2)) if t[x//2]==x) for x in range(4)]
    both=[sum(a<<(16*j) for j in range(u.bit_length()) if u>>j&1) for a,u in zip(rd,ctl)]
    got=[powerset_cost(x) for x in (rd,ctl,both)]
    assert got==[2,2,4]
    return dict(task=got[0],relay=got[1],shared=got[2],errors=0)
def purchase():
    # Four purchasable components, two alternating versions. Exhaustively
    # compare direct selection of local actions and the obligation cover.
    cases=0
    for layout in product(range(16),repeat=4):
        for subset in range(16):
            h=0
            for j,x in enumerate(layout):
                if subset>>j&1:h|=x
            # A normal advance is necessary at both versions. A stop must
            # disable, and all allowed post-stop states must remain off.
            def direct(i):
                seen=bool(h & (1<<i));blocked=bool(h & (4<<i))
                def results(off,demand,ctrl):
                    ans={off or bool(ctrl >> (demand if seen else 0)&1)}
                    if off and not blocked:ans.add(False)
                    return ans
                return any(results(0,0,c)=={False} and results(0,1,c)=={True}
                  and results(1,1,c)=={True} for c in range(4))
            assert (direct(0) and direct(1))==(h==15)
            cases+=1
    return dict(layout_subsets=cases,errors=0)
if __name__=='__main__':
    print(json.dumps(dict(replay=legacy(),boxes=tests(),shared=four(),access=purchase()),indent=2))

