"""Finite architecture checks. No kernel observations are used as oracle labels."""
from itertools import combinations,product
import json,sys,random
from pathlib import Path
def check(a,e):
    if not a:raise ValueError(e)

def choose(n,k):return [v for v in range(1<<n) if v.bit_count()<=k]
def topologies():
    edges=[(x,y) for x in range(8) for y in range(8) if x&y==x]
    laws=[f for f in range(256) if all((f>>x&1)<=(f>>y&1) for x,y in edges)]
    check(len(laws)==20,laws)
    counts=[0,0,0,0];strict=0
    for p,n in product(range(256),repeat=2):
        possible=any(l&p==p and not l&n for l in laws)
        # Does a hardware panel separate all positive-negative pairs?
        bad=[x&~y for x in range(8) if (p>>x)&1 for y in range(8) if (n>>y)&1]
        check(possible==(0 not in bad),(p,n))
        strict+=not possible and not(p&n)
        if possible:
            best=min(q.bit_count() for q in range(8) if all(q&b for b in bad))
            counts[best]+=1
    return dict(pairs=65536,monotone_laws=len(laws),min_panel_histogram=counts,
                arbitrary_but_not_monotone=strict)

def cost_test():
    rng=random.Random(312457);seen=0;ok=0;unsafe_unions=0
    # Test joint installation under A/B, concurrent, retired and mixed rows.
    for _ in range(1600):
        banks=[sorted(rng.sample(range(1,32),rng.randrange(1,5))) for e in range(5)]
        weights=[rng.randrange(1,7) for _ in range(5)]
        def price(t):return sum(w for i,w in enumerate(weights) if t>>i&1)
        def fires(t,k):return any(t&u==u for u in banks[k])
        direct=min((price(t) for t in range(32)
            if all(fires(t,k)==(k<3) for k in range(5))),default=None)
        best=None
        for a,b,c in product(*banks[:3]):
            t=a|b|c
            if fires(t,3) or fires(t,4):
                if all(not fires(u,3) and not fires(u,4) for u in (a,b,c)):unsafe_unions+=1
                continue
            if best is None or price(t)<best:best=price(t)
        check(best==direct,(banks,weights,best,direct));seen+=1;ok+=best is not None
    return dict(compared=seen,viable=ok,unsafe_union_tuples=unsafe_unions)

def scores():
    tested=feasible=0;comparisons=0;unshared=0
    for n in range(1,9):
        allm=(1<<n)-1
        cases={}
        for r,f in product(range(2),range(3)):
            active=set(choose(n,r))
            for w in range(4):
                for e in range(2):
                    covered={v|b for v in active for b in choose(n,e)}
                    K=r+f*w+e
                    check(covered==set(choose(n,K)),(n,r,f,w,e))
                    for d in range(n+1):
                        positives={allm^b for b in choose(n,d)}
                        no_collision=not (positives & covered)
                        check(no_collision==(d+K<n),'min')
                        # Full threshold range by direct mask enumeration.
                        ok=[q for q in range(n+2) if all(x.bit_count()>=q for x in positives)
                            and all(y.bit_count()<q for y in covered)]
                        check(ok==list(range(K+1,n-d+1)),(n,d,r,f,w,e))
                        tested+=1;feasible+=no_collision
                        if no_collision:cases[d,K]=positives,covered
                active={s|t for s in active for t in choose(n,f)}
        for ((d,k),(p,v)),((a,b),(q,t)) in product(cases.items(),repeat=2):
            together=not ((p|q)&(v|t))
            check(together==(max(d,a)+max(k,b)<n),'cross')
            comparisons+=1;unshared+=not together
    return dict(parameters=tested,feasible=feasible,revision_pairs=comparisons,hidden_conflicts=unshared)

def swap_test():
    # States 0,1: none pending; 2,3: retirement pending. Commands grant/stop.
    # Each variant index may be selected adversarially at EVERY step.
    # Plant includes the successor semantics for either actual outcome.
    rng=random.Random(9301);fw=ideal=live=all_out=0
    for _ in range(1024):
        env={};cols={}
        for s,i,a in product(range(4),range(2),range(2)):
            k=s,i,a
            bit=s<2 and not i
            # Give the experiment both persistent and transient modes.
            next0=rng.randrange(4)
            next1=rng.randrange(2)
            env[k]=(next0,next1,bit)
            cols[k]=rng.randrange(4)
        def run(law):
            root=(0,2);seen={root};todo=[root];needed={}
            while todo:
                s,t=todo.pop()
                if s>=2 and t==0:return False,needed
                for i,a in product(range(2),repeat=2):
                    k=s,i,a
                    y,z,b=env[k]
                    j=cols[k]
                    u=b if law is None else bool(law>>j&1)
                    if u!=b:return False,needed
                    needed.setdefault(j,set()).add(b)
                    q=z if u else y
                    tick=t-1 if s>=2 and q>=2 else 2
                    if (q,tick) not in seen:
                        seen.add((q,tick));todo.append((q,tick))
            return True,needed
        ok,need=run(None);ideal+=ok
        for m in range(16):
            a,_=run(m)
            b=ok and all(tags=={bool(m>>j&1)} for j,tags in need.items())
            check(a==b,(need,m))
            fw+=1;live+=a
        all_out+=1
    return dict(plants=all_out,ideal_viable=ideal,comparisons=fw,viable=live)

def test(out):
    report=dict(separation=topologies(),installation=cost_test(),ages=scores(),dynamic=swap_test())
    (out/'oracle.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    for name,row in report.items():print(name,row,flush=True)

if __name__=='__main__':test(Path(sys.argv[1]))
