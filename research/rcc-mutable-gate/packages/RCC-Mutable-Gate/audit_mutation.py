"""Independent finite oracles for changing ports. Stdlib only; no network."""
from itertools import combinations, product
from functools import lru_cache
import json
from check import require
from cuts import test, mixed_free

def bundles(values):
    t=tuple(values)
    return (c for j in range(len(t)+1) for c in combinations(t,j))

def minimal(rows):
    r=set(rows)
    return frozenset(x for x in r if not any(y<x for y in r))

# Work backwards, unioning common resources across different branches.
# options[x] consists of (resource set, successor set) pairs.
def inverse(options):
    cur=[{frozenset()} for _ in options]
    for k in range(len(options)+1):
        new=[]
        for row in options:
            req=[]
            for needs,ys in row:
                if not ys:continue
                for q in product(*(cur[y] for y in ys)):
                    req.append(needs.union(*q))
            new.append(minimal(req))
        if cur==new:return new,k
        cur=new
    raise ValueError('failed to converge')

def direct(options,stock,s):
    # Enumerate stationary implementations and actually walk the induced graph.
    for q in product(*options):
        pending=[s];seen=set()
        while pending:
            x=pending.pop()
            if x in seen:continue
            seen.add(x)
            nodes,nxt=q[x]
            if not nodes<=stock or not nxt:break
            pending.extend(nxt)
        else:return True
    return False

def graph_audit():
    # Two distinguishable choices per state, requiring resource a or b.
    # A transition mask 00 denotes a dead end, NOT a free win.
    def option(i,m):return frozenset([i]),tuple(j for j in range(2) if m&(1<<j))
    rows=total=good=0
    for a,b,c,d in product(range(4),repeat=4):
        opts=[[option(0,a),option(1,b)],[option(0,c),option(1,d)]]
        f,steps=inverse(opts)
        rows+=1
        for stock in bundles([0,1]):
            for x in range(2):
                actual=direct(opts,set(stock),x)
                require(actual==any(p<=set(stock) for p in f[x]),(opts,stock,x))
                total+=1;good+=actual
    return dict(systems=rows,decisions=total,viable=good)

def fuse(n,destructive):
    # A belief is a bit mask on (truth, location) worlds. Enumerate every
    # possible legal next binary test; no n+1 formula for pruning.
    worlds=list(product(range(2),range(-1,n)))
    targets=[(b,b^(j>=0)) for b,j in worlds]
    tests=[sum(1<<i for i,x in enumerate(targets) if x[k]) for k in (0,1)]
    tests+=[sum(1<<i for i,(b,t) in enumerate(worlds) if t==k) for k in range(n)]
    def solve(dim):
        @lru_cache(None)
        def rec(belief,stock):
            if len({targets[i][dim] if dim!=2 else targets[i] for i in range(len(worlds)) if belief>>i&1})<=1:return 0
            best=10**6
            for j,t in enumerate(tests):
                if not stock>>j&1:continue
                nxt=0 if destructive and j<2 else stock^(1<<j)
                best=min(best,1+max(rec(belief&t,nxt),rec(belief&~t,nxt)))
            return best
        return rec((1<<len(worlds))-1,(1<<len(tests))-1)
    return [solve(d) for d in (0,1,2)]

def boards():
    rows=good=0
    for n in range(5):
        for x,y in product(range(1<<n),repeat=2):
            for e in range(n+1):
                escaped=any(loss.bit_count()<=e and (not x&~loss or not y&~loss) for loss in range(1<<n))
                check=min(x.bit_count(),y.bit_count())>e
                require(escaped!=check,(x,y,e))
                rows+=1;good+=check
    return dict(cases=rows,reserved=good)

def biclique(cols,n,left,b,h,r):
    # Dual implementation: fix right vertices first. Choose top k eligible rows.
    L,R=range(left),range(left,n)
    for U,V in ((L,R),(R,L)):
        for x in U:
            alpha={y:sum(c[x]==c[y] for c in cols) for y in V}
            if any(len(cols)-w<2*b+h+1 for w in alpha.values()):return False
            for pivot in V:
                for q in range(min(b,len(cols))+1):
                    for sites in combinations(cols,q):
                        a=sorted((alpha[y] for y in V if y!=pivot and all(c[y]==c[pivot] for c in sites)),reverse=True)
                        gross=b+h+alpha[pivot]+q
                        for k,c in enumerate(a,1):
                            if k*r>b:break
                            gross+=c
                            if len(cols)+k*r<=gross:return False
    # At r=0 test Hall matching directly by assigning every separating site.
    if r==0:
        for l in bundles(L):
            if len(l)<2:continue
            for v in bundles(R):
                if len(v)<2:continue
                pool={(b,b,h)}
                for c in cols:
                    g={c[j] for j in l};t={c[j] for j in v}
                    if g&t:continue
                    nxt=set()
                    for a,d,k in pool:
                        if k:nxt.add((a,d,k-1))
                        if a and len(g)==1:nxt.add((a-1,d,k))
                        if d and len(t)==1:nxt.add((a,d-1,k))
                    pool=nxt
                if pool:return False
    return True

def cuts_audit():
    from census import partitions
    from random import Random
    gen=Random(72418)
    rows=ok=0
    for n,left in ((4,1),(5,2),(6,3),(7,3)):
        allowed=[c for c in partitions(n) if mixed_free([c],n,left)]
        for b,h in product(range(4),range(2)):
            for j in range(24):
                cols=gen.choices(allowed,k=2*b+h+1+j%5)
                old=test(cols,n,left,b,h)['reads']
                for r in range(b+2):
                    v=biclique(cols,n,left,b,h,r)
                    require(v==(old is not None and old<=2*b+h+1+r),(cols,b,h,r,old))
                    rows+=1;ok+=v
    return dict(inputs=768,thresholds=rows,passable=ok)

def verify(out):
    gap=[]
    for n in range(11):
        d=fuse(n,True);s=fuse(n,False)
        require(d==[1,1,n+1] and s==[1,1,min(2,n+1)],(n,d,s))
        gap.append(dict(n=n,destructive=d,persistent=s))
    report=dict(graph=graph_audit(),boards=boards(),cost=cuts_audit(),gap=gap)
    (out/'mutation.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    for k,v in report.items():
        if k!='gap':print('Mutable',k,v)
    print('Fuse: 0..10, destructive vs persistent, 66 optima, mismatches 0')

    from design import MODES,audit,check,sample,solve,COST
    fixtures=[audit(mode) for mode in MODES]
    require([x['feasible'] for x in fixtures]==[20,23]+[0]*7,'policy count')
    require([[x['price'] for x in o['minimal']] for o in fixtures[:2]]==[[5,6],[4,5,6]],'costs')
    t=fixtures[0]['minimal'][0]
    bad=t['plans'][1]['branches']['00']
    import copy
    altered=copy.deepcopy(t['plans'])
    altered[1]['branches']['00']['command']=(0,0)
    require(bad['command']!=(0,0) and not check(sample('normal'),set(t['panel']),altered),'stale decoder')
    # Hidden nondeterminism: alias the two physical versions while observing.
    D=sample('normal')
    orig=D['see']
    def both(w,i):
        yield from orig(w,i)
        yield from orig((1-w[0],*w[1:]),i)
    D['see']=both
    require(not solve(D,set(COST))[0],'blind version change')
    (out/'design.json').write_text(json.dumps(fixtures,indent=2,sort_keys=True)+'\n')
    print('Inverse fixtures: 9 x 128 panels; feasible 20 / 23 / 0 x 7; wrong decoder and unannounced switch rejected')

