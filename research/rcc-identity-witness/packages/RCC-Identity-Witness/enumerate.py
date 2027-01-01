"""Independent finite checks using open-loop transcripts and maximal success sets."""
from pathlib import Path
import csv,itertools as it,functools,math,json
def require(ok,why):
    if not ok:raise ValueError(why)
settings=[(1,1),(1,3),(2,1),(2,2),(2,3),(2,4),(3,1),(3,2),(3,3),(4,1),(4,2)]
def model(kind,r,d):
    # For each possible choice sequence, construct the whole output word
    # and the final desired bit directly, not by executing Lean transitions.
    asks=range(r)
    cases=list(it.product(it.product(asks,repeat=d-int(kind==2)),
                               range(r+1) if kind==2 else range(2)))
    def response(case,word):
        a,mark=case
        mismatch=next((i for i,(x,q) in enumerate(zip(a,word)) if x!=q),None)
        if kind==2:
            truth=int(mark==0)
            if mismatch is None:
                return (0,)*(d-1)+(int(mark==0 or mark==word[-1]+1),),truth
            return (0,)*mismatch+(1,)+(truth,)*(d-mismatch-1),truth
        wrong=tuple(int(x!=q) for x,q in zip(a,word))
        if kind==3:
            return tuple(mark+1 if b else 0 for b in wrong),mark
        return wrong,int(not any(wrong) and mark==1)
    def maximal(rows):
        best=[]
        for candidate in sorted(set(rows),key=lambda x:(-x.bit_count(),x)):
            if not any(candidate&x==candidate for x in best):best.append(candidate)
        return tuple(best)
    # Synthesize all maximal subsets for which some single plan succeeds.
    # A subtree choice is shared by all worlds with the same reply history.
    def frontier(word,ids):
        if len(word)==d:
            return maximal(sum(1<<i for i in ids if response(cases[i],word)[1]==v) for v in (0,1))
        results=set()
        for q in asks:
            prefix=word+(q,)
            dummy=prefix+(0,)*(d-len(prefix))
            groups={}
            for i in ids:
                outcome=response(cases[i],dummy)[0][len(word)]
                groups.setdefault(outcome,[]).append(i)
            ways=[frontier(prefix,tuple(g)) for g in groups.values()]
            results.update(sum(w) for w in it.product(*ways))
        return maximal(results)
    n=len(cases)
    return n,frontier((),tuple(range(n)))

def census(r,m):
    # Every one-question reply table, each table absent or labeled 0/1.
    # Enumerate all possible decisions rather than applying an obstruction rule.
    tables=list(it.product(range(m),repeat=r))
    n=len(tables)
    funcs={sum((1<<i) for i,t in enumerate(tables) if decisions[t[q]])
           for q in range(r) for decisions in it.product(range(2),repeat=m)}
    @functools.lru_cache(None)
    def impossible(mask,pos):return all(f&mask!=pos for f in funcs)
    dist={};bad=0
    for sample in it.product((0,1,2),repeat=n):
        mask=sum(1<<i for i,v in enumerate(sample) if v)
        yes=sum(1<<i for i,v in enumerate(sample) if v==2)
        if not impossible(mask,yes):continue
        bad+=1
        if all(not impossible(mask^(1<<i),yes&~(1<<i)) for i,v in enumerate(sample) if v):
            k=mask.bit_count()
            dist[str(k)]=dist.get(str(k),0)+1
    return dict(questions=r,replies=m,partial_samples=3**n,functions=len(funcs),
                unrealizable=bad,minimal_by_size=dist)
def verify(b,out):
    nb=0;log=[]
    with (b/'runs.csv').open() as f:
        records=iter(csv.reader(f))
        for r,d in settings:
            for kind in [2,3,4]:
                n,frontier=model(kind,r,d)
                full=(1<<n)-1
                expected=(r+1)*r**(d-1) if kind==2 else 2*r**d
                require(n==expected,(r,d,kind,n))
                require(set(frontier)=={full^(1<<i) for i in range(n)},'not minimal')
                selected=range(full+1) if n<=12 else [0,full]+[full^(1<<i) for i in range(n)]
                for mask in selected:
                    ans=any(z&mask==mask for z in frontier)
                    row=tuple(map(int,next(records)))
                    require(row==(kind,r,d,n,mask,int(ans)),row)
                    nb+=1
                log.append(dict(kind=kind,r=r,d=d,n=n,maximal_solvable=len(frontier),
                                masks_compared=len(selected)))
        require(next(records,None) is None,'extra rows')
    require(nb==9930,'row count')
    runs=[census(*p) for p in [(2,2),(3,2),(2,3)]]
    for z,mx in zip(runs,[3,4,4],strict=True):
        require(max(map(int,z['minimal_by_size']))==mx,z)
    data=dict(comparisons=nb,disagreements=0,grids=log,one_query=runs,
              partial_samples=sum(z['partial_samples'] for z in runs))
    (out/'finite.json').write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
    print('Cross-check:',nb,'rows, 0 discrepancies;',len(log),'minimal full cohorts')
    print('Additional one-query census:',data['partial_samples'],'partial samples; maxima 3,4,4')
if __name__=='__main__':
    import sys
    verify(Path(sys.argv[1]),Path(sys.argv[2]))
