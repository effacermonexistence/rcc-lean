"""Small-instance verifier via explicit expansion. No import of the inverse solver."""
from functools import lru_cache
from itertools import combinations,product
from pathlib import Path
import json,sys

def check(ok, reason):
    if not ok:raise ValueError(reason)

def audit(data,answer,limit=30000):
    # Materialize entire damaged answer sheets from the ideal rows, then ask
    # ordinary deterministic questions of a fixed hidden sheet.
    S=data['sensors']; n=len(S)
    names=[s['id'] for s in S]
    actions=[set(a) for a in data['actions']]
    alph=[[('symbol',v) for v in sorted(set(i['reports']))]+[('other',None)] for i in S]
    erased=('erased',None)
    worlds=[]
    for w in range(len(actions)):
        ideal=[('symbol',s['reports'][w]) for s in S]
        for h in range(min(n,data['erasures'])+1):
            for holes in combinations(range(n),h):
                rest=sorted(set(range(n))-set(holes))
                for b in range(min(n-h,data['lies'])+1):
                    for bad in combinations(rest,b):
                        constraints=[[v for v in alph[i] if v!=ideal[i]] for i in bad]
                        for errors in product(*constraints):
                            v=ideal.copy()
                            for i in holes:v[i]=erased
                            for i,a in zip(bad,errors):v[i]=a
                            worlds.append((w,tuple(v)))
                            check(len(worlds)<=limit,'explicit sheet limit; no audit verdict')
    def post(ids,i):
        cells={}
        for k in ids:cells.setdefault(worlds[k][1][i],[]).append(k)
        return {v:tuple(q) for v,q in cells.items()}
    def common(ids):
        return set.intersection(*(actions[w] for w in {worlds[k][0] for k in ids}))
    @lru_cache(maxsize=None)
    def succeeds(ids,U,remaining):
        if common(ids):return True
        if not remaining:return False
        for i in sorted(U):
            if all(succeeds(child,U-{i},remaining-1) for child in post(ids,i).values()):return True
        return False
    ok=[];allids=tuple(range(len(worlds)))
    for k in range(n+1):
        for part in combinations(range(n),k):
            panel=frozenset(part)
            if succeeds(allids,panel,data['reads']):ok.append(panel)
    frontier=[q for q in ok if not any(p<q for p in ok)]
    def info(q):return dict(sites=[names[i] for i in sorted(q)],cost=sum(S[i]['cost'] for i in q))
    order=lambda p:(len(p),sum(1<<i for i in p))
    check(answer['minimal_supports']==[info(p) for p in sorted(frontier,key=order)],'wrong support antichain')
    fit=[s for s in frontier if info(s)['cost']<=data['max_cost'] and len(s)<=data['max_sites']]
    if not fit:
        check(answer['selected'] is None and not answer['nodes'],'incorrect impossibility')
        return {'sheets':len(worlds),'frontier':len(frontier),'subsets':2**n,'policy':False}
    best=min(fit,key=lambda s:(info(s)['cost'],order(s)))
    check(answer['selected']==info(best),'incorrect selection')
    longest=0;nodes=answer['nodes']
    for w,v in worlds:
        seen=set();used=0;u=answer['root']
        while True:
            check(0<=u<len(nodes),'node')
            a=nodes[u]
            if 'action' in a:
                check(a['action'] in actions[w],'unsafe leaf')
                break
            i=names.index(a['read'])
            check(i in best and i not in seen,'illegal access')
            seen.add(i)
            check(len(seen)<=data['reads'],'missed deadline')
            arcs={(t['kind'],t['symbol']):t['child'] for t in a['arcs']}
            check(len(arcs)==len(a['arcs']),'duplicate edge')
            check(set(arcs)==set(alph[i])|({erased} if used<data['erasures'] else set()),'missing branch')
            used+=int(v[i]==erased)
            u=arcs[v[i]]
        longest=max(longest,len(seen))
    return dict(sheets=len(worlds),subsets=2**n,frontier=len(frontier),policy=True,max_reads=longest)
if __name__=='__main__':
    d,r=[json.loads(Path(x).read_text()) for x in sys.argv[1:3]]
    print(json.dumps(audit(d,r),indent=2))
