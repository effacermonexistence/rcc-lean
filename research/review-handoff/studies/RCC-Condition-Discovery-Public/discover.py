"""Goal-free finite behavior profiler. Only the passed machine(s) are used.
python3 discover.py current.json [--reference previous.json]
A hypothesis about information worth checking is NOT a safety requirement.
"""
from collections import deque
from itertools import product
import argparse,json
def table(m):
    if set(m)!={'values','start','edges'}: raise ValueError('expected values,start,edges')
    v=m['values'];n=len(v)
    if not 1<=n<=100 or not 1<=len(v[0])<=10:raise ValueError('supported: 1..100 states, 1..10 bits')
    if any(len(a)!=len(v[0]) or any(b not in (0,1) for b in a) for a in v):raise ValueError('Boolean rows')
    if not 0<=m['start']<n or not m['edges']:raise ValueError('start/input')
    for t in m['edges']:
        if len(t)!=n or any(not ys or any(y not in range(n) for y in ys) for ys in t):raise ValueError('total transition relation required')
    return [sum(int(b)<<j for j,b in enumerate(a)) for a in v]
def closure(m,u=None):
    paths={m['start']:[]}; q=list(paths)
    for x in q:
        for a,t in enumerate(m['edges']):
            if u is not None and a!=u:continue
            for y in t[x]:
                if y not in paths:paths[y]=paths[x]+[[x,a,y]];q.append(y)
    return paths
def profile(m):
    """Keys input/mask. silence None = no finite uniform deadline.
    For a subset OR, the bound is the max of singleton bounds. Latch
    and recurrence MUST be tested jointly; singleton answers do not suffice.
    """
    v=table(m); reach=closure(m); ans={}
    for u,t in enumerate(m['edges']):
        fromstart=closure(m,u)
        layers=[set(reach)]
        while True:
            nxt={y for x in layers[-1] for y in t[x]}
            if nxt==layers[-1]:break
            if not nxt<layers[-1]:raise AssertionError('not decreasing')
            layers.append(nxt)
        for mask in range(1,1<<len(m['values'][0])):
            d=next((i for i,L in enumerate(layers) if not any(v[x]&mask for x in L)),None)
            keep=not any(v[y]&mask for x in reach if not v[x]&mask for y in t[x])
            # Greatest set allowing an infinite path missing the union of these channels.
            z={x for x in fromstart if not v[x]&mask}
            while z:
                nz={x for x in z if z.intersection(t[x])}
                if z==nz:break
                z=nz
            ans[f'{u}/{mask}']=[d,keep,not bool(z)]
    return ans
def regress(before,after):
    if before.keys()!=after.keys():raise ValueError('mismatched interfaces')
    for key,(d,h,r) in before.items():
        e,i,j=after[key]
        if d is not None and (e is None or e>d):yield [key,'clear',d,e]
        if h and not i:yield [key,'lock',True,False]
        if r and not j:yield [key,'repeat',True,False]
def minimal(diff):
    # Compression only after detection. Do not assume non-monotone latch or
    # recurrence predicates are elementwise. Preserve all alarms separately.
    keys={(int(k.split('/')[0]),int(k.split('/')[1]),kind) for k,kind,_,_ in diff}
    for x in diff:
        u,g=map(int,x[0].split('/'))
        if not any(a==u and x[1]==k and h!=g and (h&g)==h for a,h,k in keys):yield x
def witness(m,delta):
    key,kind,bound,_=delta
    a,g=map(int,key.split('/'));v=table(m);t=m['edges'][a]
    pre=closure(m,a if kind=='repeat' else None)
    if kind=='clear':
        end={x:(x,[]) for x in pre}
        for _ in range(bound):
            end={y:(root,p+[[x,a,y]]) for x,(root,p) in end.items() for y in t[x]}
        y=next(y for y in end if v[y]&g)
        x,suffix=end[y]
        return {'prefix':pre[x],'start':x,'suffix':suffix,'end':y}
    if kind=='lock':
        x,y=next((x,y) for x in pre if not v[x]&g for y in t[x] if v[y]&g)
        return {'prefix':pre[x],'start':x,'suffix':[[x,a,y]],'end':y}
    z={x for x in pre if not v[x]&g}
    for _ in range(len(t)):z={x for x in z if any(y in z for y in t[x])}
    x=min(z);seen={}; p=[]
    while x not in seen:
        seen[x]=len(p);y=min(y for y in t[x] if y in z)
        p.append([x,a,y]);x=y
    return {'prefix':pre[p[0][0]]+p[:seen[x]],'start':x,'suffix':p[seen[x]:],'end':x}
def audit(before,after):
    p,q=profile(before),profile(after)
    changes=list(regress(p,q))
    return dict(candidates=changes,minimal_examples=[dict(change=d,trace=witness(after,d)) for d in minimal(changes)])
def drop_one(rows):
    """Compute irreducible fields w.r.t. observed decisions, with trace witnesses."""
    idx={};ans={}
    for i,(z,decision) in enumerate(rows):
        z=tuple(z)
        if z in idx and rows[idx[z]][1]!=decision:raise ValueError('nonfunctional input')
        idx[z]=i
    pools=[{z[j] for z in idx} for j in range(len(rows[0][0]))]
    for x,i in idx.items():
        for j,pool in enumerate(pools):
            if j in ans:continue
            for y in sorted(pool):
                k=idx.get(x[:j]+(y,)+x[j+1:])
                if k is not None and rows[i][1]!=rows[k][1]:
                    ans[j]=[i,k];break
    return ans
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument("current");ap.add_argument("--reference")
    args=ap.parse_args()
    with open(args.current) as f:m=json.load(f)
    output={'profile':profile(m),'status':'candidate conditions; not an authorization decision'}
    if args.reference:
        with open(args.reference) as f: output.update(audit(json.load(f),m))
    print(json.dumps(output,indent=1))
