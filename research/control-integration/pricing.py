"""Independent finite reference for the v0.7 audit input. No producer calls."""
from functools import lru_cache
from itertools import combinations,product

def need(value,label):
    if not value:raise ValueError(label)
def nat(x):
    need(type(x)==int and x>=0,'expected natural number');return x
def subsets(xs):
    xs=sorted(xs)
    for i in range(len(xs)+1):yield from combinations(xs,i)
def infer(s):
    n=nat(s['n']);need(0<n<=10,'n')
    limit=nat(s['label_limit']);N=1<<n
    for r,y in s['past']:need(nat(r)<N and y in (0,1),'bad history')
    for c in s['tests']:need(nat(c)>0,'positive price')
    need(type(s['diagnose'])==bool,'diagnosis')
    for x in s['paths']:nat(x)
    W=[]
    for idx,h in enumerate(s['hypotheses']):
        f=nat(h['fault'])
        need(f<N and len(h['answers'])==len(s['tests']) and set(h['answers'])<=set('01*'),'fault/test width')
        need(bool(h['omit']),'omission family must contain at least the zero mask if there are no omissions')
        for x in h['omit']:nat(x)
        possible=True;cost=0
        for r,y in s['past']:
            vals=[v for v in (0,1) if all((f>>i)&1 or ((r>>i)&1)==v for i in range(n))]
            if not vals:possible=False;break
            cost+=y not in vals
        if possible and cost<=limit:W.append(dict(h,index=idx,errors=cost))
    need(bool(W),'no compatible world')
    return W
def price(s,labels=None):
    """Positive test costs, fixed hidden type, re-query unhelpful; total binary replies.
    A binding is a deterministic label of an original hypothesis; a mixed leaf is not evidence.
    """
    W=infer(s);n=s['n'];full=(1<<n)-1
    if labels is not None:need(len(labels)==len(s['hypotheses']),'label dimension')
    @lru_cache(None)
    def transversal(clauses):
        if not clauses:return 0
        if not clauses[0]:return None
        small=min(clauses,key=int.bit_count);best=None
        while small:
            b=small & -small;small^=b
            tail=transversal(tuple(x for x in clauses if not x&b))
            if tail is not None:
                u=b|tail
                if best is None or (u.bit_count(),u)<(best.bit_count(),best):best=u
        return best
    @lru_cache(None)
    def go(B):
        F={W[i]['fault'] for i in B}
        reports=tuple(sorted({full & ~(x|y) for x in F for y in F}))
        routes=tuple(sorted({p&~b for p in s['paths'] for i in B for b in W[i]['omit']}))
        yes=(not s['diagnose'] or len({W[i]['claim'] for i in B})==1)
        image={labels[W[i]['index']] for i in B} if labels is not None else {None}
        a=transversal(reports);b=transversal(routes)
        ans=None
        if yes and len(image)==1 and a is not None and b is not None:
            ans=dict(cost=a.bit_count()+b.bit_count(),reporters=a,relays=b,label=next(iter(image)),
                     worlds=[W[i]['index'] for i in B])
        for q,c in enumerate(s['tests']):
            kids=[tuple(i for i in B if W[i]['answers'][q] in (v,'*')) for v in '01']
            if any(k==B for k in kids):continue
            # Both strict children are nonempty. No c+2 shortcut.
            l,r=map(go,kids)
            if l and r:
                cost=c+max(l['cost'],r['cost'])
                if not ans or cost<ans['cost']:ans=dict(cost=cost,test=q,children=[l,r])
        return ans
    return go(tuple(range(len(W))))
def ground(m,s,P):
    rules=m.get('rules',[])+s.get('rules',[])
    facts=set(P)-set(s.get('lost',[]));layers=[sorted(facts)]
    while True:
        add={x for x,ds in rules if set(ds)<=facts}-facts
        if not add:return facts,layers
        layers.append(sorted(add));facts|=add
def why_not(m,s,P,goal):
    """Return a disjoint cut, or a unique-hit cut for each essential purchased root."""
    facts,_=ground(m,s,P)
    R=m.get('rules',[])+s.get('rules',[])
    atoms={goal,*P}|{x for x,_ in R}|{x for _,ds in R for x in ds}
    def cut(Q):
        F,_=ground(m,s,Q)
        if goal in F:return None
        U=atoms-F
        need(all(x not in U or U.intersection(ds) for x,ds in R),'not a cut')
        return sorted(U)
    if goal not in facts:return dict(proved=False,cut=cut(P))
    return dict(proved=True,essential={a:t for a in sorted(P) if (t:=cut(set(P)-{a})) is not None})
