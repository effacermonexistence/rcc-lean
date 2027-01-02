"""Exact small-instance inverse design. Python 3.12 stdlib. No network."""
import functools as ft
import json, sys
from pathlib import Path

def expect(p, message):
    if not p: raise ValueError(message)

def natural(x):
    return type(x) is int and x >= 0

def validate(d):
    expect(type(d) is dict and set(d)=={'worlds','actions','sensors','lies','erasures','reads','max_cost','max_sites'},'input keys')
    def names(a):
        return type(a) is list and all(type(s) is str and s for s in a) and len(set(a))==len(a)
    expect(names(d['worlds']) and d['worlds'],'world names')
    expect(type(d['actions']) is list and len(d['actions'])==len(d['worlds']) and
        all(names(q) and q for q in d['actions']),'one nonempty list of allowed actions per world')
    expect(all(natural(d[k]) for k in ['lies','erasures','reads','max_cost','max_sites']),'integer budgets')
    sensors=d['sensors']
    expect(type(sensors) is list and all(type(t) is dict and set(t)=={'id','cost','reports'} for t in sensors),'sensor keys')
    expect(names([u['id'] for u in sensors]),'unique test names')
    for u in sensors:
        v=u['reports']
        expect(natural(u['cost']) and type(v) is list and len(v)==len(d['worlds']) and
            all(type(x) is str for x in v),'nonnegative costs; one string per world')
    expect(len(sensors)<=14 and len(d['worlds'])<=64,'small-instance solver limit (14 sensors / 64 worlds)')

def selected(mask):
    while mask:
        bit=mask & -mask
        yield bit.bit_length()-1
        mask-=bit

def minimal(masks):
    out=[]
    for u in sorted(set(masks),key=lambda v:(v.bit_count(),v)):
        if all(w&u!=w for w in out):out.append(u)
    return tuple(out)

def design(d):
    validate(d)
    sensors=d['sensors'];n=len(sensors)
    menu=(1<<n)-1
    names=[k['id'] for k in sensors]
    replies=[sorted(set(s['reports']))+[None] for s in sensors]
    acceptable=[set(a) for a in d['actions']]
    actions=set.union(*acceptable)
    start=(d['lies'],)*len(acceptable); holes=d['erasures']
    @ft.cache
    def terminal(left):
        options=actions.copy()
        for l,ok in zip(left,acceptable):
            if l>=0: options &= ok
        return min(options) if options else None
    def branches(i,left,h):
        row=sensors[i]['reports']
        for y in replies[i]:
            r=tuple(max(-1,k-int(u!=y)) for k,u in zip(left,row))
            yield ('other' if y is None else 'symbol',y),r,h
        if h:yield ('erased',None),left,h-1
    @ft.cache
    def cost(s):return sum(sensors[i]['cost'] for i in selected(s))
    @ft.cache
    def demands(U,left,h,m):
        if terminal(left) is not None:return (0,)
        if m<=0 or U==0:return ()
        # Pair obstructions are sound pruning, not a substitute for
        # checking all action intersections.
        for x,a in enumerate(left):
            if a<0:continue
            for y in range(x):
                if left[y]<0 or not acceptable[x].isdisjoint(acceptable[y]):continue
                floor=a+left[y]+h
                if m<=floor or sum(sensors[i]['reports'][x]!=sensors[i]['reports'][y] for i in selected(U))<=floor:
                    return ()
        options=[]
        for i in selected(U):
            bit=1<<i
            united=(bit,)
            seen=set()
            for _,l,q in branches(i,left,h):
                if (l,q) in seen:continue
                seen.add((l,q))
                child=demands(U^bit,l,q,m-1)
                united=minimal(a|b for a in united for b in child)
                if not united:break
            options.extend(united)
        return minimal(options)
    def listing(x):
        return {'sites':[names[i] for i in selected(x)],'cost':cost(x)}
    depth=min(n,d['reads'])
    family=demands(menu,start,holes,depth)
    viable=[s for s in family if cost(s)<=d['max_cost'] and s.bit_count()<=d['max_sites']]
    out={'minimal_supports':[listing(u) for u in family],'selected':None,'nodes':[]}
    if not viable:
        out['reason']='no policy in menu at requested depth' if not family else 'no support fits both installation caps'
        return out
    winner=min(viable,key=lambda a:(cost(a),a.bit_count(),a))
    out['selected']=listing(winner)
    # Only a fixed set bought at the outset is available to the strategy.
    @ft.cache
    def build(s,left,h,m):
        leaf=terminal(left)
        if leaf is not None:item={'action':leaf}
        else:
            expect(m>0,'depth')
            for i in selected(s):
                t=s^(1<<i);bs=list(branches(i,left,h))
                if all(demands(t,l,q,m-1) for _,l,q in bs):
                    arcs=[dict(kind=key[0],symbol=key[1],child=build(t,l,q,m-1)) for key,l,q in bs]
                    item={'read':names[i],'arcs':arcs}
                    break
            else:raise ValueError('missing policy witness')
        out['nodes'].append(item)
        return len(out['nodes'])-1
    out['root']=build(winner,start,holes,depth)
    return out

if __name__=='__main__':
    result=design(json.loads(Path(sys.argv[1]).read_text()))
    print(json.dumps(result,indent=2,ensure_ascii=False))
