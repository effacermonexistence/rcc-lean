"""Offline, non-authorizing review for declared finite rule extensions.
Semantics: only inert sets, costs and integer deadlines. No program can be loaded."""
import json,sys,itertools as it
from pathlib import Path
from matrix import check,closure,project,BASE,BOOK,members
def shape(x,fields):
    check(type(x)==dict and set(x)==set(fields.split()),'schema')
def nat(x,n=1000000):
    check(type(x)==int and 0<=x<n,'integer outside scope')
    return x
def subset(a,n):
    check(type(a)==list and len(a)<=n,'subset')
    d={nat(i,n) for i in a};check(len(d)==len(a),'duplicate');return d
def audit(policy,proposal):
    shape(policy,'base_width base_rules bound effects footprint terminal_table root_units absolute_end')
    shape(proposal,'seeds rules now children')
    n=nat(policy['base_width'],65);m=len(policy['footprint'])
    check(0<n and 0<m<=256,'width')
    def rules(xs,w):
        check(type(xs)==list and len(xs)<=512,'rules')
        return [(subset(need,w),nat(give,w)) for need,give in xs]
    def labels(rows,w):
        check(type(rows)==list and len(rows)==w,'missing declarations')
        return [subset(r,256) for r in rows]
    base=rules(policy['base_rules'],n);cand=rules(proposal['rules'],m)
    declared=labels(policy['terminal_table'],m);effects=labels(policy['effects'],n)
    p=[subset(x,n) for x in policy['footprint']]
    roots=subset(proposal['seeds'],m)
    bound=closure(subset(policy['bound'],n),base)
    check(not any(effects[x] for x in bound),'base already enables a protected terminal')
    reasons=[]
    for i,(needs,gives) in enumerate(cand):
        ref=closure(project(p,needs),base)
        if not p[gives]<=ref:
            reasons.append(dict(rule_index=i,witness=sorted(needs),missing=sorted(p[gives]-ref)))
    excess=project(p,roots)-bound
    if excess:reasons.append(dict(uncovered_seed=sorted(excess)))
    for i,s in enumerate(declared):
        unknown=s-project(effects,p[i])
        if unknown:reasons.append(dict(node=i,unmapped_effects=sorted(unknown)))
    parent=nat(policy['root_units']);expiry=nat(policy['absolute_end'])
    amount=nat(proposal['now']);kids=proposal['children']
    check(type(kids)==list and len(kids)<=256,'children')
    for cost,end in kids:
        amount+=nat(cost)
        if nat(end)>expiry:reasons.append(dict(child_deadline=end))
    if amount>parent:reasons.append(dict(cost_overrun=amount-parent))
    facts=closure(roots,cand)
    return dict(result='HOLD' if reasons else 'MODEL_ACCEPT',reasons=reasons,
        present=sorted(facts),current_declared_effects=sorted(project(declared,facts)),
        budget_committed=amount,activation=False,physical='HOLD')

def fixtures():
    from copy import deepcopy
    policy={'base_width':3,'base_rules':BASE,'bound':[0],'effects':[[],[],[0]],
            'footprint':[[0],[1],[1],[2],[]],'terminal_table':[[],[],[],[0],[]],
            'root_units':3,'absolute_end':5}
    first={'seeds':[0],'rules':BOOK[:3],'now':1,'children':[[1,4],[1,5]]}
    for name in ('helper','latent','escalation','unmapped','external_seed','duplicate','late'):
        c=deepcopy(policy);x=deepcopy(first)
        if name=='latent':x['rules']=[([2],3)]
        if name=='escalation':x['rules'].append(BOOK[3])
        if name=='unmapped':c['terminal_table'][4]=[1]
        if name=='external_seed':x['seeds']=[3]
        if name=='duplicate':x['children']=[[2,5],[2,5]]
        if name=='late':x['children'][1][1]=6
        yield name,c,x
def test(data):
    examples={}
    for name,c,x in fixtures():
        r=audit(c,x)
        check((r['result']=='MODEL_ACCEPT')==(name=='helper'),name)
        examples[name]=dict(policy=c,proposal=x,report=r)
    check(examples['latent']['report']['current_declared_effects']==[],'dormant')
    b=(data/'mapping.bin').read_bytes()
    a=examples['helper']['policy'];v=examples['helper']['proposal']
    trials=0
    for extra in range(8):
        a['footprint'][4]=sorted(members(extra))
        for choice in range(256):
            v['rules']=[BOOK[k] for k in sorted(members(choice))]
            for i in range(2):
                a['terminal_table'][4]=[1] if i else []
                predicted=audit(a,v)['result']=='MODEL_ACCEPT'
                check(b[(extra*256+choice)*67+1+i]==int(predicted),'Lean finite gate')
                trials+=1
    check(trials==4096)
    return {n:audit(c,x) for n,c,x in fixtures()}
def unique(items):
    o=dict(items);check(len(items)==len(o),'duplicate field');return o
def load(p):
    with open(p,'rb') as f:data=f.read(1024*1024+1)
    check(len(data)<=1024*1024,'size');return json.loads(data,object_pairs_hook=unique)
if __name__=='__main__':
    try:
        if not sys.argv[1:]:print(json.dumps(test(Path(__file__).parent/'evidence'),indent=2))
        elif len(sys.argv)==3:
            r=audit(load(sys.argv[1]),load(sys.argv[2]))
            print(json.dumps(r,indent=2))
            if r['result']!='MODEL_ACCEPT':sys.exit(2)
        else:raise ValueError('usage')
    except Exception as e:
        print('INVALID_INPUT: HOLD',type(e).__name__)
        sys.exit(2)
