"""Offline entry point. Conditional certificates, not deployment instructions."""
from control import validate, prices, portfolios, kernel, arrival, buchi, pool, compare, load
from pricing import need,why_not,subsets
from tail7 import Emergency
import json,sys
from pricing import nat
def analyze(m,machine=None):
    validate(m);options,audits=prices(m);initial=m['start']
    if machine is not None:need('shutdown' in m,'machine requires shutdown profiles')
    stop=Emergency(machine) if machine is not None else None
    def stop_at(X):return stop.solve(pool(m,X))
    def record(store,k,c,**vals):
        if k not in store or c<store[k]['cost']:store[k]=dict(cost=c,**vals)
    # A policy may use the public state; the emergency handoff sees only the report.
    # Use maximal stop-compatible regions; within them take fixed points.
    regions=[];basis={};winner={}
    if stop:
        now=stop_at({initial})
        for sub in sorted(subsets(set(m['states'])-{initial}),key=len,reverse=True):
            X=set(sub)|{initial}
            if any(X<=U for U in regions):continue
            test=stop_at(X)
            if test['possible']:regions.append(X);basis[tuple(sorted(X))]=test
    else:now=None
    for P,c,buy in portfolios(m,options):
        def run(X,prefix):
            policy,failed=kernel(m,P,X)
            gain=buchi(m,P,policy)
            stable={s for s in policy if m['states'][s].get('stable')}
            restore=arrival(m,P,stable,X)
            extras=dict(roots=P,buy=buy)
            if prefix:extras.update(region=sorted(X),emergency=basis[tuple(sorted(X))])
            if initial in policy:record(winner,prefix+'nonblocking',c,**extras,policy=policy)
            if initial in gain['policy']:record(winner,prefix+'recurringGain',c,**extras,**gain)
            if restore and initial in restore['ranks']:
                record(winner,prefix+'stableRecovery',c,**extras,normal=policy,repair=restore)
            # A stable terminal that merely locks down is not a productive restart.
            target=arrival(m,P,stable&gain['policy'].keys(),X)
            if target and initial in target['ranks']:
                record(winner,prefix+'productiveRecovery',c,**extras,normal=gain,repair=target)
            return failed
        run(set(m['states']),'')
        for X in regions:run(X,'interruptible_')
    # Ceiling as a diagnostic only. All assets do not imply affordable.
    all_facts=tuple(sorted({j for _,_,grants in options for j in grants}))
    good,loss=kernel(m,all_facts);goals={s for s in good if m['states'][s].get('stable')}
    why={}
    for u,model in sorted(m['states'].items()):
        q={r for row in model['rows'] if row.get('at',0)<=m['level'] for e in row['actions'].values() for r in e['needs']}
        why[u]={x:why_not(m,model,all_facts,x) for x in sorted(q)}
    return dict(name=m.get('name'),sender=m['sender'],symbols=m['symbols'],level=m['level'],budget=m['budget'],
          audits=audits,best=winner,repairSpecified='repair' in m,stopAtStart=now,
          maximalInterruptibleRegions=[sorted(X) for X in regions] if stop else None,
          allResourcesIgnoringPrice=dict(viable=sorted(good),lost=loss,recovery=arrival(m,all_facts,goals),trust=why),
          scope='All modeled outcomes. Emergency machine fixed and separately supplied. One stop; no implied deployment.')
def curve(m,limit):
    # Enumerate actual breakpoints. Do not infer any monotonicity between versions.
    need(1<=nat(limit)<=16,'width sweep')
    validate(m)
    levels=sorted({r.get('at',0) for s in [*m['states'].values(),*m.get('repair',{}).values()] for r in s['rows']})
    rows=[]
    for l in levels:
        for k in range(1,limit+1):
            v=analyze(dict(m,level=l,symbols=k))
            rows.append(dict(level=l,symbols=k,bits=(k-1).bit_length(),costs={j:y['cost']for j,y in v['best'].items()}))
    return dict(sender=m['sender'],purchase_ceiling=m['budget'],rows=rows,scope='normal and repair only; absent key is infeasible within ceiling or not modeled')
def main():
    mode=sys.argv[1]
    if mode=='curve':out=curve(load(sys.argv[2]),int(sys.argv[3]))
    elif mode=='compare':
        before,after=map(load,sys.argv[2:4]);need(before['symbols']==after['symbols'] and before['level']==after['level'],'explicit comparable resource boundary required')
        out=compare(before,after)
    elif mode=='design':
        out=analyze(load(sys.argv[2]),load(sys.argv[3]) if len(sys.argv)>3 else None)
    else:raise SystemExit('design MODEL [STOP_MACHINE] | compare BEFORE AFTER | curve MODEL K')
    print(json.dumps(out,indent=2,ensure_ascii=False))
if __name__=='__main__':main()
