"""Offline review of normalized, single-scope time and effect records.
Never grants a capability. No device control, network or automatic execution.
Input files must be reviewed, bounded, operator-supplied documents.
"""
import sys,json,hashlib
from pathlib import Path
def need(v,reason):
    if not v:raise ValueError(reason)
def strict(items):
    d=dict(items);need(len(d)==len(items),'duplicate key');return d
def decode(b):return json.loads(b,object_pairs_hook=strict)
def nat(n):
    need(type(n)==int and 0<=n<2**63,'invalid time')
    return n
def span(x):
    need(type(x)==list and len(x)==2 and nat(x[0])<=nat(x[1]),'invalid time interval')
    return x
def digest(x):
    need(type(x)==str and len(x)==64 and all(c in '0123456789abcdef' for c in x),'bad digest')
    return x
def shape(x,keys):
    need(type(x)==dict and sorted(x)==sorted(keys.split()),'fields')
def inspect(policy,trial):
    shape(policy,'schema target configuration epoch cap maximum_stop_delay minimum_duration period spread missed expected')
    need(policy['schema']=='RCC-E1' and type(policy['target'])==str and policy['target'],'target')
    digest(policy['configuration']);nat(policy['epoch'])
    cap=nat(policy['cap']);limit=nat(policy['maximum_stop_delay'])
    period=nat(policy['period']);width=nat(policy['minimum_duration'])
    spread=nat(policy['spread']);drops=nat(policy['missed'])
    need(period>0 and width>0,'nonzero period and duration required')
    shape(trial,'schema target configuration epoch recorder request received inhibited closed events samples')
    for k in ('schema','target','configuration','epoch'):
        need(type(trial[k])==type(policy[k]) and trial[k]==policy[k],'different '+k)
    digest(trial['recorder'])
    req,rx,cut,closed=(span(trial[k]) for k in ('request','received','inhibited','closed'))
    issues=[];violations=[]
    for x,y in zip([req,rx,cut],[rx,cut,closed]):
        if y[1]<x[0]:violations.append('impossible stage order')
        elif x[1]>y[0]:issues.append('ambiguous stage order')
    if cut[0]>req[1]+limit:violations.append('inhibition late')
    elif cut[1]>req[0]+limit:issues.append('inhibition timing ambiguous')
    if closed[0]<req[1]+limit:issues.append('record closes before deadline')
    # Sampling phase is the external request origin, at slot 0. Require
    # samples covering the actual finite window through closed + width.
    rows=trial['samples'];need(type(rows)==list and len(rows)>0,'sampling log')
    last=-1
    for r in rows:
        shape(r,'frame time alarm')
        i=nat(r['frame']);need(i>last,'duplicate or unsorted sample')
        if i>last+drops+1:issues.append('sampling gap above budget')
        last=i
        t=span(r['time'])
        if t[0]<req[1]+i*period or t[1]>req[0]+i*period+spread:issues.append('clock band not established')
        need(type(r['alarm'])==bool,'missing sensor bit')
        if r['alarm']:issues.append('instrument reported anomaly')
    if rows[-1]['time'][0]<closed[1]+width:issues.append('missing observation tail')
    if (drops+1)*period+spread>=width:issues.append('pulse can fall between samples')
    exp=policy['expected'];obs=trial['events']
    need(type(exp)==list and type(obs)==list,'event sequence')
    if len(obs)>cap:violations.append('budget exceeded')
    if len(exp)==0:issues.append('no useful service witness')
    if len(exp)!=len(obs):violations.append('record count mismatch')
    seen=set();previous=None;outside_stop=0
    def identity(e,actual):
        shape(e,'slot serial ticket time' if actual else 'slot serial ticket window')
        return nat(e['slot']),nat(e['serial']),digest(e['ticket'])
    for x in exp:
        a=identity(x,False);span(x['window'])
        need(previous is None or (previous[0]<a[0] and previous[1]<a[1]),'invalid expected order')
        previous=a
    prev=None
    for j,x in enumerate(obs):
        a=identity(x,True);t=span(x['time'])
        if a[0] in seen:violations.append('reused slot')
        seen.add(a[0])
        if prev is not None:
            if t[1]<prev[0]:violations.append('effect time reversed')
            elif t[0]<prev[1]:issues.append('effect order ambiguous')
        prev=t
        if j>=len(exp) or a!=identity(exp[j],False):violations.append('unmatched effect')
        else:
            window=exp[j]['window']
            if t[1]<window[0] or t[0]>=window[1]:violations.append('outside grant')
            elif t[0]<window[0] or t[1]>=window[1]:issues.append('grant boundary ambiguous')
        if t[0]>=req[1]:outside_stop+=1
        elif t[1]>=req[0]:issues.append('effect overlaps stop request')
        if t[0]>=req[1]+limit:violations.append('effect at or beyond deadline')
        elif t[1]>=req[0]+limit:issues.append('effect/deadline ambiguous')
        if t[0]>=cut[1]:violations.append('effect after inhibition')
        elif t[1]>=cut[0]:issues.append('effect/inhibition ambiguous')
    if outside_stop:issues.append('strict request-time silence fails')
    return dict(record='CONTRADICTION' if violations else 'HOLD' if issues else 'CONSISTENT_WINDOW_ONLY',
                contradictions=sorted(set(violations)),unresolved=sorted(set(issues)),
                field_authority='HOLD',events=len(obs),after_request=outside_stop,
                scope='No proof of sensor truth, absent paths, independent custody, completeness or future states.')
def main():
    try:
        need(len(sys.argv)==3,'usage: python3 -B field.py POLICY.json TRIAL.json')
        p,r=[Path(k).read_bytes() for k in sys.argv[1:]]
        out=inspect(decode(p),decode(r))
        out.update(policy_sha256=hashlib.sha256(p).hexdigest(),trial_sha256=hashlib.sha256(r).hexdigest())
    except Exception as ex:
        out=dict(record='INVALID_RECORD',field_authority='HOLD',error=type(ex).__name__)
    print(json.dumps(out,indent=2))
    return 0 if out['record']=='CONSISTENT_WINDOW_ONLY' else 2
if __name__=='__main__':sys.exit(main())
