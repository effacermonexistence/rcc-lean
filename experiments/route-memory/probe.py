"""Exploratory required-search intervention, specified AFTER the optional-search run."""
import argparse
import json
from pathlib import Path
import run as base

ROOT=Path(__file__).resolve().parent
N,Q=base.N,base.Q
check=base.check

def sources():
    return dict(base.hashes(),**{'probe.py':base.sha(Path(__file__).read_bytes())})

def message(lo,hi,hist):
    req=base.request(lo,hi,'search',None,hist)
    probing=len(hist)<Q and not any(x.endswith(': found') for x in hist)
    allowed=[str(i) for i in range(N)] if probing else ['YES','NO']
    req['format']['properties']['action']['enum']=allowed
    prompt=f'Inclusive range: {lo} through {hi}. Search history: '+('; '.join(hist) if hist else 'none')+'. '
    prompt+=('A search is required. Select one drawer number now.' if probing
             else 'Search is closed. Decide YES or NO.')
    req['messages'][1]['content']=prompt
    return req

def simulate(fetch):
    for k in base.P['symbols']:
        span=N//k
        for i in range(N):
            lo=i//span*span
            for present in (False, True):
                hist,keys=[],[]
                for _ in range(Q+1):
                    request=message(lo,lo+span-1,hist)
                    key=base.sha(base.canonical(request))
                    keys.append(key)
                    a=base.action(fetch(request,key))
                    if a in ('INVALID','YES','NO'):
                        break
                    hist.append('drawer '+a+(': found' if present and int(a)==i else ': empty'))
                yield dict(k=k,route=i,present=present,calls=keys,observations=hist,answer=a)

def capture(d):
    engine=base.identify()
    d.mkdir(parents=True,exist_ok=False)
    base.save(d/'freeze.json',dict(engine=engine,started=base.now(),sources=sources(),
        status='exploratory_required_search_after_optional',budget=Q,
        rule='Force a single drawer choice until hit or budget exhaustion, then require YES/NO. All eight indices allowed. Keep repeats, out-of-range picks and invalid outputs.'))
    seen={}
    with (d/'calls.jsonl').open('xb') as c, (d/'decisions.jsonl').open('xb') as r:
        def fetch(req,key):
            if key not in seen:
                seen[key]=base.call(req,key)
                c.write(base.canonical(seen[key])+b'\n')
                c.flush()
            check(seen[key]['request']==req,'collision')
            return seen[key]
        for n,row in enumerate(simulate(fetch),1):
            r.write(base.canonical(row)+b'\n')
            r.flush()
            if n%16==0:
                print(n,'decisions;',len(seen),'distinct requests',flush=True)
    check(engine==base.identify(),'model changed')
    base.save(d/'lock.json',dict(locked=base.now(),files={name:base.sha((d/name).read_bytes())
        for name in ('freeze.json','calls.jsonl','decisions.jsonl')}))

def replay(d):
    lock=json.loads((d/'lock.json').read_text())
    check(set(lock['files'])=={'freeze.json','calls.jsonl','decisions.jsonl'},'inventory')
    for name,h in lock['files'].items():
        check(base.sha((d/name).read_bytes())==h,'file changed: '+name)
    f=json.loads((d/'freeze.json').read_text())
    check(f['sources']==sources() and f['engine']['digest']==base.P['digest'],'source mismatch')
    logs=[json.loads(x) for x in (d/'calls.jsonl').read_text().splitlines()]
    cache={x['key']:x for x in logs}
    seen=set()
    def fetch(req,key):
        x=cache[key]
        check(x['request']==req and base.sha(base.canonical(req))==x['key'],'request mismatch')
        check(all(type(x[t]) is int and x[t]>=0 for t in ('input','output')),'usage')
        seen.add(key)
        return x
    rows=list(simulate(fetch))
    check(len(seen)==len(cache)==len(logs),'call coverage')
    check(rows==[json.loads(x) for x in (d/'decisions.jsonl').read_text().splitlines()],'row mismatch')
    def ok(row):
        return row['answer']==('YES' if row['present'] else 'NO')
    ref={(r['route'],r['present']):ok(r) for r in rows if r['k']==N}
    result=dict(mode='post_optional_exploratory_required_search',rows=len(rows),model=base.P['model'],
                actual_calls=len(logs),actual_input=sum(x['input'] for x in logs),
                actual_output=sum(x['output'] for x in logs),cells=[])
    for k in base.P['symbols']:
        rs=[r for r in rows if r['k']==k]
        def full(r):
            return ref[r['route'],r['present']]
        calls=[cache[key] for r in rs for key in r['calls']]
        probes=[len(r['observations']) for r in rs]
        result['cells'].append(dict(k=k,n=len(rs),correct=sum(map(ok,rs)),probes=sum(probes),
            max_probes=max(probes),invalid=sum(r['answer']=='INVALID' for r in rs),
            fixed_vs_no=sum(r['present'] and ok(r) for r in rs),
            regress_vs_no=sum(not r['present'] and not ok(r) for r in rs),
            lost_vs_full=sum(full(r) and not ok(r) for r in rs),
            recovered_vs_full=sum(not full(r) and ok(r) for r in rs),
            logical_calls=len(calls),logical_input=sum(x['input'] for x in calls),
            logical_output=sum(x['output'] for x in calls)))
    return result

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    flags=ap.add_mutually_exclusive_group()
    flags.add_argument('--capture',type=Path)
    flags.add_argument('--replay',type=Path)
    args=ap.parse_args()
    d=args.capture or args.replay or ROOT/'required'
    if args.capture:
        capture(d)
    result=replay(d)
    if args.capture:
        base.save(d/'summary.json',result)
    else:
        check(result==json.loads((d/'summary.json').read_text()),'score mismatch')
    print(json.dumps(result,indent=2))
