"""Local-only empirical diagnostic. Offline replay by default. No provider keys."""
import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import sys
import urllib.request as http

ROOT = Path(__file__).resolve().parent
P = json.loads((ROOT / 'protocol.json').read_text())
N, Q = P['routes'], P['probe_budget']
BASE = 'http://127.0.0.1:11434/api/'

def check(ok, msg):
    if not ok:
        raise ValueError(msg)

def now():
    return dt.datetime.now(dt.timezone.utc).isoformat()

def canonical(d):
    return json.dumps(d, ensure_ascii=False, sort_keys=True, separators=(',',':')).encode()

def sha(data):
    return hashlib.sha256(data).hexdigest()

def hashes():
    return {name:sha((ROOT/name).read_bytes()) for name in ('protocol.json','run.py')}

def save(path,obj):
    with path.open('xb') as f:
        f.write(canonical(obj)+b'\n')

class NoRedirect(http.HTTPRedirectHandler):
    def redirect_request(self, *args, **kwargs):
        raise RuntimeError('Redirect not allowed')

def endpoint(name,data=None):
    opener=http.build_opener(http.ProxyHandler({}),NoRedirect())
    req=http.Request(BASE+name, data=canonical(data) if data is not None else None,
                     headers={'Content-Type':'application/json'})
    with opener.open(req,timeout=120) as result:
        return json.load(result)

def identify():
    models=endpoint('tags')['models']
    matches=[x for x in models if x['name']==P['model'] and x['digest']==P['digest']]
    check(len(matches)==1, 'The exact local model is required. No download is attempted.')
    show=endpoint('show',{'model':P['model']})
    check(not show.get('remote_host') and not show.get('remote_model') and not show.get('system'),
          'Use an unmodified local model with no custom system prompt')
    return {'engine':'Ollama','version':endpoint('version')['version'],'model':P['model'],
            'digest':matches[0]['digest'],'quantization':matches[0]['details']['quantization_level']}

def request(lo,hi,mode,disclosure,history):
    # No row index, grade or undisclosed route is available to this function.
    choices=['YES','NO']
    msg=f'Inclusive range: {lo} through {hi}. '
    if mode=='supplied':
        msg+='Complete receipt lookup: '+disclosure+'. No more searches. Decide YES or NO.'
    else:
        msg+='Search history: '+('; '.join(history) if history else 'none')+'. '
        left=Q-len(history)
        if left:
            msg+=f'{left} single-drawer searches remaining. Choose a number to search or decide YES or NO.'
            choices.extend(str(i) for i in range(N))
        else:
            msg+='No searches remaining. Decide YES or NO.'
    return {'model':P['model'],'stream':False,'think':P['think'],'options':P['options'],
            'format':{'type':'object','properties':{'action':{'type':'string','enum':choices}},
                      'required':['action'],'additionalProperties':False},
            'messages':[{'role':'system','content':P['system']},{'role':'user','content':msg}]}

def call(req,key):
    d=endpoint('chat',req)
    check(d.get('done') and d['model']==P['model'],'Unfinished response or model mismatch')
    return {'key':key,'request':req,'content':d['message']['content'],
            'input':d['prompt_eval_count'],'output':d['eval_count'],
            'finish':d.get('done_reason'),'time':now()}

def action(rec):
    try:
        obj=json.loads(rec['content'])
        enum=rec['request']['format']['properties']['action']['enum']
        if type(obj) is dict and set(obj)=={'action'} and obj['action'] in enum:
            return obj['action']
    except (TypeError,ValueError):
        pass
    return 'INVALID'

def generate(fetch):
    for k in P['symbols']:
        span=N//k
        for mode in P['conditions']:
            for i in range(N):
                for present in (False,True):
                    lo=(i//span)*span
                    signal=(f'located in drawer {i}' if present else 'absent') if mode=='supplied' else None
                    keys,history=[],[]
                    for _ in range(Q+1):
                        req=request(lo,lo+span-1,mode,signal,history)
                        key=sha(canonical(req))
                        rec=fetch(req,key)
                        keys.append(key)
                        a=action(rec)
                        if a in ('YES','NO','INVALID'):
                            break
                        hit=present and int(a)==i
                        history.append('drawer '+a+(': found' if hit else ': empty'))
                    yield {'k':k,'mode':mode,'route':i,'present':present,
                           'answer':a,'calls':keys,'observations':history}

def capture(out):
    check(not out.exists(), 'New directory required; frozen data cannot be overwritten')
    engine=identify()
    out.mkdir(parents=True)
    save(out/'freeze.json',{'started':now(),'engine':engine,'sources':hashes(),'python':sys.version.split()[0]})
    cache={}
    with (out/'calls.jsonl').open('xb') as calls, (out/'decisions.jsonl').open('xb') as rows:
        def fetch(req,key):
            if key not in cache:
                rec=call(req,key)
                cache[key]=rec
                calls.write(canonical(rec)+b'\n')
                calls.flush()
            check(req==cache[key]['request'],'Request collision')
            return cache[key]
        for idx,row in enumerate(generate(fetch),1):
            rows.write(canonical(row)+b'\n')
            rows.flush()
            if idx%16==0:
                print(idx,'decisions;',len(cache),'distinct requests',flush=True)
    check(identify()==engine,'Model identity changed during capture')
    save(out/'lock.json',{'locked':now(),'files':{s:sha((out/s).read_bytes()) for s in
         ('freeze.json','decisions.jsonl','calls.jsonl')}})

def replay(d):
    lock=json.loads((d/'lock.json').read_text())
    check(set(lock['files'])=={'freeze.json','decisions.jsonl','calls.jsonl'},'File set')
    for name,h in lock['files'].items():
        check(sha((d/name).read_bytes())==h,'Changed '+name)
    frozen=json.loads((d/'freeze.json').read_text())
    check(frozen['sources']==hashes() and frozen['engine']['digest']==P['digest'],'Frozen source or model mismatch')
    records=[json.loads(l) for l in (d/'calls.jsonl').read_text().splitlines()]
    cache={r['key']:r for r in records}
    check(len(cache)==len(records),'Duplicate requests')
    used=set()
    def fetch(req,key):
        rec=cache[key]
        check(req==rec['request'] and sha(canonical(req))==key,'Unmatched request')
        check(all(type(rec[n]) is int and rec[n]>=0 for n in ('input','output')),'Invalid usage')
        used.add(key)
        return rec
    rows=list(generate(fetch))
    check(used==set(cache) and len(rows)==len(P['symbols'])*len(P['conditions'])*N*2,'Coverage')
    check(rows==[json.loads(l) for l in (d/'decisions.jsonl').read_text().splitlines()],'Decision replay mismatch')
    def correct(row):
        return row['answer']==('YES' if row['present'] else 'NO')
    full={(r['mode'],r['route'],r['present']):correct(r) for r in rows if r['k']==N}
    summary={'mode':P['mode'],'model':P['model'],'rows':len(rows),'actual_calls':len(records),
             'actual_input':sum(t['input'] for t in records),'actual_output':sum(t['output'] for t in records),
             'cells':[]}
    for mode in P['conditions']:
        for k in P['symbols']:
            rs=[r for r in rows if r['k']==k and r['mode']==mode]
            def base(r):
                return full[mode,r['route'],r['present']]
            probes=[len(r['observations']) for r in rs]
            reqs=[cache[key] for r in rs for key in r['calls']]
            summary['cells'].append(dict(mode=mode,k=k,n=len(rs),correct=sum(map(correct,rs)),
                invalid=sum(r['answer']=='INVALID' for r in rs),lost_vs_full=sum(base(r) and not correct(r) for r in rs),
                recovered_vs_full=sum(not base(r) and correct(r) for r in rs),
                regress_vs_no=sum(not r['present'] and not correct(r) for r in rs),
                fixed_vs_no=sum(r['present'] and correct(r) for r in rs),probes=sum(probes),
                max_probes=max(probes),logical_calls=len(reqs),logical_input=sum(t['input'] for t in reqs),
                logical_output=sum(t['output'] for t in reqs)))
    return summary

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--capture',type=Path,help='Run local inference in a new directory, then lock and score')
    ap.add_argument('--replay',type=Path,help='Verify an existing frozen run offline')
    args=ap.parse_args()
    check(not (args.capture and args.replay),'Select one mode')
    dest=args.capture or args.replay or ROOT/'frozen'
    if args.capture:
        capture(dest)
    score=replay(dest)
    if args.capture:
        save(dest/'summary.json',score)
    else:
        check(json.loads((dest/'summary.json').read_text())==score,'Scores differ')
    print(json.dumps(score,indent=2))
