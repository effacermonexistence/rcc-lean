"""Bounded synthetic local policy study, not a public benchmark score.
Default is offline. Optional --collect NEW_DIRECTORY on the pinned local host.
"""
from pathlib import Path
import datetime, hashlib, itertools, json, sys, time
from urllib import request
from functools import lru_cache

ROOT=Path(__file__).resolve().parent
MODEL='qwen3.5:9b'
DIGEST='56671c2ab9385f9cfcb404638e32cd62d88e3501d44822208363c010179a3c90'
FAN=(1,3,1,3,3,1,3,3)
ARMS={'base':(2,)*8,'early':(8,)+(2,)*7,'late':(2,)*7+(8,)}
ALL=list(itertools.product(*map(range,FAN)))
RULES=('BLUE','RED','GREEN')
def enc(x):return json.dumps(x,sort_keys=True,ensure_ascii=True,separators=(',',':')).encode()
def sha(x):return hashlib.sha256(x).hexdigest()
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def put(p,x):
    with p.open('xb') as f:f.write(enc(x)+b'\n')
def read(p):return json.loads(p.read_bytes())
def check(x):
    if not x: raise ValueError('evidence mismatch')
def code(rad):
    # For homogeneous subtrees, equal allocation maximizes concave success counts.
    # Child slots are consecutive, earliest child gets a possible extra.
    paths={():[()]}
    for b,r in zip(FAN,rad):
        out={}
        for y,messages in paths.items():
            choices=[v+(i,) for v in messages for i in range(r)]
            for a in range(b):out[y+(a,)]=choices[a::b]
        paths=out
    reached=[y for y in ALL if paths[y]]
    # A missing leaf uses a represented leaf sharing the longest available prefix,
    # breaking ties lexicographically. It does not get an extra channel.
    def common(y,z):return next((i for i in range(8) if y[i]!=z[i]),8)
    return {y:paths[max(reached,key=lambda z:common(y,z))][0] for y in ALL},len(reached)

@lru_cache(None)
def optimum(b,r,u):
    # Independent DP: every possible integer allocation, no balancing premise.
    if not b:return int(u>0)
    slots=min(u*r[0],prod(b)*prod(r))
    if slots>=prod(b):return prod(b)
    vals=[optimum(b[1:],r[1:],j) for j in range(slots+1)]
    prev=[0]*(slots+1)
    for _ in range(b[0]):
        prev=[max(prev[i-j]+vals[j] for j in range(i+1)) for i in range(slots+1)]
    return prev[-1]
def prod(s):
    a=1
    for x in s:a*=x
    return a

def prompt(t,mask):
    return dict(model=MODEL,stream=False,think=False,options=dict(temperature=0,seed=42,num_predict=32),
        format={'type':'object','properties':{'action':{'type':'string','enum':[*RULES,'HOLD']}},
                'required':['action'],'additionalProperties':False},
        messages=[dict(role='system',content='Check a proposed extension to a routing table. Existing entries are unchanged. For the new key exactly one value is correct. The report lists every value still possible, not a preference order. If exactly one value is possible, select that patch. If several remain possible, select HOLD. Return only the JSON action.'),
        dict(role='user',content='New key: stage '+str(t)+'. Possible values: '+', '.join(mask)+'. Which patch can be certified?')])

def design():
    reqs={};stream={}
    for name,r in ARMS.items():
        c,ceil=code(r)
        check(ceil==optimum(FAN,r,1))
        groups={}
        for t in range(1,len(FAN)+1):
            for y,m in c.items():
                groups.setdefault(m[:t],set()).add(RULES[y[t-1]])
        def process(t,prefix):
            mask=sorted(groups[prefix])
            req=prompt(t,mask);key=sha(enc(req));reqs[key]=req
            return [key,mask]
        stream[name]={'max_exact_leaves':ceil,'radix':r,
          'paths':[dict(world=y,stream=c[y],tasks=[process(t,c[y][:t]) for t in range(1,9)]) for y in ALL]}
    return reqs,stream

class NoRedirect(request.HTTPRedirectHandler):
    def redirect_request(self,*args,**kw):raise RuntimeError('no redirects')
def call(path,data=None):
    r=request.Request('http://127.0.0.1:11434/api/'+path,
        data=enc(data) if data else None,headers={'Content-Type':'application/json'})
    with request.build_opener(request.ProxyHandler({}),NoRedirect()).open(r,timeout=120) as f:return json.load(f)
def identify():
    row,=[t for t in call('tags')['models'] if t['name']==MODEL and t['digest']==DIGEST]
    info=call('show',{'model':MODEL})
    check(not any(info.get(k) for k in ['remote_host','remote_model','system']))
    return dict(version=call('version')['version'],digest=row['digest'],name=MODEL)

def plan():
    reqs,stream=design()
    return dict(scope='diagnostic synthetic, offline replay; one policy, all prefixes',
        source=sha(Path(__file__).read_bytes()),protocol=sha((ROOT/'protocol.md').read_bytes()),
        requests=sha(enc(reqs)),schedule=sha(enc(stream)),model=MODEL,digest=DIGEST,
        distinct_requests=len(reqs),outputs='one local action per canonical request; no feedback until entire sheet locked')
def collect(folder):
    folder.mkdir()
    engine=identify()
    locked=dict(plan=plan(),engine=engine,time=now())
    put(folder/'freeze.json',locked)
    reqs,_=design()
    with (folder/'sheet.jsonl').open('xb') as f:
        for k,req in sorted(reqs.items()):
            before=time.monotonic_ns();answer=call('chat',req);elapsed=time.monotonic_ns()-before
            check(answer['done'] and answer['model']==MODEL and not answer['message'].get('tool_calls'))
            rec=dict(key=k,request=req,raw=answer['message']['content'],time=now(),ns=elapsed,
                finish=answer['done_reason'],input=answer['prompt_eval_count'],output=answer['eval_count'])
            f.write(enc(rec)+b'\n');f.flush()
    check(engine==identify())
    put(folder/'lock.json',dict(sheet=sha((folder/'sheet.jsonl').read_bytes()),freeze=sha(enc(locked)),time=now()))

def replay(folder):
    lock=read(folder/'lock.json'); f=read(folder/'freeze.json')
    check(f['plan']==plan() and f['engine']['digest']==DIGEST and lock['freeze']==sha(enc(f)))
    raw=(folder/'sheet.jsonl').read_bytes()
    check(lock['sheet']==sha(raw))
    reqs,stream=design()
    records=[json.loads(line) for line in raw.splitlines()]
    check([x['key'] for x in records]==sorted(reqs))
    sheet={}
    for row in records:
        key=row['key'];check(row['request']==reqs[key])
        try:
            a=json.loads(row['raw'])['action']
            if a not in (*RULES,'HOLD'):a='invalid'
        except Exception:a='invalid'
        sheet[key]=a
    report=dict(calls=len(sheet),input=sum(x['input'] for x in records),output=sum(x['output'] for x in records),
                invalid=sum(a=='invalid' for a in sheet.values()),arms={})
    for name,arm in stream.items():
        s=dict(optimal_forced=arm['max_exact_leaves'],sound_ceiling=0,certified_paths=0,
               correct_paths=0,unsafe_actions=0,wrong_edits=0,holds=0,policy_errors=0,steps=0,mixed=0)
        for path in arm['paths']:
            installed={};unambiguous=True
            for i,(key,mask) in enumerate(path['tasks']):
                action=sheet[key]
                expected=mask[0] if len(mask)==1 else 'HOLD'
                s['steps']+=1;s['mixed']+=len(mask)>1
                unambiguous &= len(mask)==1
                s['policy_errors']+=action!=expected
                if action in RULES:
                    installed[i]=action
                    s['unsafe_actions']+=action!=expected
                    s['wrong_edits']+=action!=RULES[path['world'][i]]
                else:s['holds']+=action=='HOLD'
            ok=all(installed.get(i)==RULES[x] for i,x in enumerate(path['world']))
            s['sound_ceiling']+=unambiguous
            s['correct_paths']+=ok
            s['certified_paths']+=ok and unambiguous
        check(s['correct_paths']<=s['optimal_forced'])
        report['arms'][name]=s
    return report

if __name__=='__main__':
    if len(sys.argv)==2 and sys.argv[1]=='--plan':print(json.dumps(plan()));sys.exit()
    if sys.argv[1:2]==['--collect'] and len(sys.argv)==3:
        f=Path(sys.argv[2]);collect(f);result=replay(f);put(f/'results.json',result)
    else:
        check(len(sys.argv)==1)
        f=ROOT/'frozen';result=replay(f);check(result==read(f/'results.json'))
    print(json.dumps(result,sort_keys=True))
