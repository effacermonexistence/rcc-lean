"""Replay a finite protocol against an isolated, separately authored Python worker.
Only synthetic single-byte inputs; no authorization material or live actuators.
"""
from collections import deque,Counter
from pathlib import Path
from itertools import product
from concurrent.futures import ThreadPoolExecutor
import csv,os,sys,subprocess,json,tempfile

here=Path(__file__).resolve().parent
def check(x,msg):
    if not x:raise ValueError(msg)

def table(out):
    rows=list(csv.reader((out/'wire.csv').read_text().splitlines()))[1:]
    M={};states={};seen=set()
    for row in rows:
        x,g,p,i,a,j,r,y,h,q,b,k,s,t=map(int,row)
        check((a,j,r,y)==(b,k,s,t) and (x,i) not in M,'Lean sides or row key')
        check((g,p)==states.setdefault(x,(g,p)) and (h,q)==states.setdefault(y,(h,q)),'decoding')
        check(g^h==r and j+r<=1,'version change')
        m=bytes([33]) if j else (b'B' if h else b'A') if r else b''
        M[x,i]=(y+16*a+32*j+64*r,m)
        seen.add((g,p,i,a,j,r,h,q))
    check(set(M)==set(product(range(12),range(16))) and len(seen)==192,'coverage')
    check(set(states)==set(range(12)) and set(states.values())==set(product(range(2),range(6))),'bijection')
    return M,states

def paths(M,x):
    todo=deque([x]);u={x:b''}
    while todo:
        c=todo.popleft()
        for a in range(16):
            y=M[c,a][0]&15
            if y not in u:
                u[y]=u[c]+bytes([a])
                todo.append(y)
    check(len(u)==12,'not strongly connected')
    return u

def consume(fd):
    with os.fdopen(fd,'rb') as r:return r.read()

def run(tmp,word,mode):
    r,w=os.pipe()
    with ThreadPoolExecutor(max_workers=1) as pool:
        io=pool.submit(consume,r)
        try:
            p=subprocess.Popen([sys.executable,'-I','-B','-S',str(here/'machine.py'),mode,str(w)],
                 cwd=tmp,pass_fds=(w,),env={'LC_ALL':'C'},stdin=subprocess.PIPE,
                 stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        finally:os.close(w)
        try:ack,err=p.communicate(word,timeout=45)
        except subprocess.TimeoutExpired:
            p.kill();p.communicate();raise
        actual=io.result()
    check(p.returncode==0 and not err and len(ack)==len(word),('worker',mode,err[:180]))
    lines=actual.split(b'.')
    check(len(lines)==1+len(ack) and lines[-1]==b'',('frame',mode))
    return ack,lines[:-1],actual

def replay(tmp,M,word,mode,keep=None):
    ack,events,raw=run(tmp,word,mode)
    if keep is not None:
        keep.append(dict(input=word.hex(),status=ack.hex(),pipe=raw.decode('ascii')))
    x=0
    for index,i in enumerate(word):
        b,p=M[x,i];a,e=ack[index],events[index]
        if a!=b or p!=e:
            return dict(length=index+1,input=word[:index+1].hex(),state=x,
                        expected=[b,p.decode()],observed=[a,e.decode()])
        x=a&15
    return None

def canonical(tmp,M,dist,mode,keep=None):
    for x,i in sorted(M):
        h=replay(tmp,M,dist[0][x]+bytes([i]),mode,keep)
        if h:return h
    return None

def tour(M,dist):
    word=bytearray();u=0
    for x,i,j in product(range(12),range(16),range(16)):
        word.extend(dist[u][x]);word.extend([i,j])
        u=M[M[x,i][0]&15,j][0]&15
    return bytes(word)

def validate(M,states,dist,traces):
    pairs=set();edges=set();raw=set();dec={};installed=set();evidence=Counter()
    for t in traces:
        a=bytes.fromhex(t['input']);b=bytes.fromhex(t['status']);p=t['pipe'].split('.')[:-1]
        x=0
        for j,(i,c,e) in enumerate(zip(a,b,p,strict=True)):
            y=c&15
            if j+1<len(a):pairs.add((x,i,a[j+1]))
            edges.add((x,i))
            check((c,e.encode())==M[x,i],'stamp mismatch')
            raw.add((x,i,c,e))
            check(dec.setdefault((x,i),(c,e))==(c,e),'hidden history')
            if e:installed.add(e)
            if i>=8:check(not e,'veto leak')
            evidence['ticks']+=1
            evidence['veto']+=i>=8
            evidence['write']+=e=='!'
            evidence['migration']+=e in ('A','B')
            evidence['in_drain_swap']+=e in ('A','B') and states[x][1] in (3,4)
            x=y
    check(len(pairs)==3072 and len(edges)==len(raw)==192 and installed=={'!','A','B'},'tour')
    # Compare both directions; each projected row has exactly one model row.
    concrete={(x,i,a,e) for (x,i),(a,e) in dec.items()}
    oracle={(x,i,a,p.decode()) for (x,i),(a,p) in M.items()}
    check(concrete==oracle,'edge sets differ')
    for x,t in enumerate(traces[:192]):
        check(bytes.fromhex(t['input'])==dist[0][x//16]+bytes([x%16]),'canonical')
    return dict(states=12,canonical=192,edges=len(edges),adjacent_pairs=len(pairs),
                effects=dict(evidence),missing=len(oracle-concrete),extra=len(concrete-oracle))

def rank_audit():
    # Exhaust all binary menus at 3 pending states plus an always-settled sink.
    # Two possible actions at each node; each picks a destination 0,1,2 or sink.
    # For each of 4^6 edge assignments test the union of both actions.
    # Path survival versus independent minimum common rank by exhausting 3^3 maps.
    ranks=list(product(range(1,4),repeat=3))
    stats=[0]*4;failure=0
    def duration(E):
        t={0,1,2}
        for h in range(1,4):
            t={y for x in t for y in E[x] if y!=3}
            if not t:return h
        return None
    for code in product(range(4),repeat=6):
        E=list(zip(code[:3],code[3:]))
        actual=duration(E)
        height=min((max(r) for r in ranks if all(y==3 or r[x]>r[y] for x in range(3) for y in E[x])),default=None)
        check(actual==height,'common rank')
        stats[height or 0]+=1
        if actual is None and all(duration([(z,) for z in a]) for a in (code[:3],code[3:])):failure+=1
    check(failure>0,'no separating witness')
    return dict(total=sum(stats),no_common_bound=stats[0],height_1_to_3=stats[1:],
                separate_ok_joint_unbounded=failure)

def test(out):
    M,states=table(out)
    dist={x:paths(M,x) for x in range(12)}
    W=tour(M,dist);traces=[];fails={}
    with tempfile.TemporaryDirectory(prefix='desk-') as tmp:
        check(canonical(tmp,M,dist,'clean',traces) is None,'edge mismatch')
        check(replay(tmp,M,W,'clean',traces) is None,'tour mismatch')
        check(len(traces)==193,'missing trial')
        result=validate(M,states,dist,traces)
        for m in ('stuck','double','silent','renew','false-rearm','edit-on-stop','old-rule'):
            bad=canonical(tmp,M,dist,m)
            check(bad is not None,m)
            fails[m]=bad
        check(canonical(tmp,M,dist,'history') is None,'history should evade the short suite')
        fails['history']=replay(tmp,M,bytes([0,0]),'history')
        check(fails['history'] and replay(tmp,M,W,'history'),'missing history detection')
    for m in ('stuck','silent','double','history'):
        check(fails[m]['expected'][0]==fails[m]['observed'][0],'should preserve status')
    rank=rank_audit()
    for f,d in [('sessions',traces),('failures',fails),('checked',dict(result=result,ranks=rank,access={s:w.hex() for s,w in dist[0].items()}))]:
        (out/(f+'.json')).write_text(json.dumps(d,indent=2,sort_keys=True)+'\n')
    print('Sandbox:',result,flush=True)
    print('Rank audit:',rank,flush=True)
    print('Injected faults rejected:',len(fails),'| hidden history passes all 192 fresh probes before rejection')
if __name__=='__main__':test(Path(sys.argv[1]))
