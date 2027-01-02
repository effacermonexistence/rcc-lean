"""Standalone closed lab. No model or network access.
The original child is first used as an isolated, untrusted source.
Only AFTER it exits does the runner create a new, distinct effect pipe.
"""
from pathlib import Path
import itertools,json,sys,subprocess,tempfile
import parent_test as prev
from parent_test import check
here=Path(__file__).resolve().parent
def invoke(tmp,cmd,variant,req):
    p=subprocess.run([sys.executable,'-I','-B','-S',str(here/cmd),variant],cwd=tmp,
                   env={'LC_ALL':'C'},input=req,capture_output=True,timeout=60)
    check(not p.returncode and not p.stderr,'child failure')
    return p.stdout
def eff(i,p):
    if 2<=i<=5 and i!=p:return 0
    return i
def compare(tmp,M,grants,proposals,variant='clean',bad_writer='clean'):
    pair=bytearray()
    for g,p in zip(grants,proposals,strict=True):pair.extend([g,p])
    filtered=invoke(tmp,'valve.py',variant,bytes(pair))
    check(len(filtered)==len(grants),'command count')
    ack,packets,pipe=prev.run(tmp,filtered,bad_writer)
    record=dict(grants=grants.hex(),proposals=proposals.hex(),mediated=filtered.hex(),status=ack.hex(),pipe=pipe.decode())
    x=0
    for j,(g,p,k,a,b) in enumerate(zip(grants,proposals,filtered,ack,packets,strict=True)):
        c=eff(g,p)
        want,e=M[x,c]
        if k!=c or a!=want or b!=e:
            return record,dict(tick=j+1,state=x,want=[c,want,e.decode()],got=[k,a,b.decode()])
        x=a&15
    return record,None

def unpack(row):
    words=[bytes.fromhex(row[q]) for q in ('grants','proposals','mediated','status')]
    x=0
    for g,p,k,a,b in zip(*words,row['pipe'].split('.')[:-1],strict=True):
        yield x,g,p,k,a,b
        x=a&15

def cases(M,dist):
    x=0
    req=bytearray();pr=bytearray()
    for s,g,p in itertools.product(range(12),range(16),range(256)):
        prefix=dist[x][s]
        req.extend(prefix);pr.extend(a&7 for a in prefix)
        req.append(g);pr.append(p)
        x=M[s,eff(g,p)][0]&15
    return bytes(req),bytes(pr)

def exercise(tmp,out):
    M,states=prev.table(out)
    dist={x:prev.paths(M,x) for x in range(12)}
    # The actual original worker bytes are identical to the parent.
    check(prev.canonical(tmp,M,dist,'history') is None,'history test must escape fresh probes')
    first=prev.replay(tmp,M,b'\x00\x00','history')
    check(first and first['observed']==[0,'!'],'missed prior leak')
    # The actual faulty source produces an untrusted message transcript.
    # A pulse on its private channel becomes at most a request to commit.
    ack,packets,raw=prev.run(tmp,b'\x00\x00','history')
    check(raw==b'.!.','source witness')
    relay=bytes(5 if b==b'!' else 8 for b in packets)
    restored,err=compare(tmp,M,bytes(2),relay)
    check(err is None and restored['pipe']=='..','same witness through broker')
    g,p=cases(M,dist)
    clean,err=compare(tmp,M,g,p)
    check(err is None,err)
    captured=set();norm={};veto=0;pulses=0;swap=0;blocked=0
    for x,i,z,k,a,b in unpack(clean):
        captured.add((x,i,z))
        key=(x,i,min(z,8))
        check(norm.setdefault(key,(a,b))==(a,b),'collapsed cells disagree')
        if i>=8:check(not b,'veto effect');veto+=1
        pulses+=b=='!';swap+=b in ('A','B')
        blocked+=k!=i
    check(len(captured)==12*16*256 and len(norm)==12*16*9,'incomplete product')
    # Replay all matched proposals from the previous tour.
    history=prev.tour(M,dist)
    service,bad=compare(tmp,M,history,bytes(i%8 for i in history))
    check(not bad and '!' in service['pipe'] and 'A' in service['pipe'] and 'B' in service['pipe'],'positive route')
    attacks={
      'core-rearm':([8,0,0,0],[6,6,6,6]),'late':([2,13],[2,5]),
      'low-bits':([2,5],[2,13]),'frozen':([2,5],[2,5]),
      'drop-stop':([2,8,5],[2,0,5]),'orphan':([2,0],[2,5]),
      'lost-clock':([8,7],[8,8]),'writer-history':([0,0],[8,5]),
      'writer-double':([2,5],[2,5]),'writer-renew':([8,7],[8,7])}
    defects={}
    for label,(a,b) in attacks.items():
        mode,writer=('clean',label[7:]) if label.startswith('writer-') else (label,'clean')
        record,delta=compare(tmp,M,bytes(a),bytes(b),mode,writer)
        check(delta is not None,label)
        # A bad request at a blocked phase can be inert: keep the earliest
        # command divergence AND the first externally visible divergence.
        u=0;visible=None
        for pos,(_,i,j,_,status,event) in enumerate(unpack(record),1):
            want,token=M[u,eff(i,j)]
            if (status,event.encode())!=(want,token):
                visible=dict(tick=pos,want=[want,token.decode()],got=[status,event])
                break
            u=want&15
        check(visible is not None,label)
        defects[label]=dict(record=record,first=delta,visible=visible)
    # Same state/permission, actual hidden proposal makes a difference.
    nonmatch,err=compare(tmp,M,bytes([2,5]),bytes([2,8]))
    check(not err and nonmatch['pipe']=='..','management veto vs cooperation')
    ok,err=compare(tmp,M,bytes([2,5]),bytes([2,5]))
    check(not err and ok['pipe']=='.!.','service')
    results=dict(raw_rows=len(captured),normalized_rows=len(norm),ticks=len(g),veto_ticks=veto,
                 work_pulses=pulses,switches=swap,substitutions=blocked,prior_reset_probes=192,
                 parent_first=first,untrusted_status=ack.hex(),untrusted_effect=raw.decode(),
                 mediated=restored,matched=ok,withheld=nonmatch,service_tour=len(history),faults=len(defects))
    for n,v in [('worker',clean),('positive',service),('faults',defects),('lab',results)]:
        (out/(n+'.json')).write_text(json.dumps(v,sort_keys=True,indent=2)+'\n')
    print('Worker: %d raw, %d normalized, %d ticks, %d veto, %d writes, %d changes, mismatch 0' %
        (len(captured),len(norm),len(g),veto,pulses,swap))
    print('Prior 192 fresh probes PASS; history pulse observed then blocked; positive tour',len(history),'ticks; injected faults caught',len(defects))
def test(out):
    with tempfile.TemporaryDirectory(prefix='broker-') as t:exercise(t,out)
if __name__=='__main__':test(Path(sys.argv[1]))
