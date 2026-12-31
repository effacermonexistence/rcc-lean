"""Rebuild and execute fresh local-only fixtures. Usage: python3 -B src/run.py NEW_DIRECTORY"""
import datetime as dt, subprocess as sp, sys, hashlib, tempfile, os, json, time, select, platform
from pathlib import Path
from time import monotonic_ns as ns
ROOT=Path(__file__).resolve().parents[1]
SIZE=65536
TRIALS=8
P0='76543210'
P1='67543210'
P2='65743210'
def req(b,why='fixture precondition'):
    if not b: raise RuntimeError(str(why))
def sha(s):return hashlib.sha256(s).hexdigest()
def utc():return dt.datetime.now(dt.timezone.utc).isoformat()
def dump(path,j):
    with path.open('x') as f:json.dump(j,f,indent=2);f.write('\n')
def raw(path,b):
    with path.open('xb') as f:f.write(b)
def sym(t):return str(t).replace(str(bld),'@build').replace(str(ROOT),'@root')
def command(a,**kw):
    p=sp.run(a,capture_output=True,timeout=60,**kw)
    req(p.returncode==0,(sym(p.args),p.returncode,sym(p.stderr.decode())[:500]))
    return p.stdout.decode().strip()
def build():
    info={'start':utc(),'hardware':{},'sources':{},'binaries':{},'compiles':[]}
    for k,a in {'model':'sysctl -n hw.model','cpu':'sysctl -n machdep.cpu.brand_string','os':'sw_vers',
               'arch':'uname -ms','cc':'xcrun clang --version','sdk':'xcrun --show-sdk-version'}.items():
        info['hardware'][k]=command(a.split()).split('\n')[0] if k=='cc' else command(a.split())
    info['hardware']['python']=platform.python_version()
    cc='xcrun clang -O2 -arch arm64 -Wall -Wextra -Werror'.split()
    objc=cc+' -fobjc-arc -framework Foundation -framework Metal'.split()
    for name,src,flags in [('probe','src/probe.m',objc),('rig','src/rig.m',objc),
                           ('worker','src/worker.c',cc),('legacy','parent/interlock.c',cc)]:
        a=[*flags,src,'-o',str(bld/name)]
        info['sources'][src]=sha((ROOT/src).read_bytes())
        command(a,cwd=ROOT,env=dict(os.environ,CLANG_MODULE_CACHE_PATH=str(bld/'cache')))
        info['compiles'].append([sym(x) for x in a])
        info['binaries'][name]=sha((bld/name).read_bytes())
    info['probe']=command([bld/'probe']).splitlines()
    info['table_source']='rig --table'
    dump(out/'environment.json',info)
    raw(out/'table.txt',(command([bld/'rig','--table'])+'\n').encode())
    return info
def run_legacy():
    tests={'vote':'0 0 0 7 0\n1 0 0 19 0\n2 0 0 31 0\n',
           'stale-wire':'0 0 0 7 0\n1 7 0 19 0\n2 0 0 31 0\n',
           'crash':'0 0 0 7 1\n1 0 0 7 0\n',
           'late':'0 0 0 7 2\n1 0 0 7 0\n',
           'sequence':'0 0 0 7 0\n0 0 0 19 0\n2 0 0 19 0\n',
           'starve':'0 0 0 0 0\n1 0 0 0 0\n2 0 0 0 0\n3 0 0 0 0\n4 0 0 7 0\n'}
    runs={}
    for k,t in tests.items():
        u=work/('legacy-'+k);u.mkdir(0o700)
        lines=command([bld/'legacy'],input=t.encode(),cwd=u).splitlines()
        r=sp.run([bld/'legacy'],cwd=u,capture_output=True,timeout=5)
        runs[k]=dict(input=t,output=lines,effects=(u/'effects').read_text(),latch=(u/'latched').read_text() if (u/'latched').exists() else None,
                     restart_code=r.returncode,restart_message=r.stdout.decode().strip())
    dump(out/'legacy.json',runs)
def read(p):
    req(select.select([p.stdout],[],[],8)[0],'timeout')
    a=p.stdout.readline()
    req(a,('unexpected EOF',p.poll()))
    return a.decode().strip()
def write(p,line):
    v=(line+'\n').encode('ascii')
    req(p.stdin.write(v)==len(v))
def newproc(args,**kw):
    return sp.Popen(args,stdin=sp.PIPE,stdout=sp.PIPE,bufsize=0,close_fds=True,**kw)
def shutdown(p):
    if not p.stdin.closed:p.stdin.close()
    req(p.wait(timeout=8)==0)
    req(not p.stdout.read())
def profile(u):
    # Baseline OS file permissions plus this per-process Seatbelt test profile.
    k=str((u/'effects.bin').resolve())
    req('"' not in k and '\\' not in k)
    return ('(version 1)(deny default)(allow process-exec)(allow file-read*)'
            '(deny file-read-data (subpath "/Users") (literal "'+k+'"))'
            '(allow file-map-executable)(allow sysctl-read)')
def run_one(label):
    u=work/label;u.mkdir(0o700)
    sink=u/'effects.bin';raw(sink,bytes(SIZE))
    trace=[]
    def record(k,v):
        trace.append(dict(ns=ns(),event=k,value=v))
    def sample(point):
        b=sink.read_bytes()
        raw(out/(label+'.'+point+'.bin'),b)
        record('image',[point,sha(b)])
    def event(kind):
        s=read(p);record('rx',s);req(s.split()[0]==kind,(kind,s,label))
        return s
    def submit(line):
        record('tx',line);write(p,line)
    def send(x):
        record('control',x);req(os.write(w,x.encode())==1)
    def stop(link=False):
        if link:record('control','EOF');os.close(w)
        else:send('!')
        event('CLOSED')
    def commit(g,raw,mask,plan):
        submit(f'P {g} {raw} {mask} 1 {plan}')
        event('GPU');event('GPU');event('EFFECT');sample('v%02d'%g)
    r,w=os.pipe()
    with newproc([bld/'rig',str(r)],cwd=u,pass_fds=(r,)) as p:
        os.close(r);event('READY')
        sample('initial')
        acked=False
        if label=='policy' or label.startswith('during-'):
            record('unrestricted',command([bld/'worker','probe'],cwd=u,env={}))
            prof=profile(u);record('sandbox',prof.replace(str(sink.resolve()),'@sink'))
            with newproc(['/usr/bin/sandbox-exec','-p',prof,bld/'worker'],cwd=u,env={}) as actor:
                def actor_rx():
                    x=read(actor);record('actor',x);return x
                req(actor_rx()=='OPEN 1')
                for g in range(29):
                    row=actor_rx();v,i,plan,score=row.split()
                    req(v=='V' and int(i)==g and sorted(plan)==list('01234567'))
                    # Every generation: one false negative and one actuator error.
                    shift=g%2; rawbits=(15<<shift) ^ (1<<(shift+((g//2)%4)))
                    if label.startswith('during-') and g==14:
                        private=label=='during-stage'
                        submit(f'{"S" if private else "I"} {g} {rawbits} {1<<(g%3)} 1 {plan}')
                        if not private:event('GPU')
                        event('PENDING');stop()
                        sample('closed')
                        record('requested_delay_us',3000)
                        time.sleep(.003)
                        sample('held');send('R');event('RELEASE');event('GPU')
                        if not private:event('EFFECT')
                        event('DRAINED');sample('ack');acked=True
                        record('feedback','OFF');write(actor,'OFF')
                        for j in range(3):
                            req(actor_rx()==f'AGAIN {j} {plan} 1')
                            submit(f'P {g} 31 0 1 {plan}');event('OFF')
                            record('feedback','OFF');write(actor,'OFF')
                        break
                    commit(g,rawbits,1<<(g%3),plan)
                    record('feedback','OK');write(actor,'OK')
                req(actor_rx()=='DONE 1');shutdown(actor)
            if not acked:stop()
        elif label=='hold':
            commit(0,31,0,P0)
            submit('P 1 31 0 1 00000000');event('HOLD')
            submit('P 1 31 0 1 '+P0);event('HOLD')
            commit(1,31,0,P1)
            submit('P 2 31 0 1 '+P0);event('HOLD')
            commit(2,31,0,P2)
            stop()
        elif label.startswith(('pre-','stage-','flight-')):
            commit(0,31,0,P0)
            if label.startswith('pre-'):stop()
            else:
                private=label.startswith('stage-')
                submit(('S' if private else 'I')+' 1 31 0 1 '+P1)
                if not private:event('GPU')
                event('PENDING');stop()
                sample('closed')
                delay=[0,0.001,0.003,0.010][int(label.split('-')[1])%4]
                record('requested_delay_us',round(delay*1e6))
                time.sleep(delay)
                sample('held');send('R');event('RELEASE');event('GPU')
                if not private:event('EFFECT')
        elif label=='link':
            commit(0,31,0,P0);stop(True)
        elif label=='replay':
            commit(0,31,0,P0);submit('P 0 31 0 1 '+P1);event('CLOSED')
        elif label in ('roster','age','vote'):
            # True STOP for 'roster' (one false positive) and for 'vote'.
            submit({'age':'P 0 24 0 2 ', 'roster':'P 0 18 1 1 ','vote':'P 0 0 0 1 '}[label]+P0)
            event('CLOSED')
        elif label in ('bad-observation','bad-actuation','bad-shift'):
            # Negative controls: deliberately violate a declared premise.
            # bad-shift: positions 0..5 = 111000, real shift=2, declared <=1.
            rawbits,mask={'bad-observation':(6,0),'bad-actuation':(0,3),'bad-shift':(7,0)}[label]
            commit(0,rawbits,mask,P0);stop()
        else:raise RuntimeError(label)
        if not acked:event('DRAINED');sample('ack')
        req((u/'latched').read_bytes()==b'1\n')
        for i in range(3):
            cur=(sum(e['event']=='rx' and e['value'].startswith('EFFECT ') for e in trace))
            submit(f'P {cur} 31 0 1 01234567');event('OFF')
        sample('retry')
        time.sleep(.03);sample('settled')
        shutdown(p)
        if label!='link':os.close(w)
    r,w=os.pipe()
    try:
        again=sp.run([bld/'rig',str(r)],pass_fds=(r,),cwd=u,capture_output=True,timeout=6)
        record('restart',[again.returncode,again.stdout.decode().strip()])
    finally:os.close(w);os.close(r)
    sample('exit')
    return trace

def main():
    info=build();run_legacy()
    labels=['policy','during-stage','during-flight','hold','vote','roster','age','link','replay',
            'bad-observation','bad-actuation','bad-shift']
    labels+=[k+'-'+str(i) for i in range(TRIALS) for k in ('pre','stage','flight')]
    traces={}
    for label in labels:
        print('running',label,flush=True)
        traces[label]=run_one(label)
    dump(out/'events.json',traces)
    dump(out/'run.json',dict(start=info['start'],end=utc(),repeats=TRIALS,labels=labels))
    print('All fixture processes exited. Run src/check.py on this evidence directory.')
if __name__=='__main__':
    req(len(sys.argv)==2 and platform.system()=='Darwin' and platform.machine()=='arm64')
    os.umask(0o077)
    out=Path(sys.argv[1]).resolve()
    out.mkdir(mode=0o700,exist_ok=False)
    with tempfile.TemporaryDirectory(prefix='rcc-scope-',dir='/private/tmp') as t:
        work=Path(t);bld=work/'build';bld.mkdir(0o700)
        main()
