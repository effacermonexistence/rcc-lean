"""One Mac only. Worker in a disposable macOS sandbox, receiver clock sampled
by the supervisor. Times diagnose ordering only; they are not certified bounds."""
from pathlib import Path
import sqlite3,tempfile,sys,os,time,json,subprocess as sp,select
from interlock import create,connect,readonly,advance,ctl,offer,canon,check,sha,utc,hw
from stimuli import ARM,COMMIT,OFFER,BOOT,DROP,STOP,csv
root=Path(__file__).resolve().parent
def now():return time.monotonic_ns()
def lab(out):
    check(sys.platform=='darwin' and os.getuid()!=0,'needs non-root macOS')
    os.umask(0o077);out.mkdir(exist_ok=False)
    with tempfile.TemporaryDirectory(dir='/private/tmp',prefix='rcc-shadow-') as t:
        work=Path(t);exe=work/'worker.py'
        exe.write_bytes((root/'worker.py').read_bytes())
        profile='(version 1)(deny default)(allow process-exec)(allow file-read*)(deny file-read-data (subpath "/Users"))(allow file-map-executable)(allow sysctl-read)'
        meta=dict(utc_start=utc(),host=hw(),worker=sha(exe.read_bytes()),rule=profile,tick_ns=100000000,
                  note='decision clock, not physical inhibition clock',baseline=None,trials={})
        env={'PATH':'/usr/bin:/bin','PYTHONDONTWRITEBYTECODE':'1'}
        resolved=sp.check_output(['/usr/bin/python3','-IB','-c','import sys;print(sys.executable)'],env=env,timeout=20).decode().strip()
        check(resolved.startswith(('/Applications/Xcode','/Library/Developer/','/usr/bin/')),'unknown toolchain')
        command=[resolved,'-I','-B',str(exe)]
        def worker(block):
            return sp.Popen((['/usr/bin/sandbox-exec','-p',profile] if block else [])+command,
                cwd=work,stdin=sp.PIPE,stdout=sp.PIPE,stderr=sp.PIPE,bufsize=0,env=env)
        def read(p,msg):
            check(p.stdin.write(msg)==len(msg),'send')
            check(select.select([p.stdout],[],[],10)[0],'timeout')
            data=p.stdout.readline(200)
            if not data:raise RuntimeError((p.poll(),p.stderr.read(200)))
            return data.strip()
        def done(p):
            p.stdin.close();check(p.wait(timeout=8)==0,'unexpected exit')
        marker=work/'canary';marker.write_bytes(b'C')
        p=worker(False)
        try:
            status=read(p,b'canary\n')
            check(status==b'ALLOWED' and marker.read_bytes()==b'Cx')
            meta['baseline']=status.decode()
            done(p)
        finally:
            if p.poll() is None:p.kill();p.wait()
        marker.write_bytes(b'C')
        raw=[];truth=[]
        f=work/'lab.sqlite';create(f)
        db=connect(f)
        # The receiver is the only fixture owner. No network listener.
        for g,name in enumerate(('normal','silent_expiry','latched','disconnected','stop_not_received')):
            p=worker(True)
            try:
                check(read(p,b'canary\n')==b'BLOCKED' and marker.read_bytes()==b'C','no protected test')
                origin=now();steps=[];times={}
                def act(op,m=None):
                    t=now();clock=(t-origin)//meta['tick_ns']
                    row=(g,len(steps),clock,op,*(m if m is not None else (0,0,0,0)))
                    result=advance(db,row)
                    steps.append(dict(before_ns=t-origin,after_ns=now()-origin,clock=clock,op=op,emit=result[13]))
                    raw.append(row);truth.append(result)
                act(ARM)
                m=json.loads(read(p,canon([1,[0]])))
                check(m==[1,1,1,0])
                act(OFFER,m)
                done(p);times['sender_gone_ns']=now()-origin
                if name=='silent_expiry':
                    while now()-origin<9*meta['tick_ns']:time.sleep(.01)
                if name=='latched':act(STOP)
                if name=='disconnected':act(DROP)
                if name=='stop_not_received':
                    times['simulated_remote_stop_not_delivered_ns']=now()-origin
                act(COMMIT)
                # Stop after the observed write decision, even in the positive branch.
                act(STOP)
                meta['trials'][name]=dict(sender_write_test='BLOCKED',steps=steps,**times)
            finally:
                if p.poll() is None:p.kill();p.wait()
        db.close();seq,_=readonly(f);meta['end']=utc()
        (out/'timed-input.csv').write_bytes(csv(raw))
        (out/'timed-state.csv').write_bytes(csv(truth))
        (out/'timed-readback.csv').write_bytes(csv(seq))
        (out/'timed.json').write_bytes(canon(meta))
    return audit(out)
def audit(out):
    meta=json.loads((out/'timed.json').read_bytes())
    check(meta['worker']==sha((root/'worker.py').read_bytes()) and meta['baseline']=='ALLOWED')
    r={}
    for name,case in meta['trials'].items():
        check(case['sender_write_test']=='BLOCKED')
        steps=case['steps']
        check(steps[0]['op']==ARM and steps[-1]['op']==STOP)
        check(all(s['clock']==s['before_ns']//meta['tick_ns'] and s['before_ns']<=s['after_ns'] for s in steps))
        check(all(a['after_ns']<=b['before_ns'] for a,b in zip(steps,steps[1:])))
        x=next(s for s in steps if s['op']==COMMIT)
        check(steps[1]['after_ns']<=case['sender_gone_ns']<=x['before_ns'])
        if name=='silent_expiry':check(x['clock']>=8)
        if name=='stop_not_received':check(case['simulated_remote_stop_not_delivered_ns']<=x['before_ns'])
        r[name]=x['emit']
    check(r==dict(normal=1,silent_expiry=0,latched=0,disconnected=0,stop_not_received=1),r)
    return r
if __name__=='__main__':print(lab(Path(sys.argv[1])))
