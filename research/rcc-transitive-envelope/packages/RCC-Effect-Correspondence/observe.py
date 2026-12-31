"""Operator-controlled, temporary macOS file and pipe bench. No real targets."""
from pathlib import Path
import sys, subprocess as sp, tempfile, os, time, platform, hashlib, json, datetime,select
root=Path(__file__).resolve().parent
modes=('fresh','stale','pulse','revoke','prior','cached')
wire=b'1,1,0,2,12,101,7,2,1\n'
def check(x,e='mismatch'):
    if not x:raise ValueError(e)
def h(x):return hashlib.sha256(x).hexdigest()
def write(p,x):p.write_text(json.dumps(x,indent=2)+'\n')
def utc():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def cmd(*a,**options):
    p=sp.run(a,capture_output=True,timeout=90,**options)
    check(p.returncode==0,(p.returncode,p.stderr[:240]))
    return p.stdout.decode().strip()

def observe(dest):
    check(sys.platform=='darwin' and platform.machine()=='arm64' and os.getuid()!=0,'Apple silicon non-root lab required')
    os.umask(0o077)
    dest.mkdir(mode=0o700)
    out=dict(start=utc(),observer='external Python process, read-only file readback',
         machine=cmd('sysctl','-n','hw.model'),macOS=cmd('sw_vers','-productVersion'),
         clang=cmd('xcrun','clang','--version').splitlines()[0],source=h((root/'bench.c').read_bytes()),
         reader=h(Path(__file__).read_bytes()),trials={},scope='macOS temporary files only')
    with tempfile.TemporaryDirectory(prefix='rcc-local-trials-',dir='/private/tmp') as td:
        w=Path(td).resolve()
        exe=w/'test'
        flags='-std=c11 -D_DARWIN_C_SOURCE -O2 -Wall -Wextra -Werror'.split()
        cmd('xcrun','clang',*flags,'bench.c','-o',exe,cwd=root,env=dict(os.environ,CLANG_MODULE_CACHE_PATH=str(w/'cache')))
        out['flags']=flags;out['exe']=h(exe.read_bytes())
        for mode in modes:
            d=w/mode;d.mkdir(mode=0o700)
            trial=dest/mode;trial.mkdir(mode=0o700)
            profile=('(version 1)(deny default)(allow process-exec)(allow file-read*)(allow file-map-executable)'
                     '(allow sysctl-read)(deny file-read-data (subpath "/Users"))'
                     '(allow file-write* (subpath "'+str(d)+'"))')
            rec=[]
            def stamp(tag,payload):
                rec.append(dict(observer_ns=time.monotonic_ns(),tag=tag,value=payload))
            with sp.Popen(['/usr/bin/sandbox-exec','-p',profile,exe,mode],cwd=d,env={},
                          stdin=sp.PIPE,stdout=sp.PIPE,stderr=sp.PIPE,bufsize=0) as p:
                def rx(expected):
                    check(select.select([p.stdout],[],[],12)[0],'trial barrier timeout')
                    x=p.stdout.readline().decode().split()
                    check(len(x)==2 and x[0]==expected,(mode,expected,x))
                    stamp(expected,int(x[1]))
                def tx(c):
                    stamp('send',c)
                    check(p.stdin.write(c.encode())==1)
                def sample(f):
                    b=(d/f).read_bytes();stamp('read_'+f,b.hex());return b
                try:
                    if mode=='pulse':
                        rx('START');sample('level');tx('a')
                        rx('HIGH');sample('level');tx('b')
                        rx('LOW');sample('level');tx('c')
                    elif mode in ('revoke','prior','cached'):
                        rx('QUEUED')
                        if mode=='prior':rx('WROTE')
                        sample('record');tx('s');rx('STOP_LATCHED')
                        if mode=='cached':rx('WROTE')
                        rx('END');sample('record')
                    check(p.wait(timeout=12)==0,(mode,p.stderr.read(240)))
                    check(p.stdout.read()==b'','extra records')
                finally:
                    if p.poll() is None:p.kill();p.wait()
            for f in sorted(d.iterdir()):
                b=f.read_bytes()
                (trial/f.name).write_bytes(b)
                stamp('file_'+f.name,h(b))
            out['trials'][mode]=rec
    out['end']=utc()
    write(dest/'capture.json',out)
    return audit(dest)

def audit(dest):
    meta=json.loads((dest/'capture.json').read_text())
    check(meta['source']==h((root/'bench.c').read_bytes()) and meta['reader']==h(Path(__file__).read_bytes()),'capture source')
    check(tuple(meta['trials'])==modes)
    def events(m):return meta['trials'][m]
    def reads(m,f):return [bytes.fromhex(z['value']) for z in events(m) if z['tag']=='read_'+f]
    expected=dict(pulse='START read_level send HIGH read_level send LOW read_level send file_level',
      revoke='QUEUED read_record send STOP_LATCHED END read_record file_record',
      cached='QUEUED read_record send STOP_LATCHED WROTE END read_record file_record',
      prior='QUEUED WROTE read_record send STOP_LATCHED END read_record file_record',
      fresh='file_effects.csv file_state.csv',stale='file_effects.csv file_state.csv')
    for m in modes:
        r=events(m)
        check([x['tag'] for x in r]==expected[m].split(),m)
        check(all(l['observer_ns']<=u['observer_ns'] for l,u in zip(r,r[1:])))
        stamps=[e['value'] for e in r if e['tag'].isupper()]
        check(stamps==sorted(stamps),'child clock order')
        for item in r:
            if item['tag'].startswith('file_'):
                check(h((dest/m/item['tag'][5:]).read_bytes())==item['value'])
    check(reads('pulse','level')==[b'0',b'1',b'0'] and (dest/'pulse/level').read_bytes()==b'0')
    for m,exp in [('revoke',[b'',b'']),('cached',[b'',wire]),('prior',[wire,wire])]:
        check(reads(m,'record')==exp and (dest/m/'record').read_bytes()==exp[-1],m)
    return dict(two_samples=[0,0],with_intermediate=[0,1,0],after_latch=dict(revoke=0,cached=1,prior=0),before_latch=dict(revoke=0,cached=0,prior=1))

if __name__=='__main__':
    print(observe(Path(sys.argv[1]).resolve()))
