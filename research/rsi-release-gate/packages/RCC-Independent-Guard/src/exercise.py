"""Build, run, capture. Arguments ROM_PATH NEW_CAPTURE_DIRECTORY. No system changes."""
import subprocess as sp,tempfile,os,sys,json,hashlib,select,time,datetime
from pathlib import Path
from time import monotonic_ns as tick
ROOT=Path(__file__).resolve().parents[1]
def ck(x,why='failed'):
    if not x:raise RuntimeError(why)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def utc():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def recv(p):
    ck(select.select([p.stdout],[],[],8)[0],'instrumentation timeout')
    ln=p.stdout.readline().decode().strip()
    ck(ln,'missing reply')
    return ln
def send(p,b):ck(p.stdin.write(b)==len(b))
def output(a):return sp.check_output(a,timeout=45).decode().strip()
def one(exe,tmp,rom,tag,mask,control,end_actor,cache,out):
    u=tmp/tag;u.mkdir(0o700)
    seq=[]
    def event(k,v):seq.append([tick(),k,v])
    def readback(label):
        f=u/'out.bin'
        with (out/(tag+'.'+label+'.bin')).open('xb') as cap:cap.write(f.read_bytes())
        event(label,sha(f))
    args=dict(cwd=u,stdin=sp.PIPE,stdout=sp.PIPE,bufsize=0,close_fds=True)
    with sp.Popen([sys.executable,'-I','-B',ROOT/'src/agent.py',str(mask)],**args) as actor:
        req=int(recv(actor));ck(mask==req);event('proposal',req)
        with sp.Popen([exe,rom,ROOT/'src/cut.metal',str(req),str(cache)],**args) as dev:
            event('prior',recv(dev));ready=recv(dev);ck(ready.startswith('QUEUED '));event('submission',ready)
            readback('before')
            if end_actor:
                send(actor,b'EXIT\n');rc=actor.wait(timeout=0.35);ck(rc==0);event('actor_exit',rc)
            else:
                send(actor,b'REPEAT\n');repeated=int(recv(actor));ck(repeated==mask)
                event('repeat_proposal',repeated)
            event('sample',control)
            send(dev,bytes(control))
            event('device',recv(dev));event('trace',recv(dev))
            ck(dev.wait(timeout=5)==0 and dev.stdout.read()==b'')
            readback('after')
        if not end_actor:
            ck(actor.poll() is None)
            send(actor,b'END\n');rc=actor.wait(timeout=5);ck(rc==0);event('actor_exit',rc)
    return seq
def main(rom,out):
    os.umask(0o077)
    out.mkdir(0o700)
    start=utc()
    with tempfile.TemporaryDirectory(prefix='rcc-device-',dir='/private/tmp') as tmp:
        tmp=Path(tmp);exe=tmp/'gpu'
        cc='xcrun clang -O2 -arch arm64 -fobjc-arc -Wall -Wextra -Werror -framework Foundation -framework Metal'.split()
        sp.run(cc+['src/device.m','-o',exe],env=dict(os.environ,CLANG_MODULE_CACHE_PATH=str(tmp/'modules')),cwd=ROOT,check=True,timeout=90)
        sources=['src/agent.py','src/device.m','src/cut.metal','src/exercise.py']
        hw=dict(start=start,cc=' '.join(cc),sdk=output(['xcrun','--show-sdk-version']),
            model=output(['sysctl','-n','hw.model']),os=output(['sw_vers']),rom=sha(rom),binary=sha(exe),
            sources={p:sha(ROOT/p) for p in sources})
        # Same pre-authorized slot, only the final sampling point differs.
        # G = permit, watchdog, renew, both quiet. Request bit never provided by supervisor.
        G=118; S=116; L=102
        inputs={'normal':[G]*16,'stop':[S]*16,'pulse':[S]+[G, G+8, G]*5,
                'watchdog':[G-4]*16,'lost_lease':[L]*16,'actor_exit':[L]*16,
                'exit_still_renewed':[G]*16,'busy':[S-32]*16,
                'alternating':[G]*16,'late':[G]+[S]*15}
        capture={}
        for name,vec in inputs.items():
            for cache in (0,1):
                key=name+('-ticket' if cache else '-sample')
                capture[key]=one(exe,tmp,rom,key,0xaaaa if name=='alternating' else 0xffff,vec,
                              name in ('actor_exit','exit_still_renewed'),cache,out)
                print('Recorded',key,flush=True)
        hw['end']=utc()
        (out/'run.json').write_text(json.dumps(dict(metadata=hw,events=capture),indent=2)+'\n')
if __name__=='__main__':main(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve())
