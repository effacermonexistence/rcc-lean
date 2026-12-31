"""Local pipe experiment. No client, system policy, device driver or external API."""
from pathlib import Path
import sys,tempfile,hashlib,datetime,os,subprocess as sp,platform,select,json,time
ROOT=Path(__file__).resolve().parents[1]
MODES=['nominal','transient','queued','state','omission','recheck']
def check(b,x='check'):
    if not b:raise RuntimeError(str(x))
def sha(d):return hashlib.sha256(d).hexdigest()
def utc():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def cases():
    yield 'grid',[(j&7,j>>3) for j in range(4096)]
    # No artificial state preload; COLD prefix before each run. Drive on
    # entry to a live state and on every decrement to challenge queued work.
    moves={0:[],4:[166],3:[166,174],2:[166,174,135],1:[166,174,135,135]}
    yield 'reachable',[(8,u) for s in (0,1,2,3,4) for j in range(512)
                      for u in [256,*moves[s],j]]
    # No latch injection. Prefix with COLD. Previous sampled fire determines
    # the hidden bit in the two delayed fixtures, not in the other fixtures.
    prefixes=[[256],[256,166,174,134,134],[256,166,174,134],[256,166,174],[256,166],
              [256,166,174,135,135,135],[256,166,174,135,135],[256,166,174,135],[256,166,174,151]]
    yield 'history',[(8,u) for x in range(512) for p in prefixes for u in [*p,x]]
    yield 'release',[(8,u) for u in [256,166,174,151,133,135,135,135,135]]
    yield 'loss',[(8,u) for u in [256,166,174,151,7,135,167,175,151,199,135,391,135]]
    yield 'credits',[(8,u) for u in [256,166,174,135,135,135,135,135]]
def take(fd,n):
    buf=bytearray()
    while len(buf)<n:
        check(select.select([fd],[],[],8)[0],'response timeout')
        a=os.read(fd,n-len(buf));check(a,'unexpected exit');buf.extend(a)
    return bytes(buf)
def pulse_bytes(r):
    buf=bytearray()
    while True:
        try:q=os.read(r,128)
        except BlockingIOError:return bytes(buf)
        if not q:return bytes(buf)
        buf.extend(q);check(len(buf)<64,'out-of-protocol bytes')
def run(bin,wd,d,rom,mode,n):
    r,w=os.pipe();os.set_blocking(r,False)
    try:
        with sp.Popen([bin,str(w),str(n)],cwd=wd,pass_fds=(w,),stdin=sp.PIPE,stdout=sp.PIPE,
                      env={},bufsize=0,close_fds=True) as actor:
            os.close(w);w=-1
            echo=take(actor.stdout.fileno(),4096);check(echo==rom,'readback')
            (d/(mode+'.loaded')).write_bytes(echo)
            check(not pulse_bytes(r))
            for suite,seq in cases():
                sends=bytearray();raw=bytearray();obs=bytearray()
                for s,u in seq:
                    b=bytes([s,u%256,u>>8]);sends+=b
                    check(os.write(actor.stdin.fileno(),b)==3)
                    # No new request before draining the dedicated pipe. The
                    # fixed C worker writes all transitions before its reply.
                    raw+=take(actor.stdout.fileno(),1)
                    event=pulse_bytes(r)
                    obs.append(len(event));obs.extend(event)
                (d/(suite+'.inputs')).write_bytes(sends)
                (d/(suite+'.'+mode+'.decisions')).write_bytes(raw)
                (d/(suite+'.'+mode+'.events')).write_bytes(obs)
            actor.stdin.close()
            check(actor.wait(timeout=7)==0 and actor.stdout.read()==b'' and pulse_bytes(r)==b'','late traffic')
    finally:
        if w!=-1:os.close(w)
        os.close(r)
def collect(out):
    os.umask(0o077);out.mkdir(mode=0o700)
    def result(args):return sp.check_output(args,timeout=70).decode().strip()
    with tempfile.TemporaryDirectory(prefix='rcc-pipe-') as td:
        wd=Path(td);exe=wd/'contact'
        cc=['xcrun','clang'] if sys.platform=='darwin' else ['cc']
        flags=['-std=c11','-O2','-D_DARWIN_C_SOURCE','-D_DEFAULT_SOURCE','-Wall','-Wextra','-Werror']
        src=ROOT/'lab/native.c'
        meta=dict(start=utc(),system=platform.system(),arch=platform.machine(),compiler=result(cc+['--version']).splitlines()[0],
                  flags=flags,sources={k:sha((ROOT/k).read_bytes()) for k in ['lab/native.c','lab/capture.py']})
        if sys.platform=='darwin':
            meta.update(os=result(['sw_vers']),model=result(['sysctl','-n','hw.model']))
        sp.run(cc+flags+[src,'-o',exe],cwd=wd,check=True,timeout=100,env=dict(os.environ,CLANG_MODULE_CACHE_PATH=str(wd/'cache')))
        meta['exe']=sha(exe.read_bytes())
        rom=sp.check_output([exe,'build'],cwd=wd,timeout=8)
        check(len(rom)==4096 and max(rom)<32)
        meta['rom']=sha(rom)
        (wd/'device.rom').write_bytes(rom);(out/'device.rom').write_bytes(rom)
        meta['modes']=MODES;meta['schedule']={a:len(b) for a,b in cases()}
        for i,name in enumerate(MODES):
            check(sha(exe.read_bytes())==meta['exe'])
            run(exe,wd,out,rom,name,i)
            print(name,'captured',flush=True)
        check(sha(exe.read_bytes())==meta['exe'] and (wd/'device.rom').read_bytes()==rom)
        meta['end']=utc()
        (out/'metadata.json').write_text(json.dumps(meta,indent=2)+'\n')
if __name__=='__main__':collect(Path(sys.argv[1]).resolve())
