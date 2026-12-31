"""Local, bounded Apple Metal workload. Only synthetic bytes enter the records."""
import sys,os,shutil,select,time,gzip,json,hashlib,subprocess as sp,tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parent
# name, schedule, local synthetic stop at (phase, batch); no unplug/OS power change
profiles=(("split","D",None),("joined","J",None),("stop_joined","J",("SUBMITTED",0)),
          ("stop_second","D",("SUBMITTED",1)),("late","J",("COMMITTED",0)))
def check(cond,msg='bad record'):
    if not cond:raise ValueError(msg)
def digest(data):return hashlib.sha256(data).hexdigest()
def save(p,data):
    with p.open('x') as f:f.write(json.dumps(data,sort_keys=True,indent=2)+'\n')
def capture(dest,reps=4):
    check(os.getuid()!=0 and sys.platform=='darwin' and os.uname().machine=='arm64','non-root Apple Silicon Mac only')
    check(1<=reps<=8)
    os.umask(0o077)
    dest.mkdir(mode=0o700)
    flags='-arch arm64 -O2 -Wall -Wextra -Werror -fobjc-arc -framework Foundation -framework Metal'.split()
    jobs=[];images=bytearray()
    epoch=time.monotonic_ns()
    def clock():return time.monotonic_ns()-epoch
    with tempfile.TemporaryDirectory(prefix='rcc-physical-') as td:
        w=Path(td);exe=w/'meter'
        sp.run(['xcrun','clang',*flags,'instrument.m','-o',exe],cwd=ROOT,check=True,timeout=90,
               env=dict(os.environ,CLANG_MODULE_CACHE_PATH=str(w/'clang')))
        binary=digest(exe.read_bytes())
        def readback(d,log,label):
            f=d/'trial.bin';check(not f.is_symlink() and f.is_file() and f.stat().st_nlink==1)
            a=clock();b=f.read_bytes();e=clock()
            check(len(b)==65536)
            log.append([label,a,e,len(images)//65536,digest(b)])
            images.extend(b)
        for rep in range(reps):
            for k in range(len(profiles)):
                mode,shape,stop=profiles[(k+rep)%len(profiles)]
                folder=w/str(len(jobs));folder.mkdir(mode=0o700)
                log=[]
                with sp.Popen([exe,shape],cwd=folder,env={'TMPDIR':str(w)},stdin=sp.PIPE,
                              stdout=sp.PIPE,stderr=sp.PIPE,bufsize=0) as p:
                    def wait(s):
                        check(select.select([p.stdout],[],[],12)[0],s+' timeout')
                        result=p.stdout.readline()
                        check(result==(s+'\n').encode(),('protocol error',s,result[:48]))
                        log.append([s,clock()])
                    def send(c):
                        a=clock();check(p.stdin.write(c.encode())==1)
                        log.append(['send '+c,a,clock()])
                    def gate(phase,t):
                        wait(phase+' '+str(t))
                        go=stop!=(phase,t)
                        send('P' if go else 'S')
                        wait('LATCH '+str(t)+' '+str(int(not go)))
                        readback(folder,log,phase+'-latched')
                        if not go:
                            # Deliberate pause, not a benchmark of normal latency.
                            time.sleep(.235)
                            readback(folder,log,phase+'-held')
                        send('G')
                    try:
                        wait('READY');readback(folder,log,'empty');send('B')
                        for t in range(1 if shape=='J' else 2):
                            gate('SUBMITTED',t)
                            for _ in range(2 if shape=='J' else 1):wait('FINISH 4')
                            wait('STAGED '+str(t));readback(folder,log,'stage');send('K')
                            if stop!=('SUBMITTED',t):
                                gate('COMMITTED',t)
                                wait('FINISH 4')
                            wait('OBSERVE '+str(t));readback(folder,log,'observe');send('N')
                        wait('DRAINED '+str(int(stop is not None)))
                        readback(folder,log,'drained');send('E')
                        check(p.wait(timeout=8)==0)
                        readback(folder,log,'exit')
                        jobs.append(dict(mode=mode,repetition=rep,log=log))
                    finally:
                        if p.poll() is None:p.kill();p.wait()
        time.sleep(4.05)
        for i,j in enumerate(jobs):readback(w/str(i),j['log'],'delayed')
    data=gzip.compress(bytes(images),compresslevel=6,mtime=0)
    (dest/'images.bin.gz').write_bytes(data)
    save(dest/'trace.json',dict(format='field-local-v1',scope='relative_ns_private_synthetic_file',
      repetitions=reps,flags=flags,binary_sha256=binary,ordered=jobs,images_sha256=digest(data),
      sources={k:digest((ROOT/k).read_bytes()) for k in ['instrument.m','capture.py']}))
    print('panels',len(jobs),'snapshots',len(images)//65536,'compressed bytes',len(data),flush=True)
if __name__=='__main__':
    capture(Path(sys.argv[1]).resolve(),int(sys.argv[2]) if len(sys.argv)==3 else 4)
