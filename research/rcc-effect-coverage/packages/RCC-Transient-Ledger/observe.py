"""Lock-step, inert synthetic experiment. Only the host records sampled state."""
from pathlib import Path
import hashlib,datetime,select,sys,json,tempfile,os,subprocess as sp
root=Path(__file__).resolve().parent
def check(x,msg="mismatch"):
    if not x:raise ValueError(msg)
def sha(b):return hashlib.sha256(b).hexdigest()
def dump(p,m):p.write_text(json.dumps(m,sort_keys=True,indent=2)+'\n')
def csv(rows):return ''.join(','.join(map(str,r))+'\n' for r in rows).encode()
def rows(p):
    b=p.read_bytes()
    r=[tuple(map(int,l.split(b','))) for l in b.splitlines()]
    check(csv(r)==b,p.name)
    return r
def utc():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def read(work):
    paths=list(work.iterdir())
    if not paths:return 0
    check(len(paths)==1 and paths[0].name=='pulse','unexpected path')
    f=paths[0];check(not f.is_symlink() and f.is_file() and f.stat().st_nlink==1 and f.read_bytes()==b'x')
    return 1
def capture(dest):
    check(sys.platform=='darwin' and os.getuid()!=0,'requires non-root macOS')
    os.umask(0o077);dest.mkdir(mode=0o700)
    trace=[];terminal=[]
    info=dict(start=utc(),os=sp.check_output(['sw_vers','-productVersion'],text=True).strip(),
              compiler=sp.check_output(['xcrun','clang','--version'],text=True).splitlines()[0],
              sources={s:sha((root/s).read_bytes()) for s in ['writer.c','observe.py']})
    with tempfile.TemporaryDirectory(prefix='rcc-test-',dir='/private/tmp') as t:
        tmp=Path(t);exe=tmp/'worker'
        flags='-std=c11 -D_DARWIN_C_SOURCE -Werror -Wall -Wextra -O2'.split()
        sp.run(['xcrun','clang',*flags,'writer.c','-o',exe],cwd=root,timeout=60,check=True,
          env=dict(os.environ,CLANG_MODULE_CACHE_PATH=str(tmp/'cache')))
        info.update(executable=sha(exe.read_bytes()),flags=flags)
        with (dest/'book.csv').open('xb',buffering=0) as book:
            for j in range(7):
                work=tmp/('w'+str(j));work.mkdir(mode=0o700);check(not read(work))
                profile=('(version 1)(deny default)(allow process-exec)(allow file-read*)'
                      '(allow file-map-executable)(allow sysctl-read)(deny file-read-data (subpath "/Users"))'
                      '(allow file-write* (subpath "'+str(work)+'"))')
                proc=sp.Popen(['/usr/bin/sandbox-exec','-p',profile,exe,str(j)],env={},cwd=work,
                              stdin=sp.PIPE,stdout=sp.PIPE,stderr=sp.PIPE,bufsize=0)
                try:
                    prev=0
                    for k in range(2 if j in {4,5} else 32):
                        veto=int(j in (4,5) and k==1)
                        credit=int((j in (2,4,5,6) and k%2==0) or (j==3 and k%2==1))
                        if credit:
                            line=csv([(j,k)])
                            check(book.write(line)==len(line));os.fsync(book.fileno())
                        check(proc.stdin.write(b'S' if veto else b'G')==1)
                        ready,_,_=select.select([proc.stdout],[],[],8)
                        check(ready and proc.stdout.read(1)==b'.','incomplete barrier')
                        now=read(work)
                        trace.append((j,k,now,int(now and not prev),veto))
                        prev=now
                    check(proc.stdin.write(b'E')==1)
                    out,err=proc.communicate(timeout=7)
                    check(proc.returncode==0 and not out and not err,'worker error')
                    terminal.append((j,read(work)))
                finally:
                    if proc.poll() is None:
                        proc.kill();proc.wait()
    (dest/'observations.csv').write_bytes(csv(trace))
    (dest/'final.csv').write_bytes(csv(terminal))
    info.update(end=utc(),hashes={f.name:sha(f.read_bytes()) for f in dest.glob('*.csv')})
    dump(dest/'capture.json',info)
if __name__=='__main__':capture(Path(sys.argv[1]))
