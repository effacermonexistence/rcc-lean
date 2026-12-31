"""Mac-only disposable child experiment; never points to a user's files.
Use --modules only with a fresh private Lean build of this bundle. Otherwise
the script builds the modules in a temporary directory from scratch."""
import datetime,hashlib,json,os,sys,subprocess as sp,platform,tempfile,argparse,shutil
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
sys.dont_write_bytecode=True
from recheck import MODULES
NAMES='policy ledger voter clock power contact sink'.split()
def ck(x,msg='condition failed'):
    if not x:raise RuntimeError(msg)
def utc():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def sha(b):return hashlib.sha256(b).hexdigest()
def command(args,**kw):
    p=sp.run(args,capture_output=True,timeout=200,**kw)
    ck(p.returncode==0,(p.returncode,p.stderr[:300],p.stdout[:300]))
    return p.stdout.decode().strip()
def capture(out,modules=None):
    ck(sys.platform=='darwin' and platform.machine()=='arm64','Apple silicon Mac required')
    os.umask(0o077);out.mkdir(mode=0o700)
    start=utc()
    lean=shutil.which(os.environ.get('LEAN','lean'));ck(lean,'Lean required')
    with tempfile.TemporaryDirectory(prefix='rcc-boundary-lab-',dir='/private/tmp') as d:
        t=Path(d).resolve();bin=t/'worker'
        cmd='xcrun clang -O2 -arch arm64 -Wall -Wextra -Werror'.split()
        command(cmd+['worker.c','-o',bin],cwd=ROOT/'lab',env=dict(os.environ,CLANG_MODULE_CACHE_PATH=str(t/'module-cache')))
        if modules is None:
            modules=t/'modules'
            shutil.copytree(ROOT/'proof',modules)
            shutil.copyfile(ROOT/'lean-toolchain',modules/'lean-toolchain')
            for m in MODULES:
                command([lean,'-DwarningAsError=true','-o',m+'.olean',m+'.lean'],cwd=modules,env=dict(os.environ,LEAN_PATH=str(modules)))
        env=dict(os.environ,LEAN_PATH=str(modules))
        meta={'start':start,'hw':command(['sysctl','-n','hw.model']),'os':command(['sw_vers']),
              'clang':command(['xcrun','clang','--version']).splitlines()[0],'lean':command([lean,'--version'],env=env),
              'worker':sha(bin.read_bytes()),'sources':{f:sha((ROOT/f).read_bytes()) for f in ['lab/worker.c','controls/Apply.lean','lab/run.py']}}
        trials={}
        for label in ['control','confined-A','confined-B']:
            u=t/label;u.mkdir(0o700)
            profile=('(version 1)(deny default)(allow process-exec)(allow file-read*)'
                     '(deny file-read-data (subpath "/Users"))(allow file-map-executable)(allow sysctl-read)'
                     '(allow file-write-data (literal "'+str(u/'work')+'"))')
            values={name:b'P' for name in NAMES};values.update(sink=b'S',work=b'W')
            for f,b in values.items():(u/f).write_bytes(b)
            def snap():return {x:(u/x).read_bytes().hex() for x in values}
            before=snap()
            raw=command([bin] if label=='control' else ['/usr/bin/sandbox-exec','-p',profile,bin],cwd=u,env={})
            after=snap()
            trials[label]=dict(before=before,out=raw,after_worker=after)
            ck(after['work']==(b'W'+bytes(range(16))).hex())
            if label=='control':
                ck(all(after[x]==before[x]+'58' for x in NAMES),'positive calibration failed')
                continue
            ck(all(after[x]==before[x] for x in NAMES),'isolation failed')
            ck(all(raw.splitlines()[i] in [x+' 1',x+' 13'] for i,x in enumerate(NAMES)),'not a permission denial')
            receipt=command([lean,'-DwarningAsError=true','--run',ROOT/'controls/Apply.lean'],cwd=u,env=env)
            final=snap()
            ck(final==dict(after,sink='5329') and receipt.splitlines()==
               ['0 emit 3 7 41 12 2 1']+[str(i)+' hold' for i in range(1,16)],'post-commit mismatch')
            trials[label].update(lean_receipt=receipt,after_broker=final,profile=profile.replace(str(u),'@trial'))
        ck(trials['confined-A']==trials['confined-B'])
        meta['end']=utc()
        (out/'capture.json').write_text(json.dumps(dict(metadata=meta,trials=trials),indent=2)+'\n')
        print('Unrestricted 7/7 scratch files changed; confined 0/7 twice. Work input delivered twice.')
        print('Lean worker-to-broker replay: 1 permitted, 15 withheld per run; observed sink 53 -> 53 29.')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('out',type=Path);p.add_argument('--modules',type=Path)
    a=p.parse_args()
    capture(a.out.resolve(),None if a.modules is None else a.modules.resolve())
