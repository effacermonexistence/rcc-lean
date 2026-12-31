"""Synthetic endpoint presence/multiplicity experiment. No real device or network."""
from pathlib import Path
import os,hashlib,datetime,sys,json,tempfile,subprocess as sp,platform
root=Path(__file__).resolve().parent
channels=('left','right','record','delayed','credit','extra')
def check(x,msg='mismatch'):
    if not x:raise ValueError(msg)
def sha(b):return hashlib.sha256(b).hexdigest()
def dump(p,x):p.write_text(json.dumps(x,indent=2,sort_keys=True)+'\n')
def csv(rows):return ''.join(','.join(map(str,x))+'\n' for x in rows).encode()
def readcsv(p):
    b=p.read_bytes()
    x=[tuple(map(int,l.split(b','))) for l in b.splitlines()]
    check(csv(x)==b,'noncanonical '+p.name)
    return x
def utc():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def command(args,**opt):
    v=sp.run(args,timeout=90,capture_output=True,**opt)
    check(v.returncode==0,(v.returncode,v.stderr[:300]));return v.stdout.decode().strip()
def tests(lean):
    rows=readcsv(lean/'plan.csv')
    prior=readcsv(lean/'prior.csv')
    check(len(rows)==64 and len(prior)==32)
    return {'negative':(0,[x for x,d,u,v in rows if u]),'exact':(0,[x for x,d,u,v in rows if v]),
            'census':(0,list(range(64))),'old_clean':(1,list(range(32))),'old_omitted':(2,list(range(32))),
            'old_reduced':(2,[x for x,u,d,a in prior if u])}
def capture(dest,lean):
    check(sys.platform=='darwin' and os.getuid()!=0,'non-root macOS required')
    os.umask(0o077);dest.mkdir(mode=0o700,exist_ok=False)
    info=dict(start=utc(),compiler=command(['xcrun','clang','--version']).splitlines()[0],
             model=command(['sysctl','-n','hw.model']),os=command(['sw_vers','-productVersion']),
             source=sha((root/'fixture.c').read_bytes()),cases={},scope='Inert synthetic files only')
    with tempfile.TemporaryDirectory(prefix='rcc-coverage-',dir='/private/tmp') as t:
        w=Path(t);exe=w/'emitter'
        flags='-std=c11 -D_DARWIN_C_SOURCE -Wall -Wextra -Werror -O2'.split()
        command(['xcrun','clang',*flags,'fixture.c','-o',exe],cwd=root,
                env=dict(os.environ,CLANG_MODULE_CACHE_PATH=str(w/'cache')))
        info.update(flags=flags,exe=sha(exe.read_bytes()))
        for name,(mode,inputs) in tests(lean).items():
            work=w/name;work.mkdir(mode=0o700)
            final=dest/name;final.mkdir()
            body=''.join(str(i)+'\n' for i in inputs).encode()
            policy=('(version 1)(deny default)(allow process-exec)(allow file-read*)'
                    '(allow file-map-executable)(allow sysctl-read)(deny file-read-data (subpath "/Users"))'
                    '(allow file-write* (subpath "'+str(work)+'"))')
            answer=command(['/usr/bin/sandbox-exec','-p',policy,exe,str(mode)],env={},cwd=work,input=body)
            # Do not trust a file list or outcome emitted by this child.
            # Independent host enumeration in the *actual* fresh test folder.
            paths=sorted(work.iterdir())
            check(all(x.is_file() and not x.is_symlink() and x.stat().st_nlink==1 for x in paths),'unexpected entry')
            check(all(x.name in channels for x in paths),'unknown channel: HOLD')
            for x in paths:(final/x.name).write_bytes(x.read_bytes())
            check(answer=='processed '+str(len(inputs))+' inputs')
            info['cases'][name]=dict(profile=mode,inputs=inputs,stdout=answer,hashes={x.name:sha(x.read_bytes()) for x in paths})
    info['end']=utc()
    dump(dest/'capture.json',info)
    return audit(dest,lean)
def audit(folder,lean):
    info=json.loads((folder/'capture.json').read_text());declared=tests(lean)
    check(sha((root/'fixture.c').read_bytes())==info['source'])
    check(set(info['cases'])==set(declared))
    records={}
    for name,(mode,inputs) in declared.items():
        m=info['cases'][name]
        check(inputs==m['inputs'] and m['profile']==mode and len(set(inputs))==len(inputs))
        check(m['stdout']=='processed '+str(len(inputs))+' inputs')
        check(set(x.name for x in (folder/name).iterdir())==set(m['hashes']),'missing or extra files')
        table=[{i:[0]*6 for i in inputs} for _ in range(18 if mode==0 else 1)]
        for key,digest in m['hashes'].items():
            check(key in channels,'unrecognized path')
            path=folder/name/key
            check(not path.is_symlink() and sha(path.read_bytes())==digest,'changed evidence')
            for j,x in readcsv(path):
                check(0<=j<len(table) and x in table[j],'record outside scope')
                table[j][x][channels.index(key)]+=1
        records[name]=table
    for name in ['negative','exact']:
        for j,sparse in enumerate(records[name]):
            for x,row in sparse.items():check(records['census'][j][x]==row,'differential mismatch')
    prior=readcsv(lean/'prior.csv')
    for x,required,negative,actual in prior:
        a=records['old_clean'][0][x];b=records['old_omitted'][0][x]
        check(a[0]==b[0]==int(bool(x&8)) and a[1:5]==b[1:5]==[0]*4)
        check(a[5]==negative==0 and b[5]==actual,'old slot mismatch')
        if required:check(records['old_reduced'][0][x]==b)
    return records
def bitset(row):return sum(1<<i for i,x in enumerate(row) if x)
def serialize(records):
    return csv([[j]+[bitset(r[i]) for i in range(64)] for j,r in enumerate(records['census'])])
if __name__=='__main__':
    capture(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve())
