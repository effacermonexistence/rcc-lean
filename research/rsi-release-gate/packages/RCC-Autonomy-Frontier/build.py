"""Stages original and new modules in an unused temporary directory. stdlib only."""
import json, os, re, sys, subprocess as sp, zipfile, shutil, hashlib
from pathlib import Path
root=Path(__file__).resolve().parent
def sha(b):return hashlib.sha256(b).hexdigest()
def identity():
    a=root/'originals'
    pins={'RCC-Autonomy.zip':'c157c676fcb70e0282839b460341a4648d7c75c92df5b997d3a54420038b8ce4',
          'RCC-Autonomy.ko.md':'db2cb58b5ee8a26d4b97dde4f5af30f35705bc22bd54384889601634f4b80398',
          'RCC-Five-Rate-Frontier.zip':'d76c2f5a97db6e80be44805b6dcc2b5782bb2a0adaddcbd7014f7912ab499b8f'}
    for p,k in pins.items():assert sha((a/p).read_bytes())==k
    commit=json.loads((a/'commit.json').read_text())
    assert commit['sha']=='609579a469f4c1cd04c240cc445c500731dc0c8b'
    assert commit['parents']==['feeb43bb65f8f343946810109c9017ddaf0369e0']
    git={x['filename'].split('research/rcc-autonomy/')[1]:x['sha'] for x in commit['files']}
    assert len(git)==22
    with zipfile.ZipFile(a/'RCC-Autonomy.zip') as z:
        assert z.testzip() is None
        fs={i.filename for i in z.infolist() if not i.is_dir()}
        assert fs|{'RCC-Autonomy.zip'}==set(git)
        for f in git:
            b=(a/f).read_bytes() if f.endswith('.zip') else z.read(f)
            assert hashlib.sha1(b'blob %d\0'%len(b)+b).hexdigest()==git[f]
            if f in fs:assert b==(root/'upstream'/f).read_bytes()
        assert z.read('RCC-Autonomy.ko.md')==(a/'RCC-Autonomy.ko.md').read_bytes()
        for ln in z.read('SHA256SUMS').decode().splitlines():
            h,p=ln.split(None,1);assert sha(z.read(p))==h
        assert fs=={str(k.relative_to(root/'upstream')) for k in (root/'upstream').rglob('*') if k.is_file()}
    target={}
    with zipfile.ZipFile(a/'RCC-Five-Rate-Frontier.zip') as z:
        assert z.testzip() is None
        for key in z.namelist():
            p=Path(key)
            if p.suffix=='.lean' and p.parts[1] in ('base','proof'):
                assert p.name not in target
                target[p.name]=z.read(key)
    common=set(target)&fs
    assert common=={'Moving.lean','Unbounded.lean'}
    assert set(target)-common=={f.name for f in (root/'prior').glob('*.lean')}
    for k,b in target.items():assert b==(root/('upstream' if k in common else 'prior')/k).read_bytes()
    print('pins OK; Autonomy git blobs: 22; Five-Rate: 103; shared modules:',sorted(common),flush=True)
def run(b,name,src,fail=False):
    (b/(name+'.lean')).write_text(src)
    p=sp.run(['lean','-DwarningAsError=true','-DmaxHeartbeats=3200000','-o',name+'.olean',name+'.lean'],
        cwd=b,env=dict(os.environ,LEAN_PATH=str(b)),capture_output=True,text=True)
    s=p.stdout+p.stderr
    if fail:assert p.returncode and 'error:' in s
    else:assert not p.returncode and 'error:' not in s and 'sorryAx' not in s,(name,s[:1400])
    return s
def modules(groups):
    files={};order={}
    for folder in groups:
        for p in sorted((root/folder).glob('*.lean')):
            if p.stem=='Reject':continue
            assert p.stem not in files
            files[p.stem]=p
    def add(m):
        if m in order or m not in files:return
        for k in re.findall(r'^import (\w+)',files[m].read_text(),re.M):add(k)
        order[m]=files[m]
    for m in files:add(m)
    return order
def stage(b,groups):
    for name,path in modules(groups).items():
        s=path.read_text()
        clean=re.sub(r'/-.*?-/|--[^\n]*','',s,flags=re.S)
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|run_cmd|implemented_by|extern|opaque|partial)\b',clean),name
        res=run(b,name,s)
        print('PASS',name,sha(path.read_bytes()),flush=True)
        if res:print(res,end='')
if __name__=='__main__':
    assert __debug__
    b=Path(sys.argv[1]).resolve();b.mkdir()
    print(sp.check_output(['lean','--version'],text=True).strip());identity();stage(b,['upstream','prior'])
