"""Run the pinned public snapshots without mixing module paths."""
from pathlib import Path
import hashlib,sys,os,subprocess as sp,zipfile,shutil,stat,tempfile
root=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
pins={'RCC-Lua-Handoff':'1bf10b8ad3195891899ed9d3a1e93111d594349085bf8840ab009d22e5ff19c2',
      'RCC-Minimum-Trust-2c4a9af':'6c13142221a3905b88e383a6ffe966d3dac2a7ad3bd00ce5ce03dc3801c75c45',
      'RCC-RSI-Control-d3f335c':'7fe932e10cdeb9be02fc22630000ba517b89e59e30ab4ef98947732d8b139a2d'}
def check(p):
    with zipfile.ZipFile(p) as z:
        assert z.testzip() is None and len(z.namelist())==len(set(z.namelist()))
        for f in z.infolist():
            assert not stat.S_ISLNK(f.external_attr>>16)
            assert not Path(f.filename).is_absolute() and '..' not in Path(f.filename).parts
def prepare(tmp):
    assert __debug__
    d=tmp/'handoff';q=tmp/'sources';q.mkdir()
    for n,digest in pins.items():
        p=root/'artifacts'/(n+'.zip')
        assert sha(p)==digest
        check(p)
        print('PIN',n,digest,flush=True)
        if n=='RCC-Lua-Handoff':
            assert p.stat().st_size==973650
            with zipfile.ZipFile(p) as z:z.extractall(d)
        else:shutil.copyfile(p,q/p.name)
    for cwd,m in [(d,'SHA256SUMS'),(d/'originals','../ORIGINALS.sha256')]:
        sp.run(['sha256sum','-c',m],cwd=cwd,check=True,stdout=sp.DEVNULL)
        print('MANIFEST',m,len((cwd/m).read_text().splitlines()),flush=True)
    for p in (d/'originals').glob('*.zip'):
        check(p)
        if p.stem in ('RCC-Joint-Control-Lean','RCC-Minimum-Trust-Lean'):shutil.copyfile(p,q/p.name)
    return d,q
def replay(lean):
    with tempfile.TemporaryDirectory() as name:
        t=Path(name)
        d,q=prepare(t)
        env=dict(HOME=name,TMPDIR=name,LANG='C.UTF-8',INPUTS=str(q),PYTHONUNBUFFERED='1',
             PATH=str(lean.parent)+':'+str(Path(sys.executable).parent)+':/usr/bin:/bin:/sbin')
        print(sys.version,sp.check_output([lean,'--version'],text=True),flush=True)
        assert sys.version_info[:2]==(3,12)
        assert len(list(q.glob('*.zip')))==4
        sp.run(['python3','replay.py','--all'],cwd=d,env=env,check=True)
        print('PASS all seventeen isolated original archives and scope control',flush=True)
if __name__=='__main__':replay(Path(sys.argv[1]).resolve())
