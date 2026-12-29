"""Rebuild RCC Control Lab research from this tree (no private sources or browser needed)."""
import json,os,sys,hashlib,subprocess as sp,tempfile,zipfile,shutil,argparse
from pathlib import Path
from check_result import check
assert __debug__
d=Path(__file__).resolve().parent
a=argparse.ArgumentParser()
a.add_argument('--lean',required=True)
a.add_argument('--full',action='store_true',help='also compare all 622758 cases against both JS versions')
args=a.parse_args()
lean=Path(args.lean).resolve()
env=dict(PATH=str(lean.parent)+':'+os.environ['PATH'],PYTHONDONTWRITEBYTECODE='1')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(argv,cwd):
    result=sp.run(argv,cwd=cwd,env=env,text=True,capture_output=True)
    if result.returncode!=0:raise RuntimeError(argv,(result.stdout+result.stderr)[-900:])
    return result.stdout
def unzip(p,t,h):
    assert sha(p)==h
    with zipfile.ZipFile(p) as z:
        assert z.testzip() is None
        for f in z.namelist():assert not Path(f).is_absolute() and '..' not in Path(f).parts
        z.extractall(t)
def verify():
    py=sys.executable
    print(sys.version,run([lean,'--version'],d).strip(),run(['node','-v'],d).strip(),flush=True)
    with tempfile.TemporaryDirectory() as td:
        t=Path(td);env.update(HOME=td,TMPDIR=td)
        orig=t/'original';fresh=t/'revised'
        unzip(d/'originals/RCC-Control-Lab.zip',orig,'0031c14be2be4190929b3c30800fa2de1fa131328383d1f8557e2997448e5d40')
        (orig/'archives').mkdir()
        for f in (d/'originals').glob('*.zip'):shutil.copyfile(f,orig/'archives'/f.name)
        shutil.copyfile(d/'originals/README.md',orig/'README.md')
        shutil.copyfile(d/'originals/ROOT.sha256',orig/'SHA256SUMS')
        run(['sha256sum','-c','SHA256SUMS'],orig)
        for src,h in [('RCC-Criterion-Information','7838f23849a176e21539c57c122e6c906d73b49861aa21ea630f58d43849da79'),
                      ('RCC-Unknown-Paths','e6af320e975d1ac32b6969b42755e8cc4feb0bb69bf2cb1f80b66310446e1d7a')]:
            unzip(d/'originals'/(src+'.zip'),t/src,h)
            run(['sha256sum','-c','SHA256SUMS'],t/src)
            print(src,run([py,'verify.py'],t/src).strip().splitlines()[-1],flush=True)
        shutil.copytree(d/'lab',fresh)
        for lab in (orig,fresh):
            print(lab.name,sha(lab/'engine.js'),flush=True)
            for f in ['test.js','smoke.js']:print(run(['node',f],lab).strip())
            before=sha(lab/'RCC-Control-Lab.html')
            run([py,'build.py'],lab)
            assert sha(lab/'RCC-Control-Lab.html')==before
            stdout=sp.check_output(['node','cli.js'],cwd=lab,env=env,input=run([py,'adapter.py'],lab).encode())
            assert stdout==(lab/'result.json').read_bytes()
            print(run([py,'theory/verify.py'],lab).strip().splitlines()[-1])
            if lab==orig:run(['sha256sum','-c','SHA256SUMS'],orig)
            for program in ['static','stop','adversarial','audit']:
                opt=[] if args.full or program!='audit' else ['--quick']
                r=json.loads(run([py,'-B','independent/'+program+'.py',str(lab),*opt],d))
                if not opt:
                    q=(d/'independent'/(program+'.json') if lab==orig else d/'evidence'/(program+'.revised.json'))
                    assert r==json.loads(q.read_bytes()),program
                print('PASS',program, 'prefix' if opt else 'full',flush=True)
        print(run([py,'-Bu','verify_lean.py',str(t/'compile')],d),flush=True)
        compiled=t/'compile/logs/INDEX.json'
        assert sha(compiled)==sha(d/'evidence/lean/INDEX.json')
        print('Control Lab index',sha(compiled),flush=True)
        for f in sorted((d/'integration/models').glob('*.json')):
            result=json.loads(run(['node','lab/cli.js',str(f)],d))
            packet=json.loads((d/'integration/certificates'/f.name).read_bytes())
            assert packet==dict(result=result,model=json.loads(f.read_bytes()))
            check(packet)
        assert json.loads(run([py,'integration/repair_game.py'],d))==json.loads((d/'evidence/repair.json').read_bytes())
        assert json.loads(run([py,'integration/deadlines.py'],d))==json.loads((d/'evidence/deadlines.json').read_bytes())
        print('PASS 16 integration games, 19/40/67 threshold pairs',flush=True)
        z='RCC-RSI-Fault-Invariant'
        unzip(d/'integration'/(z+'.zip'),t,'953c6f2cdb022f0f7a8458c024a8534f9b9b48f99ea646de18c2b6b6ee52a1da')
        run(['sha256sum','-c','SHA256SUMS.txt'],t/z)
        v=run([py,'-Bu','verify.py',str(t/'math')],t/z)
        print('\n'.join(v.splitlines()[-3:]),flush=True)
        assert sha(t/'math/logs/INDEX.json')==sha(t/z/'evidence/logs/INDEX.json')
        assert run([py,'finite.py'],t/z)==(t/z/'evidence/finite.json').read_text()
        print('Fault invariant index',sha(t/'math/logs/INDEX.json'))
        print('PASS research build; browser checks are a separate lane')
if __name__=='__main__':verify()
