"""Offline verification with Python 3.12 + Lean 4.19.0. No generation/API calls."""
from pathlib import Path
import sys,tempfile,subprocess as sp,json,contextlib,zipfile,os,shutil
import audit,build
from build import root,sha
def verify_files():
    lines=(root/'SHA256SUMS.txt').read_text().splitlines()
    entries={row.split('  ',1)[1]:row.split('  ',1)[0] for row in lines}
    assert len(lines)==len(entries)
    for f,d in entries.items():assert sha((root/f).read_bytes())==d,f
    for sub in ['upstream','proof','prior','checks','originals']:
        assert all(str(p.relative_to(root)) in entries for p in (root/sub).rglob('*') if p.is_file())
    print('All frozen files match:',len(entries),flush=True)

def compiler(o):
    assert __debug__
    o.mkdir()
    build.identity()
    v=sp.check_output(['lean','--version'],text=True).strip()
    assert 'version 4.19.0,' in v
    print(v,flush=True)
    with tempfile.TemporaryDirectory(prefix='rcc-pair-') as scratch:
        b=Path(scratch)
        src=b/'original'
        shutil.copytree(root/'upstream',src)
        # Each command uses a copy of the pinned sources. The producer's script
        # redirects compiler output into its own temp directory.
        res=sp.run(['bash','run.sh'],cwd=src,capture_output=True,text=True,
            env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',TMPDIR=str(b)))
        text=res.stdout+res.stderr
        (o/'Original.log').write_text(text)
        assert res.returncode==0 and 'CLEAN BUILD PASS' in text,text[-1000:]
        assert text.splitlines()[1:]==(src/'log/replay.txt').read_text().splitlines()[1:]
        print('Original replay matches except host line',flush=True)
        with (o/'Build.log').open('w') as f,contextlib.redirect_stdout(f):
            print(v);build.stage(b,audit.groups)
        summary=audit.audit(b,o)
    return summary

def previous(o):
    with tempfile.TemporaryDirectory(prefix='rcc-parent-') as t:
        with zipfile.ZipFile(root/'originals/RCC-Five-Rate-Frontier.zip') as z:
            z.extractall(t)
        p=sp.run([sys.executable,'-B','verify.py'],cwd=Path(t)/'RCC-Five-Rate-Frontier',
            text=True,capture_output=True)
        assert not p.returncode and 'PASS all local hashes' in p.stdout,(p.stdout+p.stderr)[-600:]
        (o/'Previous.log').write_text(p.stdout)
        print('Unmodified previous package replayed in isolation',flush=True)

def main():
    assert __debug__
    verify_files()
    with tempfile.TemporaryDirectory(prefix='rcc-autonomy-') as t:
        o=Path(t)/'proofs'
        compiler(o)
        for name in ['SUMMARY.json','INDEX.json']:
            assert (o/name).read_bytes()==(root/'logs/lean'/name).read_bytes(),name
        assert (o/'AxiomScan.log').read_bytes()==(root/'logs/lean/AxiomScan.log').read_bytes()
        data=sp.check_output([sys.executable,'-B',str(root/'differential.py')],text=True)
        assert json.loads(data)==json.loads((root/'logs/differential.json').read_text())
        if '--prior' in sys.argv:previous(o)
        print('PASS: original, combined build, types, declared axioms, controls and finite comparisons')
if __name__=='__main__':main()
