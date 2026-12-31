"""Offline source, upstream, integration and finite checks. Run python3 -B verify.py."""
import sys, subprocess as sp, tempfile, os, contextlib, json, shutil
from pathlib import Path
import source,build,audit
from build import root,sha

def original(d):
    with tempfile.TemporaryDirectory(prefix='reality-origin-') as x:
        target=Path(x)/'source'
        shutil.copytree(root/'reality',target)
        p=sp.run(['bash','run.sh'],cwd=target,env=dict(os.environ,TMPDIR=x,PYTHONDONTWRITEBYTECODE='1'),
                 text=True,capture_output=True)
        out=p.stdout+p.stderr
        (d/'Upstream.log').write_text(out)
        assert p.returncode==0 and out.splitlines()[-1]=='PASS',out[-800:]
        assert out.splitlines()[2:]==(target/'verification.log').read_text().splitlines()[2:]
        assert '4.19.0,' in out.splitlines()[0] and out.splitlines()[1].startswith('Python 3.12.')
        print('Original four modules, 26 declarations, four correct rejections and finite sweep matched.',flush=True)

def tables(out):
    # Independent set-based implementation; compare each position, not a sum.
    first,bits,nums=out.splitlines()
    assert first=='true' and json.loads(nums)==[9,3,4,2,2]
    data=json.loads(bits)
    assert len(data)==8192
    for n,v in enumerate(data):
        mask=lambda k:{i for i in range(2) if n&(1<<(k+i))}
        chosen=mask(10)
        ok=mask(0)<=chosen and not mask(2)&chosen
        if n&4096:ok=ok and not mask(4)&chosen
        ok=ok and all(mask(6+2*i)<=chosen for i in chosen)
        assert str(int(ok))==v,(n,v,ok)
    print('PASS: all 8192 table bits independently matched; accepted',data.count('1'),flush=True)

def fresh(o):
    assert __debug__ and sys.version_info[:2]==(3,12)
    source.compare()
    o.mkdir()
    original(o)
    with tempfile.TemporaryDirectory(prefix='reality-proof-') as t:
        b=Path(t)
        with (o/'Build.log').open('w') as f,contextlib.redirect_stdout(f):
            print(sp.check_output(['lean','--version'],text=True).strip())
            build.stage(b,audit.groups)
        audit.audit(b,o)
        out=build.run(b,'Tables',(root/'checks/Tables.lean').read_text())
        tables(out)
        assert out==(root/'logs/Tables.log').read_text()

def manifest():
    lines=(root/'SHA256SUMS.txt').read_text().splitlines()
    paths=set()
    for row in lines:
        h,k=row.split('  ',1)
        assert k not in paths and not Path(k).is_absolute() and '..' not in Path(k).parts
        assert sha((root/k).read_bytes())==h,k
        paths.add(k)
    for sub in ['proof','checks','reality','inherited','trust','originals']:
        assert all(str(p.relative_to(root)) in paths for p in (root/sub).rglob('*') if p.is_file())
    print('Frozen files',len(lines),flush=True)

def main():
    assert __debug__
    manifest()
    with tempfile.TemporaryDirectory(prefix='rr-') as t:
        o=Path(t)/'logs';fresh(o)
        for k in ('INDEX.json','SUMMARY.json','AxiomScan.log'):
            assert (o/k).read_bytes()==(root/'logs/lean'/k).read_bytes(),k
        j=sp.check_output([sys.executable,'-B',str(root/'oracle.py')],text=True)
        assert json.loads(j)==json.loads((root/'logs/finite.json').read_text())
        print('PASS: original, combined Lean, controls, lineage and independently generated finite checks')
if __name__=='__main__':main()
