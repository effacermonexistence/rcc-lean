"""Rebuild with a fresh Lean path. No writes to the evidence directory."""
import argparse,sys,contextlib,tempfile,json,subprocess as sp,zipfile
from pathlib import Path
import audit,compile as kit,lineage
from compile import root,sha

def files():
    for line in (root/'SHA256SUMS.txt').read_text().splitlines():
        digest,name=line.split('  ',1)
        assert sha(root/name)==digest,name

def sources():
    z=root/'originals/RCC-Local-Audit.zip'
    rp=root/'originals/RCC-Local-Audit.ko.md'
    assert len(z.read_bytes())==67830 and sha(z)=='159b65b3e8bc86ec75041801afc4ae77590f6d186eac3f0572bd30815fd47458'
    assert len(rp.read_bytes())==16414 and sha(rp)=='61e4fe26347d0bd0b16160c136978e3232424c9173da061c194f560d90e0e604'
    with zipfile.ZipFile(z) as archive:
        for a,b in [('RCC-Local-Audit.ko.md',rp),('Local.lean',root/'base/Local.lean'),
                ('Reject.lean',root/'LocalReject.lean'),('solve.py',root/'local_solve.py')]:
            assert archive.read(a)==b.read_bytes()
        res=sp.check_output([sys.executable,'-B',str(root/'local_solve.py')])
        assert res==archive.read('log/solve')==(root/'logs/local-python.log').read_bytes()

    z=root/'originals/RCC-Moving.zip'
    m=root/'checks/moving'
    import hashlib
    assert sha(z)=='3d904b096778204997bdede0fa319d5f3f45d045f2637617969f81ff89f46d1d'
    tree={k.split('/',2)[2]:(h,int(n)) for h,n,k in [r.split('\t') for r in (root/'originals/moving-tree.tsv').read_text().splitlines()]}
    with zipfile.ZipFile(z) as archive:
        assert archive.testzip() is None
        files=[f.filename for f in archive.infolist() if not f.is_dir()]
        assert len(files)==len(set(files))==36 and set(files)|{z.name}==set(tree)
        for name in tree:
            b=z.read_bytes() if name==z.name else archive.read(name)
            assert (hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest(),len(b))==tree[name],name
        assert archive.read('RCC-Moving.ko.md')==(root/'originals/RCC-Moving.ko.md').read_bytes()
        for name in ('check.py','Reject.lean'):assert archive.read(name)==(m/name).read_bytes()
        res=sp.check_output([sys.executable,'-B',str(m/'check.py'),str(m/'control')])
        assert res==archive.read('log/finite')==(root/'logs/moving-python.log').read_bytes()

def checkbuild(o):
    o.mkdir()
    with tempfile.TemporaryDirectory(prefix='rcc-clean-') as t:
        with (o/'build.log').open('w') as f,contextlib.redirect_stdout(f):
            kit.build(Path(t),'base')
            kit.build(Path(t),'proof')
        s=audit.audit(Path(t),o)
        db=json.loads((o/'INDEX.json').read_text())
        lineage.check(db)
        return s,db

if __name__=='__main__':
    assert __debug__
    p=argparse.ArgumentParser()
    p.add_argument('--archive',type=Path)
    p.add_argument('--parents',type=Path)
    a=p.parse_args()
    files()
    sources()
    if a.archive:
        assert json.loads(sp.check_output([sys.executable,'-B',str(root/'verify_archive.py'),str(a.archive)]))==json.loads((root/'logs/archive.json').read_text())
    with tempfile.TemporaryDirectory(prefix='five-') as t:
        s,db=checkbuild(Path(t)/'run')
        assert db==json.loads((root/'logs/lean/INDEX.json').read_text())
        old=json.loads((root/'logs/lean/SUMMARY.json').read_text())
        assert all(v==old[k] for k,v in s.items() if k!='compiler')
        if a.parents:assert lineage.compare(db,a.parents)==json.loads((root/'logs/parents.json').read_text())
        check=json.loads(sp.check_output([sys.executable,'-B',str(root/'finite.py')]))
        assert check==json.loads((root/'logs/finite.json').read_text())
        print('PASS all local hashes, original Local and Moving files & solver, clean Lean, axiom index, controls, finite checks')
        print('18-package archive re-read:',bool(a.archive),'external parent ZIPs re-read:',bool(a.parents))
