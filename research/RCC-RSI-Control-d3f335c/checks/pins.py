"""Verify original bytes; only --acquire NEW_DIRECTORY reads pre-fetched git archive."""
from pathlib import Path
import zipfile,sys,json,hashlib
root=Path(__file__).resolve().parents[1]
src=root/'original'
pin='d3f335cf3f722c3271394fcd1af68624af1da470'
packs={'Joint-Control':'e4dd7f8c162c8ff72ee11a7c7ab35573a3bf4b377ecac6f5c1d821976e422bfa',
'Minimum-Trust':'e76b22dd7822ceb80220012b6d7f6ad543e2cf1d3525039c7dfc367e05da9bf1'}
def sha(v):return hashlib.sha256(v).hexdigest()
assert __debug__
data=json.loads((root/'evidence/git-tree.json').read_text())
assert len(data['files'])==57 and not data['truncated']
assert json.loads((root/'evidence/commit.json').read_text())['sha']==pin
get=len(sys.argv)==3 and sys.argv[1]=='--acquire'
if get:
    t=Path(sys.argv[2]);z=zipfile.ZipFile(t/'commit.zip')
    assert z.comment.decode()==pin and z.testzip() is None
    src.mkdir()
files=set()
for row in data['files']:
    name=row['path'];assert name.startswith('research/control-trust/') and row['mode'] in ('100644','100755')
    dst=src/name.split('/',2)[2]
    assert dst.resolve().is_relative_to(src.resolve())
    v=z.read('effacermonexistence-rcc-lean-'+pin[:7]+'/'+name) if get else dst.read_bytes()
    assert len(v)==row['size'] and hashlib.sha1(b'blob '+str(len(v)).encode()+b'\0'+v).hexdigest()==row['sha']
    if get:
        dst.parent.mkdir(parents=True,exist_ok=True)
        if dst.suffix=='.zip': assert (t/dst.name).read_bytes()==v
        with dst.open('xb') as f:f.write(v)
    files.add(dst)
assert {x for x in src.rglob('*') if x.is_file()}==files
print(pin,'57 Git objects OK')
for name in [src/'ARCHIVES.sha256']+[src/k/'SHA256SUMS' for k in packs]:
    lines=name.read_text().splitlines()
    for l in lines:
        h,p=l.split(maxsplit=1);assert (name.parent/p) in files and sha((name.parent/p).read_bytes())==h
    print(name.relative_to(src),len(lines),'verified')
for k,h in packs.items():
    arc=src/('RCC-'+k+'-Lean.zip')
    assert sha(arc.read_bytes())==h
    with zipfile.ZipFile(arc) as a:
        names=a.namelist()
        assert a.testzip() is None and sorted(names)==sorted(p.name for p in (src/k).iterdir())
        assert all(Path(f).name==f and a.read(f)==(src/k/f).read_bytes() for f in names)
        print(k,h,len(names),'ZIP files match')

