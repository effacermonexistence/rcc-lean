"""Offline integrity checks (not proof checking). Run from a trusted checkout or hash-verified extraction."""
import io, json, hashlib, zipfile, re
from pathlib import Path
from functools import lru_cache

if not __debug__:
    raise SystemExit("Enable assertions")
root=Path(__file__).resolve().parent
def sha(b):return hashlib.sha256(b).hexdigest()
def obj(b):return hashlib.sha1(b'blob %d\0'%len(b)+b).hexdigest()
def manifest(folder):
    lines=(folder/'SHA256SUMS.txt').read_text().splitlines()
    paths=set()
    for line in lines:
        h,s=line.split('  ',1)
        p=folder/s
        assert p.resolve().is_relative_to(folder) and s not in paths and sha(p.read_bytes())==h,s
        paths.add(s)
    return paths

@lru_cache(maxsize=80)
def archive(s):
    return zipfile.ZipFile(io.BytesIO(read(s)))
def read(s):
    parent,sep,part=s.rpartition('!/')
    if sep:return archive(parent).read(part)
    p=(root/s).resolve()
    assert p.is_relative_to(root) and p.suffix=='.zip'
    return p.read_bytes()

covered=manifest(root)
cat=json.loads((root/'PUBLIC-SOURCES.json').read_text())
for ext in ('lean','zip'):
    rows=cat[ext+'_objects']
    ids={v for b in cat['snapshots'].values() for v in b[ext].values()}
    assert ids==rows.keys()
    for k,m in rows.items():
        data=read(m['path'])
        assert obj(data)==k and sha(data)==m['sha256'] and len(data)==m['bytes'],k
    print('prior branch heads:',len(cat['snapshots']),'unique',ext,'blobs verified:',len(rows))

previous=None
for name,modules,added,count,controls in (
        ('RCC-Contingent-Authority',85,48,1114,11),
        ('RCC-Clock-Resolution',109,120,1308,25),
        ('RCC-Clock-Alphabet',112,19,1330,30)):
    p=root/name
    names=manifest(p)
    z=archive('archives/'+name+('-Public' if name=='RCC-Contingent-Authority' else '')+'.zip')
    assert z.testzip() is None and len(z.namelist())==len(names)+1
    assert set(z.namelist())=={name+'/'+k for k in names|{'SHA256SUMS.txt'}}
    for f in z.namelist():assert f in covered and z.read(f)==(root/f).read_bytes(),f
    files={x.name:sha(x.read_bytes()) for sub in ('lean','base') for x in (p/sub).glob('*.lean')}
    assert len(files)==modules
    if previous:assert {f.name:sha(f.read_bytes()) for f in (p/'base').glob('*.lean')}==previous
    previous=files
    logs=p/'evidence/logs'
    idx=json.loads((logs/'INDEX.json').read_text())
    assert len(idx)==count
    assert sum(m['kind']=='theorem' and m['file'].startswith('lean/') for m in idx.values())==added
    for n,m in idx.items():
        assert set(m['axioms'])<={'propext','Quot.sound','Classical.choice'}
        assert files[Path(m['file']).name]==m['sha256']
        assert n.split('.')[-1] in (p/m['file']).read_text().splitlines()[m['line']-1]
    assert len((logs/'Closure.log').read_text().splitlines())==count
    errors=(logs/'Reject.log').read_text()
    assert errors.count('error:')==controls
    assert set(re.findall(r'error: type mismatch\s+k(\d+)\s+has type',errors))==set(map(str,range(controls)))
    receipt=(root/'recheck'/(name+'.log')).read_text()
    assert len(re.findall(r'^PASS ',receipt,re.M))==modules
    assert 'all '+str(controls)+' invalid type substitutions rejected' in receipt
    print(name,modules,'modules;',added,'added theorem declarations;',controls,'rejection diagnostics')
print('PASS: checked',len(covered),'manifest entries. Use verify.py in each study for fresh Lean compilation.')
