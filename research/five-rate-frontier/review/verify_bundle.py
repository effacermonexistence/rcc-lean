"""Read-only checks for the portable handoff (Python 3.12 stdlib). Runs no archived code."""
from pathlib import Path,PurePosixPath
import hashlib,io,json,zipfile,stat
root=Path(__file__).resolve().parents[1]
def digest(b): return hashlib.sha256(b).hexdigest()
def members(z):
    fs={}
    assert z.testzip() is None
    for i in z.infolist():
        if i.is_dir():continue
        k=i.filename
        assert k not in fs and not PurePosixPath(k).is_absolute() and '..' not in PurePosixPath(k).parts
        assert not stat.S_ISLNK(i.external_attr>>16)
        fs[k]=z.read(i)
    return fs
def check():
    assert __debug__
    for line in (root/'HANDOFF.sha256').read_text().splitlines():
        h,p=line.split('  ',1)
        assert not PurePosixPath(p).is_absolute() and '..' not in PurePosixPath(p).parts
        assert digest((root/p).read_bytes())==h,p
    a=root/'RCC-Review-Pack.zip'
    assert digest(a.read_bytes())=='b1e70b4bb600316c7480a96dbc0761c4444ffa9e754018bd7995b0f3c00a704a'
    history=members(zipfile.ZipFile(a))
    cat=json.loads(next(b for k,b in history.items() if PurePosixPath(k).name=='catalog.json'))
    bins={PurePosixPath(k).name:b for k,b in history.items() if k.endswith('.zip')}
    assert len(bins)==len(cat['studies'])==22
    total=0
    for study in cat['studies']:
        b=bins[study['name']]
        assert len(b)==study['bytes'] and digest(b)==study['sha256']
        z=zipfile.ZipFile(io.BytesIO(b))
        assert z.testzip() is None
        total+=sum(not x.is_dir() for x in z.infolist())
    print('Historical pack:',len(bins),'archives;',total,'inner files (not deduplicated)')
    n='RCC-Five-Rate-Frontier'
    p=root/(n+'.zip')
    assert digest(p.read_bytes())=='d76c2f5a97db6e80be44805b6dcc2b5782bb2a0adaddcbd7014f7912ab499b8f'
    fs=members(zipfile.ZipFile(p));assert len(fs)==166
    for line in fs[n+'/SHA256SUMS.txt'].decode().splitlines():
        h,k=line.split('  ',1)
        assert digest(fs[n+'/'+k])==h
    origin=json.loads(fs[n+'/BASE.json'])['packages']
    for k,meta in origin.items():
        if k in bins:b=bins[k]
        elif k=='RCC-Control-Integration.zip':b=(root/k).read_bytes()
        else:b=fs[n+'/originals/'+k]
        assert digest(b)==meta['sha256'],k
        if (root/k).is_file():assert (root/k).read_bytes()==b
    print('Five-Rate Frontier:',len(fs),'files;',len(origin),'input archive pins matched')
if __name__=='__main__':check()
