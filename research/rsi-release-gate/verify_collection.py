"""Offline byte comparison. Does not execute any archived files. Python 3.12."""
from pathlib import Path, PurePosixPath
import sys, hashlib, io, json, zipfile, stat, argparse
HERE=Path(__file__).resolve().parent
def require(test,what):
    if not test: raise RuntimeError(what)
def sha(b):return hashlib.sha256(b).hexdigest()
def safe(n):
    p=PurePosixPath(n)
    require(n==str(p) and p.parts and not p.is_absolute() and '..' not in p.parts and '\\' not in n,n)
    return Path(*p.parts)
def put(p,data):
    p.parent.mkdir(mode=0o700,parents=True,exist_ok=True)
    with p.open('xb') as f:f.write(data)
def check_archive(data,spec):
    require((len(data),sha(data))==(spec['bytes'],spec['sha256']),spec['file'])
def main(dst=None):
    manifest=HERE/'HANDOFF.sha256'
    portable=manifest.is_file()
    if not portable:manifest=HERE/'PUBLICATION.sha256'
    keys=set()
    for row in manifest.read_text().splitlines():
        d,key=row.split('  ',1)
        p=HERE/safe(key);require(key not in keys and not p.is_symlink() and p.resolve().is_relative_to(HERE) and sha(p.read_bytes())==d,key);keys.add(key)
    inventory={p.relative_to(HERE).as_posix() for p in HERE.rglob('*') if p.is_file() and p!=manifest}
    require(keys==inventory,'manifest coverage')
    print('Inventory:',len(keys),'SHA-256 entries match.')
    db=json.loads((HERE/'CATALOG.json').read_text())
    chain=db['snapshots']
    require(len(chain)==10 and len({a['root'] for a in chain})==10,'chain')
    if dst is not None:dst.mkdir(mode=0o700,exist_ok=False)
    data=(HERE/'archives'/safe(chain[-1]['file'])).read_bytes()
    total=0
    for e in reversed(chain):
        check_archive(data,e)
        if not portable:
            require((HERE/'archives'/safe(e['file'])).read_bytes()==data,'archive replica')
        if dst is not None:put(dst/'archives'/safe(e['file']),data)
        with zipfile.ZipFile(io.BytesIO(data)) as z:
            require(len(z.namelist())==len(set(z.namelist()))==e['files'],e['file'])
            for i in z.infolist():
                n=safe(i.filename);require(n.parts[0]==e['root'] and not stat.S_ISLNK(i.external_attr>>16) and not i.is_dir(),i.filename)
                b=z.read(i)
                if not portable:require((HERE/'packages'/n).read_bytes()==b,i.filename)
                if dst is not None:put(dst/'packages'/n,b)
                total+=1
            k=e['embedded_predecessor']
            require(bool(k)==(e!=chain[0]),e['file'])
            if k:data=z.read(k)
        print('OK',e['file'],e['files'])
    require(total==1958,'expected member count')
    if portable:
        for a in db['historical']:
            raw=(HERE/'history'/safe(a['file'])).read_bytes()
            check_archive(raw,a)
            with zipfile.ZipFile(io.BytesIO(raw)) as z:require(z.testzip() is None,a['file'])
            print('Prior public supplement:',a['file'],'matches.')
    print('PASS: 10 original ZIPs, 9 nested links and 1,958 member paths. Integrity only, not proof checking.')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--materialize',type=Path,help='write all ten original ZIPs and expanded research trees in a new directory')
    main(p.parse_args().materialize)
