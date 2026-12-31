"""Offline integrity verifier. Does not run any inner code. Python 3.12."""
from pathlib import Path,PurePosixPath
import io,hashlib,json,zipfile,stat,argparse
root=Path(__file__).resolve().parent
def require(x,s):
    if not x:raise ValueError(s)
def sha(x):return hashlib.sha256(x).hexdigest()
def safe(x):
    k=PurePosixPath(x)
    require(str(k)==x and k.parts and '..' not in k.parts and not k.is_absolute() and '\\' not in x,x)
    return k
def put(k,x):
    k.parent.mkdir(mode=0o700,parents=True,exist_ok=True)
    with k.open('xb') as f:f.write(x)
def verify(target=None):
    portable=(root/'HANDOFF.sha256').is_file()
    inventory='HANDOFF.sha256' if portable else 'PUBLICATION.sha256'
    files=set()
    for row in (root/inventory).read_text().splitlines():
        digest,name=row.split('  ',1)
        f=root/safe(name)
        require(name not in files and not f.is_symlink() and f.resolve().is_relative_to(root) and sha(f.read_bytes())==digest,name)
        files.add(name)
    require(files=={p.relative_to(root).as_posix() for p in root.rglob('*') if p.is_file() and p!=root/inventory},'inventory')
    entries=json.loads((root/'CATALOG.json').read_text())
    require(len(entries)==5,'wrong inventory')
    if target:target.mkdir(mode=0o700,exist_ok=False)
    data=(root/'archives'/safe(entries[-1]['archive'])).read_bytes()
    total=0
    for rec in entries[::-1]:
        name=rec['archive']
        require(len(data)==rec['bytes'] and sha(data)==rec['sha256'],name)
        if not portable:require(data==(root/'archives'/safe(name)).read_bytes(),name)
        if target:put(target/'archives'/safe(name),data)
        with zipfile.ZipFile(io.BytesIO(data)) as z:
            require(z.testzip() is None and len(set(z.namelist()))==len(z.namelist())==rec['members'],name)
            for info in z.infolist():
                key=safe(info.filename)
                require(key.parts[0]==rec['name'] and not stat.S_ISLNK(info.external_attr>>16),str(key))
                body=z.read(info)
                if not portable:require(body==(root/'packages'/key).read_bytes(),str(key))
                if target:put(target/'packages'/key,body)
                total+=1
            prev=rec['prior_member']
            if prev:data=z.read(prev)
        print('OK',name,rec['members'])
    require(total==387,'unexpected file count')
    print('PASS: five original snapshots; 387 member paths. Integrity only.')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--extract',type=Path,help='Optional new directory outside this package')
    dest=p.parse_args().extract
    if dest:require(not dest.resolve().is_relative_to(root),'choose an external path')
    verify(dest)
