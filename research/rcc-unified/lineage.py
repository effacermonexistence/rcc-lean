import hashlib,zipfile,sys,pathlib,collections
P=pathlib.Path
def sha(b):return hashlib.sha256(b).hexdigest()
local={str(x):sha(x.read_bytes()) for root in ('src','historical') for x in P(root).glob('*.lean')}
print('archive\tLean files\tbyte matches (including repeated files)\tSHA256')
for a in sys.argv[1:]:
 z=zipfile.ZipFile(a)
 for path in sorted(z.namelist()):
    if path.endswith('.zip'):
        import io
        b=z.read(path)
        q=zipfile.ZipFile(io.BytesIO(b))
        l=[sha(q.read(f)) for f in q.namelist() if f.endswith('.lean')]
        print(P(path).name,len(l),sum(h in local.values() for h in l),sha(b),sep='\t')
