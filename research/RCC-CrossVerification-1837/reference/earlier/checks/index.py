"""Build source pointers. Output to a NEW directory. No priority labels copied."""
import sys,json,re,hashlib
from pathlib import Path
repo,out=map(Path,sys.argv[1:3])
a=Path(__file__).resolve().parents[1]
log=(a/'evidence/replay.txt').read_text()
out.mkdir(exist_ok=False)
def emit(n,rows):
    assert len(set(x[0] for x in rows))==len(rows)
    (out/(n+'.tsv')).write_text('name\tfile\tline\tfile_sha256\taxioms\n'+''.join('\t'.join(map(str,x))+'\n' for x in sorted(rows)))
    print(n,len(rows))
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
stock=[]
s=repo/'sustainable'
index=json.loads((s/'index.json').read_text())
ax=json.loads((s/'evidence/axioms.json').read_text())
for name,(file,line) in index.items():
    p=repo/file
    assert p.is_file() and len(p.read_text().splitlines())>=line
    stock.append((name,file,line,digest(p),','.join(ax[name]) or 'none'))
assert len(stock)==797
emit('stock',stock)
new=[]
for p in (a/'lean').glob('*.lean'):
    text=p.read_text()
    ns,=re.findall(r'^namespace (\S+)',text,re.M)
    assert p.stem+' '+digest(p)+' ' in log
    for i,line in enumerate(text.splitlines(),1):
        if not line.startswith('theorem '):continue
        name=ns+'.'+line.split()[1]
        dep,=[x for x in log.splitlines() if x.startswith("'"+name+"' ")]
        new.append((name,p.relative_to(a),i,digest(p),dep.split('[')[-1][:-1] if '[' in dep else 'none'))
assert len(new)==127
emit('new',new)
