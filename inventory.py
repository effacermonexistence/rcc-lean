"""Build staged copies in isolation. Record kernel-reported types and direct dependencies.
Usage: python3 inventory.py PATH_TO_REAL_LEAN NEW_DIRECTORY
Source-only mirrors are checked against original archive members before compilation."""
import os,sys,zipfile,re,json,collections,subprocess as sp,hashlib,io,shutil
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from replay_originals import prepare,root
assert __debug__
lean=Path(sys.argv[1]).resolve()
assert '4.19.0,' in sp.check_output([lean,'--version'],text=True)
tmp=Path(sys.argv[2]).resolve();tmp.mkdir(exist_ok=True)
if not (tmp/'handoff').exists():prepare(tmp)
src=tmp/'handoff'
def dig(b):return hashlib.sha256(b).hexdigest()
def read(z):
    return {k:z.read(k) for k in z.namelist() if k.endswith('.lean')}
def dump(v):return json.dumps(v,sort_keys=True,ensure_ascii=False,separators=(',',':'))
def packages():
    for n in sorted((src/'src').iterdir()):
        if not n.is_dir():continue
        p=(src/'originals'/('RCC-'+n.name+'-Lean.zip'))
        with zipfile.ZipFile(p) as z: files=read(z)
        data={}
        for f in n.glob('*.lean'):
            pin=f.read_bytes()
            assert any(Path(k).name==f.name and b==pin for k,b in files.items()),f
            data[f.stem]=pin
        assert len(data)==len(files),(n,len(data),len(files))
        extra={}
        if n.name=='Cross-Audit':
            with zipfile.ZipFile(root/'artifacts/RCC-RSI-Control-d3f335c.zip') as z:
                path='RCC-RSI-Control-d3f335c/'
                for m,row in json.loads(z.read(path+'evidence/build/modules.json')).items():
                    b=z.read(path+row['file']);assert dig(b)==row['raw']
                    if m=='Relay':b=b.replace(b'import Cuts\n',b'import AuthorityCuts\n',1)
                    assert dig(b)==row['compiled']
                    extra[m]=b
        if n.name=='Replaceable-Control':
            data['ScopeTest']=(src/'originals/RCC-ScopeTest.lean').read_bytes()
        if n.name=='Selector':
            assert data['Selector']==(src/'originals/Selector.lean').read_bytes()
        yield n.name,data,extra
def extract(arg):
    name,data,extra=arg;d=tmp/name;d.mkdir(exist_ok=True)
    env=dict(HOME=str(tmp),PATH=str(lean.parent)+':/usr/bin:/bin',LANG='en_US.UTF-8',TMPDIR=str(tmp),LEAN_PATH=str(d))
    files=extra|data
    def run(args):
        r=sp.run([lean,*args],cwd=d,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
        if r.returncode or 'sorryAx' in r.stdout:raise ValueError(name,args,r.stdout[-900:])
        return r.stdout
    fingerprint={}
    def build(m):
        if m in fingerprint:return fingerprint[m]
        code=files[m]
        ims=[n for n in re.findall(r'^import (\w+)',code.decode(),re.M) if n!='Std']
        key=dig(dump([m,dig(code),[build(i) for i in ims]]).encode())
        fp=d/(m+'.lean');out=d/(m+'.olean')
        if not out.exists() or not fp.exists() or fp.read_bytes()!=code:
            fp.write_bytes(code)
            run(['-DmaxHeartbeats=3600000','-o',out.name,fp.name])
        fingerprint[m]=key
        return key
    for m in data:build(m)
    probe='import Lean\n'+''.join('import '+m+'\n' for m in sorted(data))
    probe+=(root/'Inventory.inc').read_text().replace('@FILES@',dump(sorted(data)))
    (d/'AuditRows.lean').write_text(probe)
    log=d/'kernel.jsonl'
    if not log.exists():log.write_text(run(['AuditRows.lean']))
    rows=[];loc={}
    for m,b in data.items():
        for i,line in enumerate(b.decode().splitlines(),1):
            q=re.match(r'^\s*(?:private |noncomputable |protected )*(theorem|lemma|def|abbrev|structure|inductive)\s+(\S+)',line)
            if q:loc[m,i]=(q[1],q[2].split('(')[0])
    for line in log.read_text().splitlines():
        if not line.startswith('DECL '):continue
        obj=json.loads(line[5:]);m=obj['module'];i=obj['line']
        if (m,i) not in loc:continue
        kind,n=loc[m,i]
        if obj['name']!=n and not obj['name'].endswith('.'+n):continue
        if obj['theorem'] != (kind in ('theorem','lemma')):continue
        assert set(obj['axioms'])<={'propext','Classical.choice','Quot.sound'},obj
        del loc[m,i]
        for k in ['typeDeps','deps','axioms']:obj[k]=sorted(obj[k])
        obj.update(kind=kind,source=dig(data[m]),closure=fingerprint[m],snapshot=name)
        rows.append(obj)
    if loc:raise ValueError(name,sorted(loc.items())[:8])
    print(name,len(data),len(rows),sum(r['theorem'] for r in rows),flush=True)
    return sorted(rows,key=lambda e:(e['module'],e['line']))
packs=list(packages())
assert len(packs)==17 and sum(len(d) for _,d,_ in packs)==178
with ThreadPoolExecutor(max_workers=2) as ex:
    allrows=sum(list(ex.map(extract,packs)),[])
groups={}
for row in allrows:
    x=row.copy();pkg=x.pop('snapshot')
    g=dig(dump(x).encode())
    groups.setdefault(g,dict(**x,snapshots=[]))['snapshots'].append(pkg)
out=tmp/'catalog.json'
out.write_text(dump(groups)+'\n')
t=[r for r in groups.values() if r['theorem']]
print('Named theorem occurrences (scope included)',sum(len(r['snapshots']) for r in t),
      'distinct fully qualified user names',len({r['name'] for r in t}),
      'distinct strict provenance records',len(t),'index records',len(groups))
print('Nonstandard axiom dependencies: none. Selector standalone = archive module (identical bytes).')

