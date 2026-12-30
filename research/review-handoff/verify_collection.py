"""Offline integrity check, Python 3.10+. No extraction or execution of study code."""
from pathlib import Path, PurePosixPath
from hashlib import sha256
import sys, io, json, stat, zipfile
def check(ok,why):
    if not ok:raise ValueError(why)
def digest(b):return sha256(b).hexdigest()
def inventory(z):
    fs={}; cr=z.testzip()
    check(cr is None,cr)
    for i in z.infolist():
        path=PurePosixPath(i.filename)
        check(not path.is_absolute() and '..' not in path.parts and '\\' not in i.filename and not stat.S_ISLNK(i.external_attr>>16),i.filename)
        if not i.is_dir():
            check(i.filename not in fs,i.filename)
            fs[i.filename]=z.read(i.filename)
    return fs
def lines(b):
    rows={}
    for line in b.decode('utf-8').splitlines():
        h,name=line.split(None,1);name=name.removeprefix('./')
        check(name not in rows,name)
        rows[name]=h
    return rows
def payload(data):
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        docs=inventory(z)
    roots={k.split('/')[0] for k in docs}
    check(len(roots)==1,'single study root')
    root=next(iter(roots))
    files={n[len(root)+1:]:d for n,d in docs.items()}
    mf=lines(files['SHA256SUMS.txt'])
    check(set(mf)==set(files)-{'SHA256SUMS.txt'},root+': inventory')
    for k,h in mf.items():check(digest(files[k])==h,root+'/'+k)
    return root,files
def audit(pack):
    with zipfile.ZipFile(pack) as z:files=inventory(z)
    mf=lines(files['SHA256SUMS.txt'])
    check(set(mf)==set(files)-{'SHA256SUMS.txt'},'pack inventory')
    for name,h in mf.items():check(digest(files[name])==h,name)
    cat=json.loads(files['catalog.json']); archive=cat['studies']
    check(set('archives/'+x['name'] for x in archive)=={k for k in files if k.startswith('archives/')},'missing archive')
    check(len(archive)==len({x['sha256'] for x in archive}),'duplicate archive')
    totals=0;records={};materials={}
    for r in archive:
        data=files['archives/'+r['name']]
        check(len(data)==r['bytes'] and digest(data)==r['sha256'],r['name'])
        base,got=payload(data)
        check(base==r['root'] and len(got)==r['files'],r['name'])
        totals+=len(got)-1
        materials[base]=got
        if base.startswith('RCC-Action-Dependent-Control-'):
            records=json.loads(got['verification/SUMMARY.json'])
            idx=json.loads(got['verification/INDEX.json'])
            for k,x in idx.items():
                check(digest(got[x['file']])==x['sha256'],k)
                check(set(x['axioms'])<={'propext','Quot.sound','Classical.choice'},k)
            check(sum(x['kind'] in ('theorem','lemma') for x in idx.values())==records['all']['theorems']==477,'index')
            check(len(idx)==records['all']['explicit']==892,'declarations')
    m=materials['RCC-Matched-Control-20261230'];q=materials['RCC-Condition-Discovery-Public']
    check(m['results/B.csv']==q['src/B.csv'],'B.csv provenance')
    check(json.loads(m['results/summary.json'])['SAT_queries']==1152,'primary comparison')
    for f,h in json.loads(q['PUBLIC-ORIGIN.json'])['retained_unchanged'].items():
        check(digest(q[f])==h,'public derivative: '+f)
    check(not ({'src/os1.py','table/decisions.json','table/decision-key.json','table/sample.json','scores/fields.csv'}&set(q)),'publication filter')
    check(len(cat['releases'])==10 and sum(len(r['assets']) for r in cat['releases'])==167,'release index')
    print('PASS: %d distinct study ZIPs; %d nested manifest entries; %d releases indexed.'%(len(archive),totals,len(cat['releases'])))
    print('Check scope: bytes, inventories, stored proof index and listed dependencies. No new Lean or solver run.')
if __name__=='__main__':audit(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('RCC-Review-Pack.zip'))
