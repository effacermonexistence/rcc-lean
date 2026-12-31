"""Merged build, theorem provenance, type and dependency checks. No tests counted as theorems."""
import build as kit
from build import root,sha
import re, json, zipfile,sys,subprocess as sp
from pathlib import Path
groups=['upstream','prior','proof']
def inventory():
    db={}
    for module,p in kit.modules(groups).items():
        names=[]
        source=p.read_text()
        clean=re.sub(r'/-.*?-/|--[^\n]*',lambda m:'\n'*m[0].count('\n'),source,flags=re.S)
        for no,line in enumerate(clean.splitlines(),1):
            line=line.strip()
            if line.startswith('namespace '):names.append(line.split()[1])
            if line.startswith('end '):assert names.pop()==line.split()[1]
            match=re.match(r'^(?:noncomputable )?(theorem|lemma|def|structure|inductive|abbrev) (\S+)',line)
            if not match:continue
            n='.'.join(names+[match[2]]);assert n not in db,n
            f=str(p.relative_to(root))
            layer='new' if f.startswith('proof/') else 'other-frontier' if f.startswith('prior/') else 'common' if module in ['Moving','Unbounded'] else 'prior-Core' if module=='Core' else 'Autonomy'
            db[n]=dict(file=f,line=no,sha256=sha(p.read_bytes()),kind=match[1],layer=layer)
        assert not names
    return db
def audit(b,o):
    db=inventory()
    mods=kit.modules(groups)
    imp=''.join('import '+m+'\n' for m in mods)
    def test(name,src,fail=False):
        s=kit.run(b,name,src,fail)
        (o/(name+'.log')).write_text(s)
        return s
    log=test('AxiomScan',imp+''.join('#print axioms '+k+'\n' for k in db))
    assert len(db)==len(log.splitlines()),(len(db),len(log.splitlines()))
    for (k,r),l in zip(db.items(),log.splitlines()):
        assert l.startswith("'"+k+"' "),l
        ax=[] if l.endswith('does not depend on any axioms') else sorted(l.split('[')[-1][:-1].split(', '))
        assert set(ax)<={'Classical.choice','propext','Quot.sound'},(k,ax)
        r['axioms']=ax
    test('Types',imp+''.join('#check '+k+'\n' for k,r in db.items() if r['layer']!='other-frontier'))
    with zipfile.ZipFile(root/'originals/RCC-Five-Rate-Frontier.zip') as z:
        prev=json.loads(z.read('RCC-Five-Rate-Frontier/logs/lean/INDEX.json'))
    assert set(prev)=={n for n,v in db.items() if v['layer'] in ['common','other-frontier']}
    for k,r in prev.items():
        for key in ['kind','line','sha256','axioms']:assert r[key]==db[k][key],(k,key)
    assert len(prev)==1418
    def isth(r):return r['kind'] in ('theorem','lemma')
    def count(rows):
        return dict(explicit=len(rows),theorems=sum(map(isth,rows)),
          no_axioms=sum(not r['axioms'] for r in rows),theorems_no_axioms=sum(not r['axioms'] and isth(r) for r in rows))
    summary={k:count([v for v in db.values() if v['layer']==k]) for k in ['common','other-frontier','prior-Core','Autonomy','new']}
    assert [s['theorems'] for s in summary.values()][:4]==[8,736,4,31]
    summary.update(union=count(list(db.values())),compiled=len(mods),old_index_matches=len(prev))
    old=test('Reject',(root/'upstream/Reject.lean').read_text(),True)
    assert old.count('error: type mismatch')==old.count('error:')==5
    for k in ('obedientButNotAutonomous','possible','Consent.processFailure','Evidence.auditFails','learningAllowed'):
        assert 'type mismatch\n  '+k in old,k
    test('Valid',(root/'checks/Valid.lean').read_text())
    fail=test('Invert',(root/'checks/Invert.lean').read_text(),True)
    assert fail.count('error:')==fail.count('error: type mismatch')==26
    assert all('type mismatch\n  guard%d\n'%i in fail for i in range(26))
    summary.update(autonomy_controls=5,new_controls=26,unapproved_axiom_uses=0)
    for name,data in [('INDEX',db),('SUMMARY',summary)]:
        (o/(name+'.json')).write_text(json.dumps(data,indent=1,ensure_ascii=False)+'\n')
    print('Audit OK:',summary,flush=True)
    return summary
if __name__=='__main__':
    assert __debug__
    b,o=[Path(x).resolve() for x in sys.argv[1:]]
    o.mkdir()
    audit(b,o)
