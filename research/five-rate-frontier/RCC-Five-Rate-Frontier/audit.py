"""Axiom/statement inventory, direct comparison to prior release indices and paired controls."""
from pathlib import Path
from collections import Counter
import json, re, subprocess
import compile as kit
root=kit.root
def collect():
    db={}
    spec=json.loads((root/'BASE.json').read_text())['modules']
    for folder in ('base','proof'):
        for m,path in sorted(kit.order(folder).items()):
            stack=[]
            source=path.read_text()
            text=re.sub(r'/-.*?-/|--[^\n]*',lambda r:'\n'*r[0].count('\n'),source,flags=re.S)
            for i,line in enumerate(text.splitlines(),1):
                line=line.strip()
                if line.startswith('namespace '):stack.append(line.split()[1])
                if line.startswith('end '):assert stack.pop()==line.split()[1]
                decl=re.match(r'^(?:noncomputable )?(theorem|lemma|def|structure|inductive|abbrev) (\S+)',line)
                if not decl:continue
                name='.'.join(stack+[decl[2]])
                assert name not in db,name
                db[name]=dict(kind=decl[1],file=folder+'/'+path.name,line=i,sha256=kit.sha(path),
                  origins=[k.split('!')[0] for k in spec[m]['origins']] if folder=='base' else ['this work'])
            assert not stack,path
    return db

def audit(b,out):
    db=collect()
    mods=list(kit.order('base'))+list(kit.order('proof'))
    assert len(set(mods))==len(mods)
    imp=''.join('import '+n+'\n' for n in mods)
    def test(label,src,invalid=False):
        s=kit.run(b,label,src,invalid)
        (out/(label+'.log')).write_text(s)
        return s
    text=test('AxCheck',imp+''.join('#print axioms '+k+'\n' for k in db))
    assert len(db)==len(text.splitlines()),(len(db),len(text.splitlines()))
    for (name,x),line in zip(db.items(),text.splitlines()):
        assert line.startswith("'"+name+"' "),line
        ax=[] if line.endswith('does not depend on any axioms') else sorted(line.split('[')[-1][:-1].split(', '))
        assert set(ax)<={'Classical.choice','Quot.sound','propext'},(name,ax)
        x['axioms']=ax
    assert not db['LocalControl.exactRelation']['axioms']
    test('Types',imp+''.join('#check '+k+'\n' for k,x in db.items() if x['file'].startswith('proof/') or 'RCC-Moving.zip' in x['origins']))
    (out/'INDEX.json').write_text(json.dumps(db,ensure_ascii=False,indent=1)+'\n')
    isth=lambda d:d['kind'] in ('theorem','lemma')
    def stats(rows):
        return dict(modules_with_named_declarations=len({r['file'] for r in rows}),explicit=len(rows),theorems=sum(map(isth,rows)),
             no_axioms=sum(not x['axioms'] for x in rows),theorems_no_axioms=sum(not x['axioms'] and isth(x) for x in rows))
    s={'compiled_modules':len(mods),'compiler':subprocess.check_output(['lean','--version'],text=True).strip(),'union':stats(list(db.values())),
       'by_origin':{},'first_seen':{},'controls':{}}
    for tag in list(json.loads((root/'BASE.json').read_text())['packages'])+['this work']:
        s['by_origin'][tag]=stats([x for x in db.values() if tag in x['origins']])
        s['first_seen'][tag]=stats([x for x in db.values() if tag==x['origins'][0]])
    for tag,v in zip(s['by_origin'].values(),[343,398,365,477,535,12,31]):
        assert tag['theorems']==v,(tag,v)
    for group,pos,neg,count in [('qr','Witness','Reject',21),('cover','Witness','Reject',12),
                              ('action','Accept','RejectExtension',14),('control','TrueTypes','FalseTypes',14),
                              ('original07',None,'False07',5),('',None,'LocalReject',2),('moving',None,'Reject',2),('','TrueNew','FalseNew',26)]:
        p=root/'checks'/group
        # The parent Q and R tests have identical first 15 rows; use R once.
        # Use the original module names in a throwaway subdirectory per test pair.
        work=b/('test_'+(group or neg))
        work.mkdir()
        for obj in b.glob('*.olean'):(work/obj.name).symlink_to(obj)
        if pos:
            kit.run(work,pos,(p/(pos+'.lean')).read_text())
        src=((root if neg=='LocalReject' else p)/(neg+'.lean')).read_text()
        log=kit.run(work,neg,src,negative=True)
        (out/((group or neg)+'-negative.log')).write_text(log)
        assert log.count('error:')==count,(neg,log[:400])
        if pos:
            names=re.findall(r':= (\w+)$',src,re.M)
            assert len(names)==count
            for nm in names:assert re.search(r'error: type mismatch\s+'+nm+r'\s+has type',log),log[:400]
        elif neg=='LocalReject':assert log.count("tactic 'decide' proved that the proposition")==2 and log.count('2 ≤ 1\nis false')==2,log
        elif group=='moving':
            assert log.count('type mismatch')==2 and 'noBudget' in log and 'flipWorks' in log,log
        else:assert log.count('type mismatch')==5,log
        s['controls'][group or neg]=count
    s['negative_total']=sum(s['controls'].values())
    s['compiler_boundary']='standard Lean only, explicit declarations; tests not included in union'
    (out/'SUMMARY.json').write_text(json.dumps(s,indent=1)+'\n')
    print('union',s['union'],'new',s['by_origin']['this work'],'negative',s['negative_total'])
    return s

if __name__=='__main__':
    import sys
    assert __debug__
    b,o=map(lambda p:Path(p).resolve(),sys.argv[1:])
    o.mkdir();audit(b,o)
