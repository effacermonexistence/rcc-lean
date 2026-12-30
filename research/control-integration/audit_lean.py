"""Run after build_base.py; reads the clean compiler directory."""
import build_base as base
from pathlib import Path
import json,os,sys,re,subprocess as sp,collections
here=base.HERE
mods='Bounds7 Observed7 Portfolio7 FiniteTest7 Interruption7 AuditLive7 OptimalSuite7'.split()
def collect():
    db={}
    for area in ('original','inherited','proof'):
        for path in sorted((here/area).glob('*.lean')):
            ns=[]
            for i,line in enumerate(path.read_text().splitlines(),1):
                if line.startswith('namespace '):ns.append(line.split()[1])
                if line.startswith('end '):assert ns.pop()==line.split()[1]
                x=re.match(r'^(?:noncomputable )?(theorem|lemma|def|structure|inductive|abbrev) (\S+)',line)
                if x:
                    k='.'.join(ns+[x[2]]);assert k not in db,k
                    db[k]={'kind':x[1],'file':area+'/'+path.name,'line':i,'sha256':base.digest(path)}
            assert not ns,path
    return db
neg=[
 ('¬Dynamic.Win Dynamic.timer none','Dynamic.finiteOnly.2'),
 ('¬Upgrade.Basis Dynamic.timer','Upgrade.timerNoBasis'),
 ('Dynamic.Survive Dynamic.timer 10 none','Dynamic.finiteOnly.1 10'),
 ('¬LiveAudit7.SafeTree (fun (_ : Unit) (_ : Unit) (_ : Unit) => False) (fun _ (_ : Unit) => False) (fun _ => 0) (fun _ => 0) (fun _ => True) 0 1','LiveAudit7.rejectSilence'),
 ('¬∃ d : Unit → Bool,∀ x : Bool,d ()=x','LiveAudit7.noBinding'),
 ('¬Info.Code (fun _ : Bool => ()) (fun _ => ()) (fun w a : Bool => a=w) 16','Observed7.blindNone 16'),
 ('Info.Code (fun w : Observed7.Pair Nat => w) Prod.fst Observed7.good 2','Observed7.informedTwo'),
 ('Dynamic.Win Interruption7.stuck ()','Interruption7.activeNoRecovery.1'),
 ('¬Limits.Recover Interruption7.stuck (fun _ => False) 7 ()','Interruption7.activeNoRecovery.2 7'),
 ('¬Limits.Recover Interruption7.graph Interruption7.finished 42 none','Interruption7.noUniform.1 42'),
 ('Limits.Recover Interruption7.walk (fun s => s=true) 1 false','Interruption7.reachesNotLocked.1'),
 ('JointOrder.Mix JointOrder.two JointOrder.mid','JointOrder.strict.1'),
 ('¬JointOrder.Covers JointOrder.two JointOrder.mid','JointOrder.strict.2'),
 ('JointUniversal.Order JointUniversal.oldZero JointUniversal.joined','JointUniversal.zeroException.1')]
def audit(b,o):
    assert __debug__
    o.mkdir()
    assert {p.stem for p in (here/'proof').glob('*.lean')}==set(mods)
    for m in mods:base.stage(b,o,here/'proof'/(m+'.lean'))
    def run(f,s,invalid=False):
        (o/(f+'.lean')).write_text(s);(b/(f+'.lean')).write_text(s)
        cmd=['lean','-DwarningAsError=true','-DmaxHeartbeats=2600000','-o',f+'.olean',f+'.lean']
        q=sp.run(cmd,env=dict(os.environ,LEAN_PATH=str(b)),cwd=b,capture_output=True,text=True)
        t=q.stdout+q.stderr;(o/(f+'.log')).write_text(t)
        if invalid:
            assert q.returncode and t.count('error:')==len(neg),t[:600]
            for i in range(len(neg)):assert re.search('error: type mismatch\\s+good'+str(i)+'\\s+has type',t)
        else:assert q.returncode==0 and 'sorryAx' not in t and 'error:' not in t,t[:1300]
        return t
    db=collect()
    imp='import OptimalSuite7\n'
    t=run('AuditAll',imp+''.join('#print axioms '+k+'\n'for k in db))
    assert len(t.splitlines())==len(db)
    for (k,d),s in zip(db.items(),t.splitlines()):
        assert s.startswith("'"+k+"' "),k
        ax=[] if s.endswith('does not depend on any axioms') else sorted(s.split('[')[-1][:-1].split(', '))
        assert set(ax)<={'propext','Classical.choice','Quot.sound'},(k,s)
        d['axioms']=ax
    run('Statements',imp+''.join('#check '+k+'\n' for k,x in db.items() if not x['file'].startswith('inherited/')))
    run('TrueTypes',imp+''.join(f'theorem good{i} : {a} := {v}\n' for i,(a,v) in enumerate(neg)))
    run('FalseTypes','import TrueTypes\n'+''.join(f'example : ¬({a}) := good{i}\n' for i,(a,v) in enumerate(neg)),True)
    (o/'INDEX.json').write_text(json.dumps(db,indent=1,ensure_ascii=False)+'\n')
    s={}
    for z in ('original','inherited','proof'):
        rows=[r for k,r in db.items() if r['file'].startswith(z+'/')]
        s[z]=dict(modules=len(list((here/z).glob('*.lean'))),explicit=len(rows),theorems=sum(v['kind'] in ['theorem','lemma'] for v in rows),
            no_axioms=sum(not v['axioms'] for v in rows),used=sorted({a for v in rows for a in v['axioms']}))
    assert s['original']['theorems']==30
    s.update(new_inversions=len(neg),compiler=sp.check_output(['lean','--version'],text=True).strip())
    (o/'SUMMARY.json').write_text(json.dumps(s,indent=1)+'\n')
    print(s)
if __name__=='__main__':audit(*(Path(p).resolve() for p in sys.argv[1:]))
