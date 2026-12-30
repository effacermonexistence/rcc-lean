"""Run with CPython >=3.10 and the real Lean 4.19.0 binary on PATH. New output only."""
from pathlib import Path
import re,sys,os,subprocess as sp,hashlib,json,shutil,tempfile,collections
if not __debug__:raise RuntimeError('Disable -O')
root=Path(__file__).resolve().parent
out=Path(sys.argv[1]).resolve()
out.mkdir()
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def check(p):
    for row in p.read_text().splitlines():
        k,f=row.split('  ',1);assert sha(p.parent/f)==k,f
check(root/'upstream/SHA256SUMS.txt')
check(root/'freeze.sha256')
exe=Path(shutil.which("lean")).resolve()
tests=[
('JointSwitch.Alone (JointSwitch.early 2 2) (fun _ => 2) 0','JointSwitch.strictExample.1'),
('¬JointSwitch.Shared (JointSwitch.late 2 2) (fun _ => 2) 0','JointSwitch.strictExample.2'),
('JointSwitch.Shared (JointSwitch.late 11 10) (fun _ => 2) 0','(JointSwitch.arbitraryGap 8).2.2'),
('JointCell.plan (JointCell.channel 0) (some 0) 2 1 3','JointCell.separated.1 0'),
('¬JointCell.plan (JointCell.channel 1) (some 0) 2 1 3','JointCell.separated.2.1 (some 0)'),
('JointOrder.Mix JointOrder.two JointOrder.mid','JointOrder.strict.1'),
('¬JointOrder.Covers JointOrder.two JointOrder.mid','JointOrder.strict.2'),
('JointUniversal.Order JointUniversal.oldZero JointUniversal.joined','JointUniversal.zeroException.1'),
('JointBridge.prepared JointBridge.lanes 1 1 5 (JointBridge.trial 2 2)','JointBridge.repairWindow.2.1'),
('¬JointBridge.prepared JointBridge.lanes 1 1 5 (JointBridge.trial 1 2)','JointBridge.repairWindow.2.2.1'),
('¬JointBridge.prepared JointBridge.lanes 1 1 5 (JointBridge.trial 2 3)','JointBridge.repairWindow.2.2.2'),
('¬JointRate.Safe 1 0 10 1 (JointRate.steady 4) JointRate.ramp (JointRate.installed 4)','JointRate.endpoint_trap.2.1'),
('JointRate.Safe 1 0 10 1 (JointRate.steady 5) JointRate.ramp (JointRate.installed 5)','JointRate.endpoint_trap.2.2'),
('∃ F, F 0=0 ∧ JointRate.Rising F ∧ JointSlope.Step 3 F ∧ JointSlope.Running 5 F 5 ∧ ¬JointSlope.Running 5 F 4 ∧ ¬JointSlope.Step 2 F','JointSlope.jumpWitness')]
mods='Switch ResidualJoint Refinement Universal Alignment RateJoint Bridge Slope'.split()
def verify(tmp):
    env={'PATH':str(exe.parent)+':/usr/bin:/bin','HOME':str(tmp.parent),'TMPDIR':str(tmp.parent),
        'LEAN_PATH':str(tmp),'LANG':'en_US.UTF-8'}
    index=json.loads((tmp/'logs/INDEX.json').read_text())
    old=set(index)
    for q in index.values():
        q['file']='upstream/'+q['file']
    def run(f,ofile=False,negative=False):
        c=[exe,'-DwarningAsError=true','-DmaxHeartbeats=2600000']
        if ofile:c+=['-o',f+'.olean']
        p=sp.run([*c,f+'.lean'],env=env,cwd=tmp,capture_output=True,text=True)
        txt=p.stdout+p.stderr
        (out/(f+'.log')).write_text(txt)
        if negative:
            assert p.returncode!=0 and txt.count('error:')==len(tests),txt[:700]
            for i in range(len(tests)):assert re.search(r'error: type mismatch\s+pass'+str(i)+r'\s+has type',txt)
        else:assert p.returncode==0 and 'error:' not in txt and 'sorryAx' not in txt,txt[-1000:]
        return txt
    assert set(mods)=={p.stem for p in (root/'proof').glob('*.lean')}
    for m in mods:
        f=root/'proof'/(m+'.lean');shutil.copyfile(f,tmp/f.name)
        body=f.read_text()
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|run_cmd|implemented_by|extern|opaque|partial)\b',re.sub(r'/-.*?-/|--[^\n]*','',body,flags=re.S))
        ns=[]
        for i,l in enumerate(body.splitlines(),1):
            if l.startswith('namespace '):ns.append(l.split()[1])
            if l.startswith('end '):assert ns.pop()==l.split()[1]
            mat=re.match(r'^(?:noncomputable )?(theorem|lemma|def|structure|abbrev|inductive) (\S+)',l)
            if mat:
                k='.'.join(ns+[mat[2]])
                assert k not in index,k
                index[k]={'kind':mat[1],'line':i,'file':'proof/'+f.name,'sha256':sha(f)}
        assert not ns
        run(m,True);print("PASS",m,sha(f),flush=True)
    new=[n for n in index if n not in old]
    def put(f,s):
        (out/(f+'.lean')).write_text(s)
        (tmp/(f+'.lean')).write_text(s)
    # Import exactly the final module (transitively imports every upstream and new file).
    put('AllAudit','import Slope\n'+''.join('#print axioms '+k+'\n' for k in index))
    lines=run('AllAudit').splitlines()
    assert len(lines)==len(index),(len(lines),len(index))
    for (k,v),l in zip(index.items(),lines):
        assert l.startswith("'"+k+"' "),l
        ax=[] if l.endswith('does not depend on any axioms') else sorted(l.split('[')[-1][:-1].split(', '))
        assert set(ax)<={'propext','Classical.choice','Quot.sound'}
        if k in old:assert ax==v['axioms']
        v['axioms']=ax
    put('Types','import Slope\n'+''.join('#check '+n+'\n' for n in new))
    run('Types')
    put('Accept','import Slope\n'+''.join(f'theorem pass{i} : {x} := {v}\n' for i,(x,v) in enumerate(tests)))
    run('Accept',True)
    put('RejectExtension','import Accept\n'+''.join(f'example : ¬({x}) := pass{i}\n' for i,(x,_) in enumerate(tests)))
    run('RejectExtension',negative=True)
    for f in ['Closure.log','INDEX.json','Reject.log','Results.log']:
        assert (tmp/'logs'/f).read_bytes()==(root/'upstream/evidence/logs'/f).read_bytes(),f
    (out/'INDEX.json').write_text(json.dumps(index,indent=1)+'\n')
    def stats(keys):
        return dict(explicit=len(keys),theorems=sum(index[k]['kind'] in ('theorem','lemma') for k in keys),
              no_axioms=sum(not index[k]['axioms'] for k in keys),axioms=sorted(set(x for k in keys for x in index[k]['axioms'])))
    info=dict(version=sp.check_output([exe,'--version'],text=True).strip(),upstream=stats(old),new=stats(new),all=stats(index),
        modules=[57,len(mods)],negative_controls=[21,len(tests)],by_module={m:stats([k for k in new if index[k]['file']=='proof/'+m+'.lean']) for m in mods})
    (out/'SUMMARY.json').write_text(json.dumps(info,indent=1)+'\n')
    print('PASS',info['all'],info['new'],'negative controls',info['negative_controls'])
with tempfile.TemporaryDirectory() as loc:
    tmp=Path(loc)/'build'
    with (out/'parent-build.log').open('w') as log:
        sp.run([sys.executable,'-B','-u',root/'upstream/verify.py',tmp],stdout=log,check=True)
    verify(tmp)
