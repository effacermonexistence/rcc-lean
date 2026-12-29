"""Independent reproduction. Lean 4.19.0, Python >=3.10. Output directory must be new."""
from pathlib import Path
import os,sys,zipfile,re,json,subprocess as sp,hashlib,shutil
from collections import Counter
assert __debug__ and sys.version_info>=(3,10)
root=Path(__file__).resolve().parents[1]
out=Path(sys.argv[1]).resolve();out.mkdir()
logs=out/'logs';logs.mkdir()
src=root/'original'
lean=Path(shutil.which('lean')).resolve()
ver=sp.check_output([lean,'--version'],text=True).strip()
assert 'version 4.19.0,' in ver
print(ver,sys.version.split()[0])
sp.run([sys.executable,'-B',root/'checks/pins.py'],check=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
for line in (root/'prior/SHA256SUMS.txt').read_text().splitlines():
    h,n=line.split(maxsplit=1);assert h==sha((root/'prior'/n).read_bytes())
env=dict(HOME=str(out),LANG='en_US.UTF-8',PATH=str(lean.parent)+':'+str(Path(sys.executable).parent)+':'+os.environ['PATH'],TMPDIR=str(out),PYTHONDONTWRITEBYTECODE='1')
def run(cwd,cmd,target):
    r=sp.run(cmd,cwd=cwd,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    (logs/target).write_text(r.stdout)
    if r.returncode or 'sorryAx' in r.stdout or 'error:' in r.stdout:raise RuntimeError(target+' '+r.stdout[-1600:])
    return r.stdout
parts={'Joint-Control':('replay.py',32,26),'Minimum-Trust':('audit.py',8,30)}
new=set('Joint Online Example Authority Cuts Relay Trust Boundary'.split())
def phase(p,group):
    if group in parts:
        return group+('/new' if (p.stem in new and not(group=='Joint-Control' and p.stem=='Cuts')) else '/inherited')
    return group
def read(p,group):
    raw=p.read_bytes();s=raw.decode()
    core=re.sub(r'/-.*?-/|--[^\n]*','',s,flags=re.S)
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_cmd|run_tac|implemented_by|extern|opaque|partial)\b',core),p
    ns=[]
    for i,line in enumerate(s.splitlines(),1):
        if line.startswith('namespace '):ns.append(line.split()[1])
        if line.startswith('end '):assert ns.pop()==line.split()[1]
        m=re.match(r'^(?:noncomputable )?(theorem|lemma|def|structure|inductive|abbrev) (\S+)',line)
        if m:
            yield '.'.join(ns+[m[2]]),dict(file=str(p.relative_to(root)),line=i,kind=m[1],group=phase(p,group),sha256=sha(raw))
    assert not ns
def audit(d,mods,idx,label):
    env['LEAN_PATH']=str(d)
    header=''.join('import '+m+'\n' for m in mods)
    for op in ['axioms','check']:
        key=label+'-'+op
        body=header+''.join(('#print axioms ' if op=='axioms' else '#check ')+n+'\n' for n in idx)
        f=d/'Inspect.lean';f.write_text(body)
        (logs/(key+'.lean')).write_text(body)
        lines=run(d,[lean,'-DwarningAsError=true',f.name],key+'.log').splitlines()
        if op=='check':
            for n,v in idx.items():
                if v['kind']=='theorem':assert any(t.startswith(n+' ') for t in lines),n
        else:
            assert len(lines)==len(idx)
            for (n,v),x in zip(idx.items(),lines):
                assert x.startswith("'"+n+"' "),n
                ax=[] if x.endswith('does not depend on any axioms') else sorted(x.split('[')[-1][:-1].split(', '))
                assert set(ax)<={'propext','Classical.choice','Quot.sound'},(n,ax)
                v['axioms']=ax
    for g in sorted({v['group'] for v in idx.values()}):
        arr=[v for v in idx.values() if v['group']==g]
        th=[v for v in arr if v['kind']=='theorem']
        print(label,g,len(arr),'names;',len(th),'theorems;',sum(not r['axioms'] for r in th),'axiom-free theorems')
    (logs/(label+'.json')).write_text(json.dumps(idx,indent=1,ensure_ascii=False)+'\n')
isolated={}
for pkg,(py,num,added) in parts.items():
    d=out/pkg;d.mkdir()
    with zipfile.ZipFile(src/('RCC-'+pkg+'-Lean.zip')) as z:z.extractall(d)
    env.pop('LEAN_PATH',None)
    actual=run(d,[sys.executable,'-Bu',py],pkg+'-replay.log')
    assert actual.splitlines()[1:]==(src/pkg/'verification.log').read_text().splitlines()[1:]
    ps=sorted((src/pkg).glob('*.lean'))
    assert len(ps)==num and {p.stem for p in ps}=={p.stem for p in d.glob('*.olean')}
    print(pkg,num,'modules from original ZIP; original Linux log matches except platform')
    rows=[item for p in ps for item in read(p,pkg)]
    idx=dict(rows);assert len(rows)==len(idx)
    audit(d,[p.stem for p in ps],idx,pkg)
    assert sum(v['kind']=='theorem' and v['group'].endswith('/new') for v in idx.values())==added
    for k,v in idx.items():
        if k in isolated:
            assert v['sha256']==isolated[k]['sha256'] and v['axioms']==isolated[k]['axioms']
        isolated[k]=v
# Independent clean union. Only the colliding module name and its import change.
d=out/'joint';d.mkdir()
env['LEAN_PATH']=str(d)
inputs={};joint={};manifest={}
for group in [*parts,'prior','lean']:
    for p in sorted(((src if group in parts else root)/group).glob('*.lean')):
        m=p.stem
        if group=='Minimum-Trust' and m in ['Team','Growth','Stop']:
            assert inputs[m].read_bytes()==p.read_bytes()
            continue
        if group=='Minimum-Trust' and m=='Cuts':m='AuthorityCuts'
        assert m not in inputs
        inputs[m]=p;dst=d/(m+'.lean');v=p.read_bytes()
        if group=='Minimum-Trust' and m=='Relay':
            assert v.startswith(b'import Cuts\n')
            v=v.replace(b'import Cuts\n',b'import AuthorityCuts\n',1)
        dst.write_bytes(v)
        manifest[m]=dict(file=str(p.relative_to(root)),raw=sha(p.read_bytes()),compiled=sha(v))
        for n,z in read(p,group):
            assert n not in joint,n
            joint[n]=z
built=[]
def visit(m):
    if m in built or m=='Std':return
    for i in re.findall(r'^import (\w+)',(d/(m+'.lean')).read_text(),re.M):visit(i)
    run(d,[lean,'-DmaxHeartbeats=2200000','-DwarningAsError=true','-o',m+'.olean',m+'.lean'],m+'.log')
    built.append(m)
for m in inputs:visit(m)
print('Strict integration',len(built),'modules; recorded source and scratch paths')
(logs/'modules.json').write_text(json.dumps({k:manifest[k] for k in built},indent=1)+'\n')
audit(d,built,joint,'Integrated')
for k,v in isolated.items():
    assert joint[k]['axioms']==v['axioms'] and joint[k]['sha256']==v['sha256'],k
print('All',len(isolated),'distinct submitted names agree in original and integrated axiom closures')
cases=[
 ('Joint.Protocol (fun x y : RCC17.Path => x=y) id Challenge.Clock.cal 1 1','Audit.causality.1'),
 ('¬Challenge.Clock.Online Challenge.Clock.cal 1 2','Audit.causality.2 1'),
 ('¬∃ p, Audit.split.Wins p','Audit.cutsNotEnough.2'),
 ('¬Audit.annual.whole.Holds (Audit.annual.step id) 1 9','Audit.scopeGap.2 9'),
 ('¬∃ p, Audit.either.robust [] p','Audit.zeroIsNotEmpty.2.1'),
 ('¬∃ x, ∀ i,Audit.menu i x','Audit.triple.2'),
 ('¬Twin.code Twin.Five.box 3 3 2','Twin.Five.exact.1'),
 ('Twin.code Twin.Five.box 3 3 3','Twin.Five.exact.2'),
 ('¬OneTag.joint SplitExample.regime 2 1 3 SplitExample.observation id','fun a => (by decide : ¬4≤3) ((SplitExample.exact 3).mp a)'),
 ('¬(Mutable.system Mutable.growing).affordable 1 0 List.length 999','Mutable.lateGap.2 999'),
 ('¬(Mutable.system Mutable.swap).affordable 1 0 List.length 1','fun a => (by decide : ¬2≤1) ((Mutable.alternating 1).mp a)'),
 ('¬(Mutable.system Mutable.bundled).affordable 1 0 List.length 0','Mutable.paysOnce.2'),
 ('¬Coupled.possible SplitExample.regime 2 1 3 SplitExample.observation id (fun _ => ⟨_,rfl⟩) true','fun h => (by decide : ¬4≤3) ((Coupled.four 3).mp h)'),
 ('Coupled.possible SplitExample.regime 2 1 4 SplitExample.observation id (fun _ => ⟨_,rfl⟩) true','(Coupled.four 4).mpr (Nat.le_refl _)'),
 ('SplitExample.fits 3 1 2','(SplitExample.trade 3 1 2).mpr (by decide)'),
 ('Coupled.noPaths.Wins Coupled.bypass','Coupled.underpriced.1')]
yes='import Trade\n'+''.join(f'theorem ok{i} : {x} := {v}\n' for i,(x,v) in enumerate(cases))
no='import Positive\n'+''.join(f'example : ¬({x}) := ok{i}\n' for i,(x,_) in enumerate(cases))
for name,s in [('Positive',yes),('Negative',no)]:
    for dst in (d,logs):(dst/(name+'.lean')).write_text(s)
run(d,[lean,'-DwarningAsError=true','-o','Positive.olean','Positive.lean'],'Positive.log')
t=sp.run([lean,'Negative.lean'],cwd=d,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
(logs/'Negative.log').write_text(t.stdout)
assert t.returncode and t.stdout.count('error:')==len(cases)==t.stdout.count('error: type mismatch')
for j in range(len(cases)):assert re.search(r'error: type mismatch\s+ok'+str(j)+r'\s+has type',t.stdout),j
print('PASS:',len(cases),'correct terms accepted, all inverted statements rejected by type')
print('PASS: package checks, clean union, named axiom audit and controls')

