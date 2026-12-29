"""Fresh Lean 4.19.0 replay. Python 3.10+ (3.12 used here); no external packages."""
from pathlib import Path
import json,os,sys,re,shutil,hashlib,zipfile,subprocess as sp
assert __debug__ and sys.version_info>=(3,10)
root=Path(__file__).resolve().parents[1]
out=Path(sys.argv[1]).resolve();out.mkdir()
logs=out/'logs';logs.mkdir()
work=out/'modules';work.mkdir()
old=out/'replay';old.mkdir()
lean=Path(shutil.which('lean')).resolve()
ver=sp.check_output([str(lean),'--version'],text=True).strip()
assert 'version 4.19.0,' in ver
print(ver,sys.version.split()[0])
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
src=root/'original'
sp.run([sys.executable,'-B',str(root/'checks/pin.py')],check=True)
for r in (root/'reference/SHA256SUMS').read_text().splitlines():
    h,f=r.split(maxsplit=1);assert h==sha(root/'reference'/f)
env=dict(PATH=str(Path(sys.executable).parent)+':'+str(lean.parent)+':'+os.environ['PATH'],
         HOME=str(out),TMPDIR=str(out),PYTHONDONTWRITEBYTECODE='1',LANG='en_US.UTF-8')
def run(cmd,cwd,name):
    r=sp.run(cmd,cwd=cwd,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    (logs/name).write_text(r.stdout)
    if r.returncode or re.search('sorryAx|error:',r.stdout):raise RuntimeError(name+' '+r.stdout[-1600:])
    return r.stdout
with zipfile.ZipFile(src/'RCC-Safety-Design-Lean.zip') as z:z.extractall(old)
q=run(['bash','run.sh'],old,'original.log')
assert q.splitlines()[1:]==(src/'verification.log').read_text().splitlines()[1:]
print('Original replay equals archived Linux log after platform header.')
env['LEAN_PATH']=str(work)
groups={'original':'Team Growth Stop Control Boundary Delay Threshold Channels Lifetime Bridge Shared Capability Calibration Transfer Frontier PlantOrder Cone Assurance Link Limit Projection Lease Design Audit',
        'reference':'Causal Gate Examples Coalition Succession Fusion Mixed',
        'lean':'JointTrust SeparationCost Panel Correlation Drain Front Omissions Challenge Packing Regimes Optimal Adaptive HumanDecision Connections TransferProof BoundaryCases'}
def inspect(p):
    s=p.read_text()
    clean=re.sub(r'/-.*?-/|--[^\n]*','',s,flags=re.S)
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_cmd|run_tac|implemented_by|extern|opaque|partial)\b',clean),p
    ns=[]
    for i,l in enumerate(s.splitlines(),1):
        if l.startswith('namespace '):ns.append(l.split()[1])
        if l.startswith('end '):assert ns.pop()==l.split()[1]
        m=re.match(r'^(?:noncomputable )?(theorem|lemma|def|structure|inductive|abbrev) (\S+)',l)
        if m:yield '.'.join(ns+[m[2]]),dict(file=str(p.relative_to(root)),line=i,kind=m[1],sha256=sha(p))
    assert not ns
def compile(name):
    run([lean,'-DwarningAsError=true','-DmaxHeartbeats=1800000','-o',name+'.olean',name+'.lean'],work,name+'.log')
index={};modules={};allmods=[]
for group,names in groups.items():
    assert {p.stem for p in (root/group).glob('*.lean')}==set(names.split())
    for name in names.split():
        p=root/group/(name+'.lean')
        assert not (work/p.name).exists()
        shutil.copyfile(p,work/p.name)
        compile(name)
        modules[name]=sha(p)
        allmods.append(name)
        for key,v in inspect(p):
            assert key not in index,key
            index[key]=v
    print(group,len(names.split()),'compiled')
prefix=''.join('import '+k+'\n' for k in allmods)
def generate(n,s):
    (logs/(n+'.lean')).write_text(s);(work/(n+'.lean')).write_text(s)
generate('Everything',prefix+''.join('#print axioms '+n+'\n' for n in index))
compile('Everything')
lines=(logs/'Everything.log').read_text().splitlines()
for n,v in index.items():
    x,=[l for l in lines if l.startswith("'"+n+"' ")]
    ax=[] if x.endswith('does not depend on any axioms') else sorted(x.split('[')[-1][:-1].split(', '))
    assert set(ax)<={'Classical.choice','Quot.sound','propext'},(n,ax)
    v['axioms']=ax
for group in groups:
    allitems=[k for k,v in index.items() if v['file'].startswith(group+'/')]
    thm=[k for k in allitems if index[k]['kind']=='theorem']
    if group=='original':
        assert len(thm)==131 and set(thm)=={s.split()[-1] for s in (src/'Audit.lean').read_text().splitlines() if s.startswith('#print axioms ')}
    print(group,len(allitems),'explicit names;',len(thm),'theorems;',sum(not index[n]['axioms'] for n in thm),'theorems without axioms')
generate('Statements',prefix+''.join('#check '+n+'\n' for n in index))
compile('Statements')
(logs/'INDEX.json').write_text(json.dumps(index,indent=2,ensure_ascii=False)+'\n')
(logs/'modules.json').write_text(json.dumps(modules,indent=2)+'\n')
controls=[
 ('Trust.Omissions.goal.Holds Trust.Omissions.flow 1 0','Trust.Omissions.tight 0'),
 ('∃ G, (Trust.Panel.captured.relay G).possible Trust.Panel.count.goal 2 0','Trust.Panel.lost 2 0'),
 ('Challenge.casualty.goal.Holds Trust.Panel.Stream.ideal 1 0','Challenge.irreversible.2'),
 ('Challenge.leak.goal.Holds Trust.Panel.Stream.ideal 1 100','Challenge.noReset 100'),
 ('Challenge.late.goal.Holds Trust.Panel.Stream.ideal 100 0','Challenge.notWall 100 0'),
 ('(Trust.Omissions.fabric false).possible Trust.Omissions.goal 8 0','Trust.Omissions.allMayMiss 8 0'),
 ('Intent.workable (Intent.signal 3) (Intent.timing 2 4)','fun x => (by decide : ¬3+2≤4) ((Intent.detect 3 2 4).mp x)'),
 ('Trust.Regime.device Trust.Panel.count 1 0 1 2 1 2 1 1 Trust.Regime.left Trust.Regime.right','Trust.Regime.switchingGap.2.1'),
 ('(Challenge.fixed 4 4 0).feasible 3 1 1 12 26 3 3 1','Challenge.worked.2.1'),
 ('((∀ a, Asymmetry.read 0 (Asymmetry.r a)=false) ∧ ∀ b,Asymmetry.read 0 (Asymmetry.s b)=true)','Asymmetry.noDecoder 0 0 (fun a _ => a)'),
 ('(Changing.profile WhileChanging.increase WhileChanging.increase 0 (WhileChanging.fast false)).ok 10 100','WhileChanging.tandem.2 10 100'),
 ('∃ d : Bool → Bool, ∀ b r, Trust.Panel.three.can b r → d (r 0)=b','Trust.Panel.blind 0')]
generate('Positive','import BoundaryCases\n'+''.join(f'theorem correct{i} : ¬({p}) := {t}\n' for i,(p,t) in enumerate(controls)))
compile('Positive')
generate('Negative','import Positive\n'+''.join(f'example : {p} := correct{i}\n' for i,(p,_) in enumerate(controls)))
neg=sp.run([lean,'Negative.lean'],cwd=work,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
(logs/'Negative.log').write_text(neg.stdout)
assert neg.returncode and neg.stdout.count('error:')==len(controls)==neg.stdout.count('error: type mismatch')
for i in range(len(controls)):assert re.search(r'error: type mismatch\s+correct'+str(i)+r'\s+has type',neg.stdout)
print('Matched positive terms passed and inverted claims rejected:',len(controls))
print('PASS: all modules, original replication, named axiom closures, paired controls')

