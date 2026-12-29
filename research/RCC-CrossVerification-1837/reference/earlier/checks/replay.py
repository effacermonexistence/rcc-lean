"""Private audit runner. One argument: path to an unmodified v1.8.0 checkout. Stdout only."""
from pathlib import Path
import os,re,json,sys,tempfile,hashlib,subprocess as sp,shutil
if not __debug__:raise SystemExit("assertions required")
a=Path(__file__).resolve().parents[1]
r=Path(sys.argv[1]).resolve()
if (r/'.git').exists():assert sp.check_output(['git','rev-parse','HEAD'],cwd=r).decode().strip()=='573500af82302f4cf9cb842994eca4438d4d2f4d'
def py(s,*args):return sp.check_output([sys.executable,'-B',str(a/'checks'/(s+'.py')),*map(str,args)],text=True)
lean=shutil.which('lean')
ver=sp.check_output([lean,'--version'],text=True).strip()
assert 'version 4.19.0,' in ver
print(ver,sys.version.split()[0],flush=True)
print(py('pins',r))
controls=[
('Challenge.Clock.Online Challenge.Clock.cal 1 2','Challenge.Clock.placementFails 1'),
('Challenge.Clock.Lagged id (fun _ => 2) 1 2','Challenge.Clock.lagTwo _ 1 (by decide)'),
('RCC18.Causal.Now Challenge.Frontier.shifted','Challenge.Frontier.earlierWorse.2.2.2'),
('∃ N, Challenge.Frontier.Service id id 1 1 N ∧ RCC18.Resource.Sustains N 1 1','Challenge.Frontier.invalidTransfer.2'),
('Challenge.Game.early (fun _ => false)','Challenge.Game.late.2'),
('∀ x y : Challenge.Game.bits, x.1=y.1 → Challenge.Game.parity x=Challenge.Game.parity y','Challenge.Game.pooling.1'),
('Challenge.Serial.Wins Challenge.Serial.sample 1 4','fun h => (by decide : ¬9*1 ≤ 2*4) ((Challenge.Serial.exampleRate 1 4).mp h)'),
('∀ t, Challenge.Serial.accelerated t ≤ 5*t + 100','Challenge.Serial.noLinearWork 100 5'),
('Challenge.Limits.closedGoals (fun _ : Bool => ()) (fun _ => id)','Challenge.Limits.changeTarget.1'),
('∃ p : Nat, 2 ≤ p ∧ p ≤ 1','by rintro ⟨p,a,b⟩; omega'),
]
with tempfile.TemporaryDirectory(prefix='rcc-local-audit-') as tmp:
    build=Path(tmp)/'compiled'
    imports=json.loads(py('upstream',r,build))
    assert imports==json.loads((a/'evidence/imports.json').read_text())
    print('Inherited stock modules rebuilt:',len(imports),flush=True)
    def compile(m,ok=True):
        cmd=[lean,'-DwarningAsError=true','-DmaxHeartbeats=440000']
        if ok:cmd.extend(['-o',m+'.olean'])
        res=sp.run(cmd+[m+'.lean'],env=dict(os.environ,LEAN_PATH=str(build)),cwd=build,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
        if (res.returncode==0)!=ok:raise RuntimeError(res.stdout)
        return res.stdout
    files='Causality Cuts Block Selector Decode Frontier Evolving Limits Preview Serial Incidence'.split()
    assert set(files)==set(f.stem for f in (a/'lean').glob('*.lean'))
    names=[]
    for m in files:
        source=(a/'lean'/(m+'.lean')).read_text()
        bare=re.sub(r'/-.*?-/|--[^\n]*','',source,flags=re.S)
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_cmd|run_tac|implemented_by|extern|opaque|partial)\b',bare)
        ns,=re.findall(r'^namespace (\S+)',source,re.M)
        ids=[ns+'.'+n for n in re.findall(r'^theorem (\w+)',source,re.M)]
        assert ids==re.findall(r'^#print axioms (\S+)',source,re.M)
        names.extend(ids)
        (build/(m+'.lean')).write_text(source)
        out=compile(m)
        print(m,hashlib.sha256(source.encode()).hexdigest(),len(ids),flush=True)
    assert len(set(names))==len(names)
    ops=['Challenge.Selector.incoming','Challenge.Selector.wire','Challenge.Decode.limit','Challenge.Decode.decode']
    base=''.join('import '+m+'\n' for m in files)
    report=base+''.join('#print axioms '+n+'\n' for n in names+ops)
    (build/'JointCheck.lean').write_text(report)
    ax=compile('JointCheck')
    print(ax)
    empty=0
    for n in names+ops:
        line,=[t for t in ax.splitlines() if t.startswith("'"+n+"' ")]
        if line.endswith('does not depend on any axioms'):
            empty+=int(n in names);continue
        assert 'depends on axioms: [' in line and line.endswith(']')
        deps=set(line.split('[')[-1][:-1].split(', '))
        assert deps<={'propext','Classical.choice','Quot.sound'}
        if n in ops:assert 'Classical.choice' not in deps
    print('Joint public-theorem audit:',len(names),'empty:',empty,'nonstandard: 0')
    # Each accepted witness has an explicit type and is deliberately assigned its opposite.
    yes=base+''.join(f'theorem control{i} : ¬ ({p}) := {u}\n' for i,(p,u) in enumerate(controls))
    (build/'Yes.lean').write_text(yes)
    compile('Yes')
    wrong='import Yes\n'+base+''.join(f'example : {p} := control{i}\n' for i,(p,u) in enumerate(controls))
    (build/'No.lean').write_text(wrong)
    err=compile('No',False)
    print(err)
    assert err.count('error:')==len(controls) and err.count('error: type mismatch')==len(controls)
    for i in range(len(controls)):
        assert re.search(r'error: type mismatch\s+control'+str(i)+r'\s+has type',err)
    print('Rejections as intended:',len(controls),flush=True)
for s in ['online','second','selector','serial','shift']:
    print('Checking',s,flush=True)
    print(py(s,*([r] if s=='shift' else [])),flush=True)
print('PASS: audit extensions; historical 4.37.1 hashes only')
