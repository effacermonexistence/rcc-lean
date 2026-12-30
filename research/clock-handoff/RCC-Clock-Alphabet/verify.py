"""Fresh offline check, Python 3.10+, actual Lean 4.19.0 binary on PATH."""
import json,sys,re,hashlib,shutil,subprocess as sp,os
from pathlib import Path
assert __debug__
base=Path(__file__).resolve().parent
tmp=Path(sys.argv[1]).resolve();tmp.mkdir()
out=tmp/'logs';out.mkdir()
exe=Path(shutil.which('lean')).resolve()
env={'HOME':str(tmp),'TMPDIR':str(tmp),'LANG':'en_US.UTF-8','LEAN_PATH':str(tmp),'PATH':str(exe.parent)+':/usr/bin:/bin'}
def run(*args):
    q=sp.run([exe,*args],cwd=tmp,env=env,capture_output=True,text=True)
    txt=q.stdout+q.stderr
    if q.returncode or 'sorryAx' in txt or 'error:' in txt:raise RuntimeError(txt[-1700:])
    return txt
ver=run('--version')
assert 'version 4.19.0,' in ver
print(ver.strip())
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
deps=json.loads((base/'evidence/inputs.json').read_text())
assert len(deps)==109
allnames={}
modules='Collision Ternary BinaryEdge'.split()
assert not set(modules).intersection(deps)
assert {x.stem for x in (base/'lean').glob('*.lean')}==set(modules)
assert {x.stem for x in (base/'base').glob('*.lean')}==set(deps)
for name in list(deps)+modules:
    path=(base/'base' if name in deps else base/'lean')/(name+'.lean')
    if name in deps:assert sha(path)==deps[name]['sha256']
    shutil.copyfile(path,tmp/path.name)
    text=path.read_text()
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|run_cmd|implemented_by|extern|opaque|partial)\b',re.sub(r'/-.*?-/|--[^\n]*','',text,flags=re.S))
    ns=[]
    for i,line in enumerate(text.splitlines(),1):
        if line.startswith('namespace '):ns.append(line.split()[1])
        if line.startswith('end '):assert ns.pop()==line.split()[1]
        m=re.match(r'^(?:noncomputable )?(theorem|lemma|def|structure|abbrev|inductive) (\S+)',line)
        if m:
            n='.'.join(ns+[m[2]])
            assert n not in allnames
            allnames[n]=dict(file=str(path.relative_to(base)),line=i,kind=m[1],sha256=sha(path))
    assert not ns
    log=run('-DwarningAsError=true','-DmaxHeartbeats=3500000','-o',name+'.olean',path.name)
    print('PASS',name,sha(path))
    (out/(name+'.log')).write_text(log)
print('Fresh build:',len(deps),'byte-identical dependency modules; 3 extension modules')
def put(n,s):
    assert n not in deps and n not in modules and not (tmp/(n+'.lean')).exists()
    (out/(n+'.lean')).write_text(s)
    (tmp/(n+'.lean')).write_text(s)
put('Closure','import BinaryEdge\n'+''.join('#print axioms '+k+'\n' for k in allnames))
ax=run('Closure.lean');(out/'Closure.log').write_text(ax)
assert len(ax.splitlines())==len(allnames)
for (n,m),l in zip(allnames.items(),ax.splitlines()):
    assert l.startswith("'"+n+"' ")
    used=[] if l.endswith('does not depend on any axioms') else sorted(l.split('[')[-1][:-1].split(', '))
    assert set(used)<={'propext','Classical.choice','Quot.sound'}
    m['axioms']=used
extra=[k for k,v in allnames.items() if v['kind']=='theorem' and v['file'].startswith('lean/')]
print('New theorems',len(extra),'; total explicit names checked',len(allnames),'; nonstandard dependencies 0')
put('CheckedStatements','import BinaryEdge\n'+''.join('#check '+k+'\n' for k in extra))
(out/'CheckedStatements.log').write_text(run('CheckedStatements.lean'))
(out/'INDEX.json').write_text(json.dumps(allnames,indent=1)+'\n')
cases=[
('Window.Binary.hard (Window.Ternary.sensor 5) 5 (Window.Schedule.targets 5)','Window.Binary.three 5 (by decide)'),
('¬ Window.Binary.few (Window.Ternary.sensor 5)','Window.Binary.needsThree _ 5 (by decide) _ (Window.Binary.three 5 (by decide))'),
('Window.Common.suite (Window.Ternary.sensor 5) (Window.ref 6 0) [2,1,2] (Window.Schedule.targets 5)','Window.Ternary.five.1'),
('¬ Window.Common.suite (Window.Ternary.sensor 5) (Window.Reset.pool 5) [2,1,2] (Window.Schedule.targets 5)','Window.Ternary.five.2.1'),
('Window.Common.suite (Window.Ternary.sensor 5) (Window.Reset.pool 5) [5] (Window.Schedule.targets 5)','Window.Ternary.five.2.2'),
('Window.Cross.exactOn (by decide : 0<5) (Window.Cross.monitor 5)','Window.Cross.upper (by decide : 0<5)'),
('Window.Residue.accurate (Window.Coupled.read 5) (Window.Coupled.old 5) 36 0 (Window.Residue.machine (Window.Coupled.read 5) (Window.Coupled.old 5) 36 0)','Window.Residue.enough _ _ _ _'),
('Window.Common.suite (Window.Coupled.read 5) (Window.ref 6 0) [2,1,2] (Window.Schedule.targets 5)','Window.Coupled.five.1'),
('¬ Window.Common.suite (Window.Coupled.read 5) (Window.Coupled.old 5) [2,1,2] (Window.Schedule.targets 5)','Window.Coupled.five.2.1'),
('Window.Common.suite (Window.Coupled.read 5) (Window.Coupled.old 5) [5] (Window.Schedule.targets 5)','Window.Coupled.five.2.2'),
('Window.Common.standard [2,1,2] (Window.Common.fixed 5)','(Window.Common.totalLaw 5 2 [1,2]).mpr (by decide)'),
('¬ Window.Common.standard [2,1,2] (Window.Common.anchored 5)','fun h => by have := (Window.Common.anchoredPeak 5 2 [1,2]).mp h; simp at this'),
('Window.Common.standard [5] (Window.Common.anchored 5)','(Window.Common.anchoredPeak 5 5 []).mpr ⟨5,List.mem_cons_self,Nat.le_refl _⟩'),
('Window.Schedule.allSingle (fun _ => 1)','Window.Schedule.separation.1'),
('¬ Window.Schedule.allPools (fun _ => 1)','Window.Schedule.separation.2'),
('Window.Schedule.uniform 5 [2,1,2]','(Window.Schedule.total 5 2 [1,2]).mpr (by decide)'),
('¬ Window.Schedule.pointwise 5 3 [2,1,2]','fun h => by have := (Window.Schedule.peak 5 3 [2,1,2]).mp h; simp at this; omega'),
('Window.inherits Meter.Clock.lastBit (Window.Cap.extremal 101 100) 101 0 98','Classical.byContradiction (fun a => (by decide : ¬ Window.Cap.bound 101 100 ≤ 98) ((Window.Cap.lower _ _ _).mp a))'),
('¬ Window.inherits Meter.Clock.lastBit (Window.Cap.extremal 101 100) 101 0 99','(Window.Cap.lower _ _ _).mpr (by decide)'),
('Window.inherits Meter.Clock.lastBit (Window.Cap.extremal 101 101) 101 0 99','Classical.byContradiction (fun a => (by decide : ¬ Window.Cap.bound 101 101 ≤ 99) ((Window.Cap.lower _ _ _).mp a))'),
('¬ Window.inherits Meter.Clock.lastBit (Window.Cap.extremal 101 101) 101 0 100','(Window.Cap.lower _ _ _).mpr (by decide)'),
('Window.inherits Meter.Clock.lastBit (Window.Reset.pool 100) 102 0 99','(Window.Reset.noPooling 100).1 99 (by decide)'),
('¬ Window.inherits Meter.Clock.lastBit (Window.Reset.pool 100) 102 0 100','(Window.Reset.noPooling 100).2'),
('Window.Portfolio.can Meter.Clock.lastBit 5 0 [1,2,0] (Window.ref 6 0) ↔ Window.Portfolio.can Meter.Clock.lastBit 5 0 [3] (Window.ref 6 0)','Window.Portfolio.coalesce _ _ _ (by decide : 0<5) _ 1 [2,0]'),
('Window.Fan.suite 100 4 25','Window.Fan.concrete.1'),
('¬Window.Fan.suite 100 4 24','Window.Fan.concrete.2.1'),
('Window.Fan.suite 100 1 100','Window.Fan.concrete.2.2.1'),
('¬Window.Fan.suite 100 1 99','Window.Fan.concrete.2.2.2.1'),
('Window.Fan.suite 100 100 1','Window.Fan.concrete.2.2.2.2'),
('Window.Fan.passes 100 (Window.Fan.detector 100 (fun _ => True)) .beginAt','(Window.Fan.one (by decide : 0<100)).1')]
put('Witness','import BinaryEdge\n'+''.join(f'theorem k{i} : {v} := {term}\n' for i,(v,term) in enumerate(cases)))
run('-DwarningAsError=true','-o','Witness.olean','Witness.lean')
put('Reject','import Witness\n'+''.join(f'example : ¬({v}) := k{i}\n' for i,(v,_) in enumerate(cases)))
r=sp.run([exe,'Reject.lean'],cwd=tmp,env=env,text=True,capture_output=True)
(out/'Reject.log').write_text(r.stdout+r.stderr)
assert r.returncode and r.stdout.count('error:')==len(cases)
for i in range(len(cases)):assert re.search(r'error: type mismatch\s+k'+str(i)+r'\s+has type',r.stdout)
print('PASS: genuine terms accepted, all 30 invalid type substitutions rejected.')
for name in list(deps)+modules:
    path=(base/'base' if name in deps else base/'lean')/(name+'.lean')
    assert sha(path)==sha(tmp/path.name)
print('PASS: all 112 compiler inputs still match the packaged source files.')

