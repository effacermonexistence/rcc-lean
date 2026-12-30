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
assert len(deps)==50
allnames={}
modules='Revelation Debt Execution CutsR Delay Balance Results'.split()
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
        m=re.match(r'^(?:noncomputable )?(theorem|def|structure|abbrev|inductive) (\S+)',line)
        if m:
            n='.'.join(ns+[m[2]])
            assert n not in allnames
            allnames[n]=dict(file=str(path.relative_to(base)),line=i,kind=m[1],sha256=sha(path))
    assert not ns
    log=run('-DwarningAsError=true','-DmaxHeartbeats=2600000','-o',name+'.olean',path.name)
    print('PASS',name,sha(path))
    (out/(name+'.log')).write_text(log)
print('Fresh build:',len(deps),'byte-identical dependency modules; 7 extension modules')
def put(n,s):
    (out/(n+'.lean')).write_text(s)
    (tmp/(n+'.lean')).write_text(s)
put('Closure','import Results\n'+''.join('#print axioms '+k+'\n' for k in allnames))
ax=run('Closure.lean');(out/'Closure.log').write_text(ax)
assert len(ax.splitlines())==len(allnames)
for (n,m),l in zip(allnames.items(),ax.splitlines()):
    assert l.startswith("'"+n+"' ")
    used=[] if l.endswith('does not depend on any axioms') else sorted(l.split('[')[-1][:-1].split(', '))
    assert set(used)<={'propext','Classical.choice','Quot.sound'}
    m['axioms']=used
extra=[k for k,v in allnames.items() if v['kind']=='theorem' and v['file'].startswith('lean/')]
print('New theorems',len(extra),'; total explicit names checked',len(allnames),'; nonstandard dependencies 0')
put('Results','import Results\n'+''.join('#check '+k+'\n' for k in extra))
(out/'Results.log').write_text(run('Results.lean'))
(out/'INDEX.json').write_text(json.dumps(allnames,indent=1)+'\n')
cases=[
('Drain.Rate.actual 3 true 3 0 Drain.Rate.dates','Drain.Rate.examples.1'),
('¬Drain.Rate.actual 3 true 2 100 Drain.Rate.dates','Drain.Rate.examples.2.1'),
('Drain.Rate.actual 3 false 6 0 Drain.Rate.dates','Drain.Rate.examples.2.2.1'),
('¬Drain.Rate.actual 3 false 5 0 Drain.Rate.dates','Drain.Rate.examples.2.2.2.1'),
('Drain.Rate.actual 3 false 3 3 Drain.Rate.dates','Drain.Rate.examples.2.2.2.2.1'),
('¬Drain.Rate.actual 3 false 3 2 Drain.Rate.dates','Drain.Rate.examples.2.2.2.2.2'),
('¬Drain.Rate.actual 2 true 10000 10000 Drain.Rate.dates','Drain.Rate.unstable _ _'),
('(Drain.sensor true).wins (Drain.unseen 2) 2','Drain.twoTicks'),
('¬(Drain.sensor true).wins (Drain.unseen 1) 1','Drain.short'),
('¬(Drain.sensor false).wins (Drain.unseen 500) 500','Drain.bad _'),
('Residual.front.g.Holds Residual.front.e 1 0','Drain.Queue.noBoundInGeneral.2'),
('¬(Residual.fine (fun _ => True)).g.Holds (Residual.fine (fun _ => True)).e 99 0','Drain.Queue.noBoundInGeneral.1 _ _'),
('¬Drain.Queue.fits [0,1,2] (fun w => ∃ i,i∈([0,1,2] : List Nat) ∧ Drain.Queue.single i=w) 2','(Drain.Queue.tight (L:=[0,1,2]) (by decide) (by decide)).1')]
cases += [
('Drain.Code.relay ([0,1,2,3,4,5,6,7] : List Nat) 3 1 2 9','(Drain.Code.optimal (by decide) (by decide) _ _ _ _ (by decide)).mpr (by decide)'),
('¬Drain.Code.relay ([0,1,2,3,4,5,6,7] : List Nat) 3 1 2 8','fun u => (by decide : ¬Drain.Code.duration 4 3 1≤8) ((Drain.Code.optimal (by decide) (by decide) _ _ _ 2 (by decide)).mp u)')]
cases += [
('Reveal.Delay.achievable 8 2 3 1 5 6','Reveal.Delay.exampleLate.1'),
('¬Reveal.Delay.achievable 8 2 3 1 5 5','Reveal.Delay.exampleLate.2'),
('Reveal.Delay.achievable 8 8 3 1 5 2','Reveal.Delay.lateEight.1'),
('¬Reveal.Delay.achievable 8 8 3 1 5 1','Reveal.Delay.lateEight.2'),
('∃ p,(Reveal.Delay.progressive 1).protects (fun _ => 3) 1 p','Reveal.Delay.spread.1'),
('¬∃ p,(Reveal.Delay.progressive 0).protects (fun _ => 3) 1 p','Reveal.Delay.spread.2')]
put('Witness','import Results\n'+''.join(f'theorem k{i} : {v} := {term}\n' for i,(v,term) in enumerate(cases)))
run('-DwarningAsError=true','-o','Witness.olean','Witness.lean')
put('Reject','import Witness\n'+''.join(f'example : ¬({v}) := k{i}\n' for i,(v,_) in enumerate(cases)))
r=sp.run([exe,'Reject.lean'],cwd=tmp,env=env,text=True,capture_output=True)
(out/'Reject.log').write_text(r.stdout+r.stderr)
assert r.returncode and r.stdout.count('error:')==len(cases)
for i in range(len(cases)):assert re.search(r'error: type mismatch\s+k'+str(i)+r'\s+has type',r.stdout)
print('PASS: genuine terms accepted, all 21 invalid type substitutions rejected.')





