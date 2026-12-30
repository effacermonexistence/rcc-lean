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
assert len(deps)==77
allnames={}
modules='Meter ResidualPool Characteristic ClockWord Borders DepthGap AdaptiveMeter Witnesses'.split()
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
print('Fresh build:',len(deps),'byte-identical dependency modules; 8 extension modules')
def put(n,s):
    (out/(n+'.lean')).write_text(s)
    (tmp/(n+'.lean')).write_text(s)
put('Closure','import Witnesses\n'+''.join('#print axioms '+k+'\n' for k in allnames))
ax=run('Closure.lean');(out/'Closure.log').write_text(ax)
assert len(ax.splitlines())==len(allnames)
for (n,m),l in zip(allnames.items(),ax.splitlines()):
    assert l.startswith("'"+n+"' ")
    used=[] if l.endswith('does not depend on any axioms') else sorted(l.split('[')[-1][:-1].split(', '))
    assert set(used)<={'propext','Classical.choice','Quot.sound'}
    m['axioms']=used
extra=[k for k,v in allnames.items() if v['kind']=='theorem' and v['file'].startswith('lean/')]
print('New theorems',len(extra),'; total explicit names checked',len(allnames),'; nonstandard dependencies 0')
put('Results','import Witnesses\n'+''.join('#check '+k+'\n' for k in extra))
(out/'Results.log').write_text(run('Results.lean'))
(out/'INDEX.json').write_text(json.dumps(allnames,indent=1)+'\n')
cases=[
 ('Meter.refines (Meter.Clock.eye Meter.Clock.opaqueClock) Meter.Cases.before Meter.Cases.after','Meter.Cases.old'),
 ('¬Meter.refines (Meter.Clock.eye Meter.Clock.lastBit) Meter.Cases.before Meter.Cases.after','Meter.Cases.fails'),
 ('Meter.Clock.implies Meter.Clock.lastBit id','Meter.Clock.oneBit.1'),
 ('Meter.Clock.implies id Meter.Clock.lastBit','Meter.Clock.oneBit.2'),
 ('Meter.Clock.lastBit 2=Meter.Clock.lastBit 4','Meter.Cases.initial'),
 ('¬∃ r : Bool → Nat,∀ t,0<t → r (Meter.Clock.lastBit t)=t','Meter.Cases.notRecoverable'),
 ('Meter.Depth.separates (Meter.Clock.eye id) 100 1','Meter.Cases.gap.1'),
 ('Meter.Depth.separates (Meter.Clock.eye Meter.Clock.lastBit) 100 100','Meter.Cases.gap.2.1'),
 ('¬Meter.Depth.separates (Meter.Clock.eye Meter.Clock.lastBit) 100 99','Meter.Cases.gap.2.2'),
 ('Meter.Clock.implies Meter.Clock.lastBit Meter.Cases.other','Meter.Cases.strict.1'),
 ('Meter.Clock.implies Meter.Cases.other Meter.Clock.lastBit','Meter.Cases.strict.2.1')]
put('Witness','import Witnesses\n'+''.join(f'theorem k{i} : {v} := {term}\n' for i,(v,term) in enumerate(cases)))
run('-DwarningAsError=true','-o','Witness.olean','Witness.lean')
put('Reject','import Witness\n'+''.join(f'example : ¬({v}) := k{i}\n' for i,(v,_) in enumerate(cases)))
r=sp.run([exe,'Reject.lean'],cwd=tmp,env=env,text=True,capture_output=True)
(out/'Reject.log').write_text(r.stdout+r.stderr)
assert r.returncode and r.stdout.count('error:')==len(cases)
for i in range(len(cases)):assert re.search(r'error: type mismatch\s+k'+str(i)+r'\s+has type',r.stdout)
print('PASS: genuine terms accepted, all 11 invalid type substitutions rejected.')





