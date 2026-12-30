"""Fresh offline check, Python 3.10+, actual Lean 4.19.0 binary on PATH."""
import json,sys,re,hashlib,shutil,subprocess as sp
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
deps=json.loads((base/'evidence/inputs.json').read_text())['modules']
assert len(deps)==50
modules=['Cover']
assert {x.stem for x in (base/'lean').glob('*.lean')}==set(modules)
assert {x.stem for x in (base/'base').glob('*.lean')}==set(deps)
allnames={}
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
print('Fresh build:',len(deps),'byte-identical parent modules; 1 extension module')
def put(n,s):
    (out/(n+'.lean')).write_text(s)
    (tmp/(n+'.lean')).write_text(s)
put('Closure','import Cover\n'+''.join('#print axioms '+k+'\n' for k in allnames))
ax=run('Closure.lean');(out/'Closure.log').write_text(ax)
assert len(ax.splitlines())==len(allnames)
for (n,m),l in zip(allnames.items(),ax.splitlines()):
    assert l.startswith("'"+n+"' ")
    used=[] if l.endswith('does not depend on any axioms') else sorted(l.split('[')[-1][:-1].split(', '))
    assert set(used)<={'propext','Classical.choice','Quot.sound'}
    m['axioms']=used
extra=[k for k,v in allnames.items() if v['kind']=='theorem' and v['file'].startswith('lean/')]
print('New theorems',len(extra),'; total explicit names checked',len(allnames),'; nonstandard dependencies 0')
put('Results','import Cover\n'+''.join('#check '+k+'\n' for k in extra))
(out/'Results.log').write_text(run('Results.lean'))
(out/'INDEX.json').write_text(json.dumps(allnames,indent=1)+'\n')
E='Drain.Cover.eight'
R=lambda t,k,D:f'Drain.Cover.relay {E} (Drain.Cover.upto {E} {t}) 3 1 {k} {D}'
cases=[
(R(1,2,9),'(Drain.Cover.eightOne.2 9).mpr (by decide)'),
('¬'+R(1,2,8),'fun r => (by decide : ¬9≤8) ((Drain.Cover.eightOne.2 8).mp r)'),
(R(2,2,17),'(Drain.Cover.eightTwo.2.1 17).mpr (by decide)'),
('¬'+R(2,2,16),'fun r => (by decide : ¬17≤16) ((Drain.Cover.eightTwo.2.1 16).mp r)'),
(R(2,3,13),'(Drain.Cover.eightTwo.2.2.1 13).mpr (by decide)'),
('¬'+R(2,3,12),'fun r => (by decide : ¬13≤12) ((Drain.Cover.eightTwo.2.2.1 12).mp r)'),
(R(2,4,11),'Drain.Cover.eightTwo.2.2.2.1'),
(R(2,6,9),'Drain.Cover.eightTwo.2.2.2.2'),
('¬'+R(3,3,16),f'fun r => (by decide : ¬Drain.Code.duration {E}.length 3 1≤16) ((Drain.Cover.whole (by decide) (by decide) (by decide : 0<3) (by decide : 3≤3) 3 1 16).mp r)'),
(R(3,4,13),f'(Drain.Cover.next (by decide) (by decide) (by decide : 0<3) 3 1 13).mpr (by decide)'),
('¬'+R(3,4,12),f'fun r => (by decide : ¬Drain.Code.duration ({E}.length-{E}.length/(3+1)) 3 1≤12) ((Drain.Cover.next (by decide) (by decide) (by decide : 0<3) 3 1 12).mp r)'),
(f'Drain.Code.relay {E} 3 1 2 9','(Drain.Cover.single (by decide) 3 1 2 9).mp ((Drain.Cover.eightOne.2 9).mpr (by decide))')]
put('Witness','import Cover\n'+''.join(f'theorem k{i} : {v} := {term}\n' for i,(v,term) in enumerate(cases)))
run('-DwarningAsError=true','-o','Witness.olean','Witness.lean')
put('Reject','import Witness\n'+''.join(f'example : ¬({v}) := k{i}\n' for i,(v,_) in enumerate(cases)))
r=sp.run([exe,'Reject.lean'],cwd=tmp,env=env,text=True,capture_output=True)
(out/'Reject.log').write_text(r.stdout+r.stderr)
assert r.returncode and r.stdout.count('error:')==len(cases)
for i in range(len(cases)):assert re.search(r'error: type mismatch\s+k'+str(i)+r'\s+has type',r.stdout)
print(f'PASS: genuine terms accepted, all {len(cases)} invalid type substitutions rejected.')
