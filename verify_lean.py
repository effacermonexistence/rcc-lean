"""Lean reference game solver, original statements, and exact reductions.
Run with python3 -Bu verify_lean.py NEW_EMPTY_PATH and actual Lean 4.19.0 on PATH."""
import sys,os,subprocess as sp,shutil,re,hashlib,json
from pathlib import Path
assert __debug__
root=Path(__file__).resolve().parent
d=Path(sys.argv[1]).resolve();d.mkdir()
out=d/'logs';out.mkdir()
lean=Path(shutil.which('lean')).resolve()
env=dict(HOME=str(d),PATH=str(lean.parent)+':/usr/bin:/bin',TMPDIR=str(d),LEAN_PATH=str(d),LANG='en_US.UTF-8')
def run(args,name,neg=False):
    r=sp.run([lean,*args],cwd=d,env=env,text=True,capture_output=True)
    s=r.stdout+r.stderr
    (out/name).write_text(s)
    if bool(r.returncode)!=neg or re.search('sorryAx|warning:',s):raise RuntimeError(s[-950:])
    return s
v=run(['--version'],'version.log')
assert '4.19.0,' in v
print(v.strip())
idx={}
for p in ('lab/theory/Gap lab/theory/Info proof/Eliminate proof/Finite proof/Algorithm proof/Minimum proof/Partition proof/Execute independent/StaticReduction independent/StopReduction').split():
    f=root/(p+'.lean');shutil.copyfile(f,d/f.name)
    s=f.read_text()
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_cmd|run_tac|implemented_by|extern|opaque|partial)\b',re.sub(r'/-.*?-/|--[^\n]*','',s,flags=re.S)),p
    ns=[]
    for i,line in enumerate(s.splitlines(),1):
        if line.startswith('namespace '):ns.append(line.split()[1])
        if line.startswith('end '):assert ns.pop()==line.split()[1]
        m=re.match(r'^(?:noncomputable )?(theorem|def|lemma|structure|abbrev|inductive) (\S+)',line)
        if not m:continue
        n='.'.join(ns+[m[2]])
        assert n not in idx,n
        idx[n]=dict(file=p+'.lean',line=i,kind=m[1],sha256=hashlib.sha256(f.read_bytes()).hexdigest())
    assert not ns
    log=run(['-DwarningAsError=true','-DmaxHeartbeats=3200000','-o',f.stem+'.olean',f.name],f.stem+'.log')
    if f.stem=='Execute':assert log.strip().splitlines()==['some 2','none','some 1']
    print('PASS',p)
head='import Partition\nimport Execute\nimport StaticReduction\nimport StopReduction\n'
def put(f,s):
    (d/f).write_text(s);(out/f).write_text(s)
for kind in ['Closure','Types']:
    command='#print axioms ' if kind=='Closure' else '#check '
    put(kind+'.lean',head+''.join(command+n+'\n' for n in idx))
    log=run([kind+'.lean'],kind+'.log')
    if kind=='Closure':
        assert len(log.splitlines())==len(idx)
        for (n,r),line in zip(idx.items(),log.splitlines()):
            assert line.startswith("'"+n+"' "),line
            a=[] if line.endswith('does not depend on any axioms') else sorted(line.split('[')[-1][:-1].split(', '))
            assert set(a)<={'propext','Classical.choice','Quot.sound'}
            r['axioms']=a
(out/'INDEX.json').write_text(json.dumps(idx,indent=1)+'\n')
examples=[('(switch true).minimum=some 2','visible'),('(switch false).minimum=none','blind'),
 ('plain.minimum=some 1','free'),('Info.Least (Info.Live (switch true).game (switch true).read) 2','optimum'),
 ('¬∃ k,Info.Live (switch false).game (switch false).read k','impossible')]
put('Witness.lean',head+'open Audit.Run\n'+''.join(f'theorem positive{i} : {ty} := {p}\n' for i,(ty,p) in enumerate(examples)))
run(['-o','Witness.olean','Witness.lean'],'Witness.log')
put('Reject.lean','import Witness\nopen Audit.Run\n'+''.join(f'example : ¬({ty}) := positive{i}\n' for i,(ty,_) in enumerate(examples)))
s=run(['Reject.lean'],'Reject.log',True)
assert s.count('error: type mismatch')==len(examples)==s.count('error:')
for i in range(len(examples)):assert re.search(r'type mismatch\s+positive'+str(i)+r'\s+has type',s)
for p in ['lab/theory','proof','independent']:
    print(p,sum(v['kind']=='theorem' and v['file'].startswith(p) for v in idx.values()),'theorems')
print('PASS',len(idx),'named declarations, no nonstandard dependencies. 5 paired controls.')

