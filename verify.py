"""Independent proof build for the RCC authority cross-check. Python 3.12."""
import sys,os,subprocess as sp,json,shutil,tempfile,zipfile,hashlib,re,argparse
from pathlib import Path
from replay_originals import prepare,check,root,sha
from stage import order,stage
assert __debug__ and sys.version_info[:2]==(3,12)
arg=argparse.ArgumentParser()
arg.add_argument('--lean',required=True)
arg.add_argument('--out')
arg.add_argument('--reuse-checked',action='store_true',help='local debug only, not fresh verification')
opt=arg.parse_args()
lean=Path(opt.lean).resolve()
tmp=Path(opt.out).resolve() if opt.out else Path(tempfile.mkdtemp())/'build'
tmp.mkdir(exist_ok=opt.reuse_checked)
logs=tmp/'out';logs.mkdir(exist_ok=opt.reuse_checked)
env=dict(HOME=str(tmp),LANG='en_US.UTF-8',TMPDIR=str(tmp),PATH=str(lean.parent)+':'+str(Path(sys.executable).parent)+':/usr/bin:/bin:/sbin',PYTHONDONTWRITEBYTECODE='1')
print('FRESH' if not opt.reuse_checked else 'REUSE',sys.version,sp.check_output([lean,'--version'],text=True),flush=True)
def run(args,cwd,f,negative=False,env=env):
    proc=sp.run(args,cwd=cwd,env=env,capture_output=True,text=True)
    s=proc.stdout+proc.stderr
    (logs/f).write_text(s)
    if bool(proc.returncode)!=negative or 'sorryAx' in s or (not negative and ('error:' in s or 'warning:' in s)):raise ValueError(f,s[-1200:])
    return s

pins={'RCC-RSI-Endogenous':'9409c2b302a3cce144eada75d1acc1ee081e5d88e5fefa57250b4e78651a6575',
      'RCC-RSI-Mutable-Trust':'dad9425d41ffed3dd92f8bac4a71f0b72e44bb3b60b13560f0b3dea4d885c46b'}
if not opt.reuse_checked:
    lua,inputs=prepare(tmp)
    run([sys.executable,'-B','replay.py'],lua,'latest-four.log',env=dict(env,INPUTS=str(inputs)))
    print('PASS original default replay',flush=True)
    for name,digest in pins.items():
        p=root/'artifacts'/(name+'.zip')
        assert sha(p)==digest
        check(p)
        with zipfile.ZipFile(p) as z:z.extractall(tmp)
        d=tmp/name
        run(['sha256sum','-c','SHA256SUMS.txt'],d,name+'-manifest.log')
        run([sys.executable,'-Bu','verify.py',str(tmp/(name+'-build'))],d,name+'-build.log')
        assert (tmp/(name+'-build')/'logs/INDEX.json').read_bytes()==(d/'evidence/logs/INDEX.json').read_bytes()
        code='check_games.py' if name.endswith('Endogenous') else 'verify_finite.py'
        assert run([sys.executable,'-B',code],d,name+'-finite.json')==(d/'evidence/finite.json').read_text()
        print('PASS',name,digest,'rechecked index and finite checks',flush=True)

assert run([sys.executable,'-B','deadlines.py'],root,'deadlines.json')==(root/'evidence/deadlines.json').read_text()
d=tmp/'RCC-RSI-Mutable-Trust-build'
env['LEAN_PATH']=str(d)
mods='Observable Hidden Timing Unified Stress Resources Physical CoverageLaw'.split()
for m in order+mods:
    assert not (d/(m+'.olean')).exists() or opt.reuse_checked,m
table=stage(tmp/'handoff',d)
assert table==json.loads((root/'evidence/bridges.json').read_text())
flags=[lean,'-DwarningAsError=true','-DmaxHeartbeats=3100000']
names={}
for m in order+mods:
    f=m+'.lean'
    if m in mods:
        shutil.copyfile(root/'proof'/f,d/f)
        s=(d/f).read_text()
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_cmd|run_tac|implemented_by|extern|opaque|partial)\b',re.sub(r'/-.*?-/|--[^\n]*','',s,flags=re.S))
        ns=[]
        for i,l in enumerate(s.splitlines(),1):
            if l.startswith('namespace '):ns.append(l.split()[1])
            if l.startswith('end '):assert ns.pop()==l.split()[1]
            q=re.match(r'^(?:noncomputable )?(theorem|def|structure|inductive|abbrev) (\S+)',l)
            if q:
                n='.'.join(ns+[q[2]])
                assert n not in names
                names[n]=dict(source='proof/'+f,line=i,kind=q[1],sha=sha(d/f))
        assert not ns
    run(flags+['-o',m+'.olean',f],d,m+'.log')
    print('PASS',m,sha(d/f),flush=True)
header='import CoverageLaw\nimport Channel\nimport Limits\n'
def write(n,s):
    (logs/n).write_text(s)
    (d/n).write_text(s)
for op in ('check','print axioms'):
    cmd='Types' if op=='check' else 'Axioms'
    file=cmd+'Report.lean'
    write(file,header+''.join('#'+op+' '+n+'\n' for n in names))
    txt=run(flags+[file],d,cmd+'.log')
    if cmd=='Axioms':
        rows=txt.splitlines()
        assert len(rows)==len(names)
        for (n,v),line in zip(names.items(),rows):
            assert line.startswith("'"+n+"' ")
            dep=[] if line.endswith('does not depend on any axioms') else sorted(line.split('[')[-1][:-1].split(', '))
            assert set(dep)<={'propext','Classical.choice','Quot.sound'}
            v['axioms']=dep
(logs/'INDEX.json').write_text(json.dumps(names,indent=1)+'\n')
tests=[
 ('Cross.Timing.timed 9 67','Cross.Timing.sixtySeven.1'),
 ('¬Cross.Timing.timed 9 66','Cross.Timing.sixtySeven.2'),
 ('Cross.Timing.byTime (fun t => t/2) 9 134','Cross.Timing.halfSpeed.1'),
 ('¬Cross.Timing.byTime (fun t => t/2) 9 133','Cross.Timing.halfSpeed.2'),
 ('Mutable.possible Cross.Hidden.arena Cross.Hidden.ports (Mutable.Rotation.D Endo.Example.dates)','Cross.Hidden.full'),
 ('¬Cross.blind Cross.Hidden.arena Cross.Hidden.ports (Mutable.Rotation.D Endo.Example.dates) (fun g _ => g)','Cross.Hidden.strict.2'),
 ('Cross.Physical.correct Cross.Physical.circuit','Cross.Physical.operational'),
 ('¬Cross.Physical.correct (fun _ _ => True)','Cross.Physical.faultyAggregate'),
 ('¬∃ p,Cross.Oracles.causal p ∧ ∀ a,Cross.Oracles.guess.runs a (p a)','Cross.Oracles.noOnline'),
 ('Cross.Cost.buys 12 0 0 Endo.Design.finish 1 1 1 1 0 6','Cross.Cost.test.1'),
 ('¬Cross.Cost.buys 12 0 0 Endo.Design.finish 1 1 1 1 0 5','Cross.Cost.test.2.1'),
 ('¬Boundary.forever.Cover Boundary.countdown','Boundary.omegaGap'),
 ('¬Boundary.LTS.once.Cover (Boundary.LTS.once.residual [()])','Boundary.LTS.noReset'),
 ('¬(Shield.Demo.rig false).verified Shield.Demo.fixed 1 0','Cross.CoverageLaw.stronger.2.2')]
write('Yes.lean',header+''.join(f'theorem ok{i} : {s} := {p}\n' for i,(s,p) in enumerate(tests)))
run(flags+['-o','Yes.olean','Yes.lean'],d,'Yes.log')
write('No.lean','import Yes\n'+''.join(f'example : ¬({s}) := ok{i}\n' for i,(s,_) in enumerate(tests)))
txt=run(flags+['No.lean'],d,'No.log',True)
assert txt.count('error:')==len(tests)
for i in range(len(tests)):assert re.search(r'error: type mismatch\s+ok'+str(i)+r'\s+has type',txt)
print('PASS',sum(v['kind']=='theorem' for v in names.values()),'bridge theorems',len(names),'named declarations',len(tests),'negative controls',sha(logs/'INDEX.json'))
if (root/'evidence/bridge/INDEX.json').exists():
    assert (logs/'INDEX.json').read_bytes()==(root/'evidence/bridge/INDEX.json').read_bytes()
    print('PASS packaged bridge index')

