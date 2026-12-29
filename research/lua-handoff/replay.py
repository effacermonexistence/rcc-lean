"""Replay packages independently. Never load different snapshots on one LEAN_PATH."""
from pathlib import Path
import sys,subprocess as sp,tempfile,zipfile,hashlib,os
root=Path(__file__).resolve().parent
o=root/'originals'
latest=['Replaceable-Control','Hostile-Coalition','Refusal','Execution-Boundary']
if '4.19.0,' not in sp.check_output(['lean','--version'],text=True):raise ValueError('Use Lean 4.19.0')
for line in (root/'ORIGINALS.sha256').read_text().splitlines():
 h,n=line.split()
 if hashlib.sha256((o/n).read_bytes()).hexdigest()!=h:raise ValueError(n)
print('Original files verified',flush=True)
files={p.name[4:-9]:p for p in sorted(o.glob('RCC-*-Lean.zip'))}
targets=list(files) if '--all' in sys.argv else (sys.argv[1:] or latest)
env=dict(os.environ)
env.pop('LEAN_PATH',None)
for n in targets:
 print('START',n,flush=True)
 with tempfile.TemporaryDirectory() as tmp:
  d=Path(tmp)
  with zipfile.ZipFile(files[n]) as z:z.extractall(d)
  def run(*cmd):sp.run(cmd,cwd=d,check=True,env=env)
  if n in latest:run(sys.executable,'verify.py')
  elif n in ['Joint-Control','Cross-Audit']:run(sys.executable,'-u','replay.py')
  elif n=='Minimum-Trust':run(sys.executable,'-u','audit.py')
  else:run('bash','verify.sh' if (d/'verify.sh').is_file() else 'run.sh')
  if n=='Replaceable-Control':
   for m in ['Team','Growth','Stop','Retire','AuthorityFree','Quorum','Swap','Memory','Transport']:
    run('env','LEAN_PATH=.','lean','-o',m+'.olean',m+'.lean')
   (d/'ScopeTest.lean').write_bytes((o/'RCC-ScopeTest.lean').read_bytes())
   run('env','LEAN_PATH=.','lean','-DwarningAsError=true','ScopeTest.lean')
 print('PASS',n,flush=True)
