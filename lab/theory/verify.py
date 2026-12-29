from pathlib import Path
import re, subprocess as sp, tempfile, shutil, os
from itertools import product
os.chdir(Path(__file__).resolve().parent)
def run():
 v=sp.check_output(['lean','--version'],text=True).strip()
 print(v)
 assert 'version 4.19.0,' in v
 os.environ['LEAN_PATH']='.'
 for stem,n in [('Gap',10),('Info',26)]:
  src=Path(stem+'.lean').read_text()
  assert not re.search(r'\b(sorry|admit|unsafe|axiom)\b',src)
  a=sp.check_output(['lean','-DwarningAsError=true','-o',stem+'.olean',stem+'.lean'],text=True)
  assert a.count("'"+stem+".")==n and 'sorryAx' not in a
  for l in re.findall(r'axioms: \[(.*?)\]',a):
   assert set(l.split(', ')) <= {'propext','Classical.choice','Quot.sound'}
  print(a,end='')
 for name,ty,bad in [('foreverOneBit','Least (Live fresh id) 2','Least (Live fresh id) 1'),('triple','Least (Code id (fun _ => ()) tri) 2','Least (Code id (fun _ => ()) tri) 1'),('noFiniteUniversal','¬∃ (k : Nat) (e : Nat → Fin k), Universal e','∃ (k : Nat) (e : Nat → Fin k), Universal e'),('blindImpossible','¬∃ k, Live fresh (fun _ => ()) k','∃ k, Live fresh (fun _ => ()) k')]:
  for t in [ty,bad]:
   Path('Test.lean').write_text('import Info\nopen Info\nexample : ('+t+') := '+name+'\n')
   r=sp.run(['lean','Test.lean'],text=True,capture_output=True)
   assert (r.returncode==0 if t==ty else r.returncode!=0 and 'type mismatch' in r.stdout),r.stdout
  print('accepted witness and rejected altered goal',name)
 # Full sender, no side information. Brute-force minimal image vs minimal action cover.
 for masks in product(range(8),repeat=4):
  a=min((len(set(f)) for f in product(range(3),repeat=4) if all(m>>i&1 for m,i in zip(masks,f))),default=None)
  b=min((k.bit_count() for k in range(8) if all(k&m for m in masks)),default=None)
  assert a==b
 print('4096 finite relations agree; PASS')
with tempfile.TemporaryDirectory() as tmp:
 for f in ['Info.lean','Gap.lean']: shutil.copy(f,tmp)
 os.chdir(tmp)
 run()
