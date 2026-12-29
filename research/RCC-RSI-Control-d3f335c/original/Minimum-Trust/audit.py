from pathlib import Path
import subprocess as sp,os,re,sys
os.chdir(Path(__file__).resolve().parent)
os.environ['LEAN_PATH']=str(Path.cwd())
print(sp.check_output(['lean','--version'],text=True).strip())
decl=[]
for f in ['Team','Growth','Stop','Authority','Cuts','Relay','Trust','Boundary']:
 src=Path(f+'.lean').read_text()
 if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|partial|extern)\b',src):sys.exit(f)
 sp.run(['lean','-DwarningAsError=true','-o',f+'.olean',f+'.lean'],check=True)
 print(f,'compiled')
 if f in ['Team','Growth','Stop']:continue
 ns=[]
 for l in src.splitlines():
  if l.startswith('namespace '):ns.append(l.split()[1])
  if l.startswith('end '):ns.pop()
  if l.startswith('theorem '):decl.append('.'.join(ns+[l.split()[1]]))
def lean(src):
 return sp.run(['lean','--stdin'],input='import Boundary\n'+src,text=True,capture_output=True)
r=lean(''.join('#print axioms '+n+'\n' for n in decl))
print(r.stdout)
if r.returncode or len(r.stdout.splitlines())!=len(decl):sys.exit('audit error')
for n,l in zip(decl,r.stdout.splitlines()):
 if not l.startswith("'"+n+"' "):sys.exit(l)
 if l.endswith('does not depend on any axioms'):continue
 if 'depends on axioms: [' not in l or set(l.split('[')[1].rstrip(']').split(', '))-{'propext','Quot.sound','Classical.choice'}:sys.exit(l)
print('new declarations checked',len(decl))
for c in ['Can 2 3 1 1','Can 3 2 1 1','Can 100 0 0 0','Can 0 100 0 0','robustCost 1 1 1 1 1 6']:
 r=lean('open Relay\nexample : '+c+' := by rw ['+('both' if c.startswith('Can') else 'endToEnd')+']; decide\n')
 if not r.returncode or 'is false' not in r.stdout:sys.exit('unexpected control result '+r.stdout)
 print('rejected',c)
from itertools import product
def arbitrary(n,f):
 return any(all(table[y]==b for b in (0,1) for y in range(n+1)
            if abs(y-b*n)<=f) for table in product([0,1],repeat=n+1))
def physical(n,f):
 return any(all(any(all(table[y]==b for y in range(n+1) if abs(y-a*n)<=f)
            for a in (0,1)) for b in (0,1)) for table in product([0,1],repeat=n+1))
a={(n,f):arbitrary(n,f) for n in range(9) for f in range(6)}
b={(n,f):physical(n,f) for n,f in a}
checks=0
for n,f in a:
 for m,e in b:
  if (a[n,f] and b[m,e])!=(2*f+1<=n and 2*e+1<=m):sys.exit('disagreement')
  checks+=1
print('count-channel configurations',checks,'PASS')
