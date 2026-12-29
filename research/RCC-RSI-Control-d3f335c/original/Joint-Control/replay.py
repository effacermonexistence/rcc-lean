from pathlib import Path
import os,subprocess,re,sys
os.chdir(Path(__file__).resolve().parent)
os.environ['LEAN_PATH']=str(Path.cwd())
print(subprocess.check_output(["lean","--version"],text=True).strip(),flush=True)
done=set()
def build(n):
 if n in done or n=='Std':return
 p=Path(n+'.lean')
 for t in re.findall(r'^import (\w+)',p.read_text(),re.M):build(t)
 r=subprocess.run(['lean','-DmaxHeartbeats=1600000','-o',n+'.olean',str(p)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 if r.returncode or 'sorryAx' in r.stdout or 'declaration uses' in r.stdout:sys.exit(n+' '+r.stdout[-3000:])
 print(n,'PASS',flush=True)
 if n in ['Joint','Online','Example']:print(r.stdout)
 done.add(n)
for n in sys.argv[1:] or ['Joint','Online','Example']:build(n)
if len(sys.argv)==1:
 names=[]
 for f in ['Joint','Online','Example']:
  stack=[]
  for line in Path(f+'.lean').read_text().splitlines():
   if line.startswith("namespace "):stack.append(line.split()[1])
   if line.startswith("end "):stack.pop()
   if line.startswith('theorem '):names.append(".".join(stack)+'.'+line.split()[1])
 def test(body):
  return subprocess.run(['lean','--stdin'],input='import Example\n'+body,text=True,capture_output=True)
 r=test(''.join('#print axioms '+n+'\n' for n in names))
 print(r.stdout)
 if r.returncode or len(names)!=26 or len(r.stdout.splitlines())!=len(names):sys.exit('audit error')
 for name,line in zip(names,r.stdout.splitlines()):
  if not line.startswith("'"+name+"' "):sys.exit(line)
  if 'does not depend on any axioms' in line:continue
  if 'depends on axioms: [' not in line or set(line.split('[')[1].rstrip(']').split(', '))-{'propext','Quot.sound','Classical.choice'}:sys.exit(line)
 for claim in ['viable 0 5 1','viable 1 4 1','viable 2 2 1','paid 2 5 1 3']:
  r=test('open TestRig\nexample : '+claim+' := by rw ['+('charged' if claim.startswith('paid') else 'exactMinimum')+']; decide\n')
  if r.returncode==0 or 'is false' not in r.stdout:sys.exit('bad control '+r.stdout)
 print('PASS',len(names),'theorems; 4 false claims rejected')
 subprocess.run([sys.executable,'enumerate.py'],check=True)
