"""Fresh, offline replay. Uses Lean 4.19.0 with Std and Python >=3.10."""
from pathlib import Path
import tempfile,subprocess as sp,hashlib,json,sys,shutil,os,re
sys.dont_write_bytecode=True
import simulate
root=Path(__file__).resolve().parent
names=['Count','Observation','Collision','Deadline','Guard','Trip']
def need(k,a):
    if not k:raise RuntimeError(a)
def sha(x):return hashlib.sha256(x).hexdigest()
def manifest():
    records=(root/'SHA256SUMS.txt').read_text().splitlines()
    seen=set()
    for line in records:
        value,file=line.split('  ',1)
        p=root/file
        need(file not in seen and p.resolve().is_relative_to(root) and not p.is_symlink() and sha(p.read_bytes())==value,file)
        seen.add(file)
    need(seen=={str(p.relative_to(root)) for p in root.rglob('*') if p.is_file() and p.name!='SHA256SUMS.txt'},'coverage')
    print('SHA256:',len(seen),'matches')
def run(b,record):
    env=dict(os.environ,LEAN_PATH=str(b));env.pop('LEAN_SYSROOT',None)
    def invoke(*args,fail=False):
        c=sp.run(['lean',*args],cwd=b,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,timeout=160)
        need(c.returncode==(1 if fail else 0),c.stdout[:420]);return c.stdout.decode()
    shutil.copyfile(root/'lean-toolchain',b/'lean-toolchain')
    version=invoke('--version')
    need('4.19.0,' in version,version)
    print(version.strip())
    unit='import Std\n';ids=[];extra=[]
    for m in names:
        p=root/'proof'/(m+'.lean');x=p.read_text()
        need(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|extern|implemented_by|opaque|run_tac|sorryAx)\b',x),m)
        unit+=re.sub('^import .*$','',x,flags=re.M)+'\n'
        shutil.copyfile(p,b/p.name)
        need(invoke('-DwarningAsError=true','-o',m+'.olean',m+'.lean')=='',m)
        if m=='Trip':
            ns=''
            for line in x.splitlines():
                if line.startswith('namespace '):ns=line.split()[1]
                token=re.match(r'^(theorem|def|structure|inductive) (\w+)',line)
                if token:
                    i=ns+'.'+token[2];ids.append(i)
                    if token[1]=='theorem':extra.append(i)
    need(len(extra)==10 and len(ids)==len(set(ids)),extra)
    script=''.join('#print axioms '+i+'\n' for i in ids)
    (b/'Audit.lean').write_text('import Trip\n'+script)
    (b/'All.lean').write_text(unit+script)
    a=invoke('-DwarningAsError=true','Audit.lean')
    u=invoke('--trust=0','-DwarningAsError=true','All.lean')
    need(a==u and len(a.splitlines())==len(ids),'dual build')
    for k,l in zip(ids,a.splitlines()):
        need(l.startswith("'"+k+"' "),l)
        if not l.endswith('does not depend on any axioms'):
            m=re.search(r'depends on axioms: \[(.*)\]$',l)
            need(m and set(m[1].split(', '))<={'Classical.choice','Quot.sound','propext'},l)
    (b/'axioms.txt').write_text(a)
    (b/'proofs.json').write_text(json.dumps(dict(new_theorems=extra,explicit_trip_declarations=len(ids),
        strict_source_sha256=sha((b/'All.lean').read_bytes()),dependency_sha256=sha(a.encode())),indent=2)+'\n')
    print('PASS: 10 new statements,',len(ids),'explicit sandbox declarations; separate --trust=0 build matches')
    for name in ('Sweep','Tables','Reject'):
        shutil.copyfile(root/(name+'.lean'),b/(name+'.lean'))
    bad=invoke('-DwarningAsError=true','Reject.lean',fail=True)
    need([int(i) for i in re.findall(r"^Reject.lean:(\d+):\d+: error: tactic 'decide' proved",bad,re.M)]==list(range(3,10))
         and bad.count('error:')==bad.count('is false')==7,bad)
    (b/'negative.log').write_text(bad)
    print('PASS: 7 false assertions rejected at expected lines')
    for name in ['Tables','Sweep']:invoke('-DwarningAsError=true','--run',name+'.lean')
    need((root/'guard.bin').read_bytes()==(b/'lean4.bin').read_bytes(),'reference ROM')
    print('PASS: all 65,536 reference guard words match W=4.')
    print(json.dumps(simulate.run(b),indent=2))
    dest=root/'evidence'
    if record:dest.mkdir(exist_ok=False)
    for f in ('axioms.txt','proofs.json','negative.log','paths.bin','results.json'):
        if record:shutil.copyfile(b/f,dest/f)
        else:need((dest/f).read_bytes()==(b/f).read_bytes(),f)
    print('PASS: simulation and formal model only. No hardware certification.')
if __name__=='__main__':
    rec=sys.argv[1:]==['--record']
    need(not sys.argv[1:] or rec,'usage: python3 -B verify.py')
    if not rec:manifest()
    with tempfile.TemporaryDirectory() as d:run(Path(d),rec)
