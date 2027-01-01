import sys,hashlib,subprocess as sp,tempfile,json,os,shutil,re
from pathlib import Path
sys.dont_write_bytecode=True
def require(ok,msg):
    if not ok: raise ValueError(msg)
def run(args,cwd,code=0):
    env=dict(os.environ,LEAN_PATH=str(cwd),PYTHONDONTWRITEBYTECODE='1')
    q=sp.run(args,cwd=cwd,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,timeout=540)
    require(q.returncode==code,(args,q.stdout[:450]))
    return q.stdout
def manifest():
    names=sorted(p for p in Path('.').rglob('*') if p.is_file() and p.name!='SHA256SUMS.txt')
    require(all(not p.is_symlink() for p in names),'links')
    require([hashlib.sha256(p.read_bytes()).hexdigest()+'  '+str(p) for p in names]==Path('SHA256SUMS.txt').read_text().splitlines(),'changed')
    print('Inventory PASS',len(names))
manifest()
with tempfile.TemporaryDirectory() as work:
    q=Path(work)
    for f in ['Twins.lean','matching.py','twins.py','lean-toolchain']:
        shutil.copy(f,q/f)
    ver=run(['lean','--version'],q).decode().strip()
    require("version 4.19.0," in ver,ver)
    print(ver)
    cmd=['lean','--trust=0','-DwarningAsError=true']
    src=Path('Twins.lean').read_text()
    require(not re.search(r'\b(sorry|admit|unsafe|set_option|native_decide|extern|axiom)\b',src),'source')
    ax=run(cmd+['Twins.lean'],q)
    require(ax==Path('axioms.log').read_bytes() and ax.count(b'does not depend on any axioms')==5,'axioms')
    print('Direct minimax: 5 statements | nonstandard axioms 0 | no axiom dependencies')
    (q/'Wrong.lean').write_text(src.split('#print')[0]+Path('Reject.lean').read_text())
    err=run(cmd+['Wrong.lean'],q,1).decode()
    require(re.findall(r"Wrong.lean:(\d+):\d+: error: tactic 'decide' proved",err)==['48','49','50'] and err.count('error:')==err.count('is false')==3,err[:500])
    print('Expected rejections: 3')
    for f in ['matching','twins']:
        require(run([sys.executable,'-B',f+'.py'],q)==Path(f+'.json').read_bytes(),f)
    r=json.load(open('twins.json'));a=json.load(open('matching.json'))
    require([r[k] for k in ['X','Y','QX','QY','static','sig']]==[[0,0,5,6],[1,2,3,4],3,4,4,[4,3,3,3,3,4]],'example')
    require((a['cases'],a['feasible'],a['feasible_forks'])==(19302,8182,491),'counts')
    print('Python: 19302 games; 8182 feasible; 491 feasible forks. Twin costs 3 / 4.')
manifest()
