"""Generate a model-specific Lean certificate for a supplied finite authority map.
Only integer data enter generated Lean, never paths or arbitrary expressions.
No device discovery, privilege changes, policies installed or credentials needed.
"""
import argparse,hashlib,json,os,shutil,subprocess as sp,sys,tempfile
from pathlib import Path
sys.dont_write_bytecode=True
from recheck import MODULES,HERE,check
def parse(path):
    def unique(pairs):
        check(len(pairs)==len(dict(pairs)),'duplicate keys')
        return dict(pairs)
    x=json.loads(path.read_text(),object_pairs_hook=unique)
    check(set(x)=={'sites','sources','roles','mandatory','offered'},'map fields')
    n=x['sites']
    check(type(n)==int and 1<=n<=12,'demo supports 1..12 sites')
    check(set(x['roles'])==set('policy ledger voter clock power contact sink'.split()),'roles')
    def vertex(i):
        check(type(i)==int and 0<=i<n,'site')
        return i
    check(type(x['sources'])==list and x['sources'],'sources')
    def edges(z):
        check(type(z)==list,'expected edge list')
        check(all(type(p)==list and len(p)==2 for p in z),'pair')
        return {(vertex(a),vertex(b)) for a,b in z}
    return n,{vertex(i) for i in x['sources']},{vertex(i) for i in x['roles'].values()},edges(x['mandatory']),edges(x['offered'])
def mask(items):
    return sum(1<<i for i in items)
def compile_map(path):
    n,src,sink,e,p=parse(path)
    # Separate fixed point calculation; the compiler must agree.
    red=set(sink)
    while True:
        new=red|{i for i,j in e if j in red}
        if new==red:break
        red=new
    ok=not bool(src&red)
    allowed=e|{(i,j) for i,j in p if i in red or j not in red}
    def mat(q):return mask({i*n+j for i,j in q})
    def cells(q):return [list(t) for t in sorted(q)]
    v='true' if ok else 'false'
    conclusion=('Protected.StaticProof demo' if ok else '¬Protected.StaticProof demo')
    derivation='exact (Protected.staticProof demo).mpr checked' if ok else 'intro a; have w := (Protected.staticProof demo).mp a; exact Bool.noConfusion (checked.symm.trans w)'
    text=f'''import Protected
namespace SuppliedMap
def vec (k : Nat) (i : Fin {n}) := k.testBit i.val
def graph (k : Nat) (i j : Fin {n}) := k.testBit (i.val*{n}+j.val)
def demo : Anchor.Layout {n} := ⟨vec {mask(src)},vec {mask(sink)},graph {mat(e)}⟩
theorem checked : Anchor.viable demo={v} := by decide +kernel
theorem conclusion : {conclusion} := by
  {derivation}
theorem membership : (List.finRange {n}).all (fun i =>
  decide (Anchor.red demo i=vec {mask(red)} i))=true := by decide +kernel
theorem output : (List.finRange {n}).all (fun i => (List.finRange {n}).all (fun j =>
  decide (Anchor.filterEdge demo (graph {mat(p)}) i j=graph {mat(allowed)} i j)))=true := by decide +kernel
#print axioms conclusion
#print axioms membership
#print axioms output
end SuppliedMap
'''
    data=dict(input_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),sites=n,
       result='MODEL_VIABLE' if ok else 'NO_SHIELD_FOR_DECLARED_FLOOR',
       red=sorted(red),conflicts=sorted(src&red),allowed=cells(allowed) if ok else None,
       rejected=cells(p-allowed) if ok else None,physical_coverage='NOT_MEASURED')
    return text,data
def run(path,out,modules):
    text,data=compile_map(path)
    out.mkdir(mode=0o700)
    (out/'SuppliedMap.lean').write_text(text)
    with tempfile.TemporaryDirectory(prefix='rcc-finite-') as temp:
        d=Path(temp)
        lean=shutil.which(os.environ.get('LEAN','lean'))
        check(lean,'Lean required')
        shutil.copyfile(HERE/'lean-toolchain',d/'lean-toolchain')
        env=dict(os.environ,LEAN_PATH=str(modules or d))
        env.pop('LEAN_SYSROOT',None)
        if modules is None:
            for name in MODULES:
                p=d/(name+'.lean')
                shutil.copyfile(HERE/'proof'/p.name,p)
                sp.run([lean,'-DwarningAsError=true','-o',name+'.olean',p.name],cwd=d,env=env,timeout=240,check=True)
                if name=='Protected':break
        (d/'SuppliedMap.lean').write_text(text)
        proc=sp.run([lean,'--trust=0','-DwarningAsError=true','SuppliedMap.lean'],cwd=d,
                    env=env,stdout=sp.PIPE,stderr=sp.STDOUT,timeout=240)
        (out/'Lean.log').write_bytes(proc.stdout)
        check(proc.returncode==0,proc.stdout[:800])
        lines=proc.stdout.decode().splitlines()
        check(len(lines)==3,'axiom log length')
        for label,line in zip(['conclusion','membership','output'],lines):
            check(line.startswith("'SuppliedMap."+label+"' "),'unexpected declaration')
            if not line.endswith('does not depend on any axioms'):
                check(set(line.split('[')[-1].rstrip(']').split(', '))<={'propext','Quot.sound','Classical.choice'},'axioms')
    (out/'result.json').write_text(json.dumps(data,indent=2)+'\n')
    print(path.name,data['result'],flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('map',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--modules',type=Path,help='optional: known fresh private build only')
    a=p.parse_args()
    run(a.map.resolve(),a.out.resolve(),a.modules.resolve() if a.modules else None)
