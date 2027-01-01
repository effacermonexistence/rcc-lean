"""Rebuild the standalone appendix in a new directory and compare exact outputs."""
from pathlib import Path
from tempfile import TemporaryDirectory
import sys, subprocess, os, re, json, hashlib, itertools, csv, shutil
root=Path(__file__).resolve().parent
def require(cond,why):
    if not cond:raise ValueError(why)
def inventory():
    entries={str(p.relative_to(root)):hashlib.sha256(p.read_bytes()).hexdigest() for p in root.rglob("*")
        if p.is_file() and p.name!='SHA256SUMS.txt'}
    want={line[66:]:line[:64] for line in (root/'SHA256SUMS.txt').read_text().splitlines()}
    require(want==entries,'inventory')
    print('Inventory PASS',len(entries))
def passes(A,m,k):
    # Independent test via trace and determinant of P^T P.
    # It suffices to check A: transpose powers have the same singular values.
    a,b,c,d=A
    x,y,z,w=1,0,0,1
    for j in range(1,2*k):
        x,y,z,w=x*a+y*c,x*b+y*d,z*a+w*c,z*b+w*d
        if j>=k:
            h=m**(2*j)
            tr=x*x+y*y+z*z+w*w
            if tr>2*h or h*h+(x*w-y*z)**2<h*tr:return False
    return True
def build(b,out):
    def lean(*args,code=0):
        p=subprocess.run(['lean',*args],env=dict(os.environ,LEAN_PATH=str(b)),cwd=b,
          stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=150)
        s=(p.stdout+p.stderr).decode()
        require(p.returncode==code,(args,s[:700]));return s
    for n in ('Adjoint.lean','Compare.lean','Reject.lean','lean-toolchain'):
        shutil.copyfile(root/n,b/n)
    src=(b/'Adjoint.lean').read_text()
    require(not re.search(r'\b(sorry|admit|axiom|unsafe|sorryAx|native_decide|extern|set_option|partial)\b|^#',src,re.M),'source')
    items={}
    for i,line in enumerate(src.splitlines(),1):
        g=re.match(r'^(theorem|def|abbrev|structure|inductive) (\w+)',line)
        if g:
            key='Residence.'+g[2]
            require(key not in items,key)
            items[key]=dict(kind=g[1],line=i)
    n=sum(v['kind']=='theorem' for v in items.values())
    require(n==34,'theorem count')
    code=''.join('#print axioms '+x+'\n' for x in items)
    (b/'Types.lean').write_text('import Adjoint\n'+''.join('#check '+x+'\n' for x,v in items.items() if v['kind']=='theorem'))
    (b/'Joint.lean').write_text(src+'\n'+code)
    (b/'Imported.lean').write_text('import Adjoint\n'+code)
    ver=lean('--version').strip()
    require('version 4.19.0,' in ver,'Lean pin')
    print(ver)
    opts=['--trust=0','-DwarningAsError=true']
    require(lean(*opts,'-o','Adjoint.olean','Adjoint.lean')=='','compiler')
    axes=lean(*opts,'Joint.lean')
    require(axes==lean(*opts,'Imported.lean'),'imported vs direct')
    (out/'axioms.log').write_text(axes)
    (out/'types.log').write_text(lean(*opts,'Types.lean'))
    for (name,v),line in zip(items.items(),axes.splitlines(),strict=True):
        require(line.startswith("'"+name+"' "),name)
        ax=[] if line.endswith('does not depend on any axioms') else re.search(r'depends on axioms: \[(.*)\]$',line)[1].split(', ')
        require(set(ax)<={'Classical.choice','propext','Quot.sound'},name)
        v['axioms']=ax
    (out/'index.json').write_text(json.dumps(items,indent=2)+'\n')
    e=lean(*opts,'Reject.lean',code=1)
    errors=[int(x) for x in re.findall(r"^Reject.lean:(\d+):\d+: error: tactic 'decide' proved",e,re.M)]
    require(errors==list(range(3,11)) and e.count('is false')==8==e.count('error:'),e[:600])
    (out/'negative.log').write_text(e)
    require(lean(*opts,'--run','Compare.lean')=='','grid')
    shutil.copyfile(b/'runs.csv',out/'runs.csv')
    pos=total=0
    with (b/'runs.csv').open() as f:
        for rec,key in zip(csv.reader(f),itertools.product(range(256),range(1,5),range(1,7)),strict=True):
            i,m,k=key
            good=passes([(i//4**j)%4 for j in range(4)],m,k)
            require(tuple(map(int,rec))==(*key,int(good)),key)
            pos+=good;total+=1
    require(total==6144,'size')
    print('Theorems',n,'explicit',len(items),'nonstandard axioms 0; rejected as intended',len(errors))
    print('Finite checks',total,'pass predicate',pos,'fail predicate',total-pos,'discrepancies 0')
def main():
    record=sys.argv[1:]==['--record']
    require(record or not sys.argv[1:],'arguments')
    target=root/'evidence'
    if not record:inventory()
    with TemporaryDirectory() as tmp:
        b=Path(tmp)
        out=target if record else b/'replay'
        out.mkdir()
        build(b,out)
        if not record:
            blobs=lambda p:{f.name:f.read_bytes() for f in p.iterdir()}
            require(blobs(target)==blobs(out),'evidence mismatch')
    if not record:inventory()
    print('PASS: integer two-layer criterion, not deployment verification.')
if __name__=='__main__':main()
