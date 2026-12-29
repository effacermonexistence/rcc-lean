"""Verify source positions, test receipts and transitive declaration reports from this audit."""
from pathlib import Path
import hashlib,json,subprocess as sp,sys,zipfile,re
from index import base as a,hashfile
assert __debug__
ev=a/'evidence'
orig=a/'original'
sp.run([sys.executable,'-B',str(a/'checks/obtain.py'),str(orig)],check=True,stdout=sp.DEVNULL)
with zipfile.ZipFile(orig/'RCC-Selector-Lean.zip') as z:
 for n in z.namelist():assert z.read(n)==(orig/n).read_bytes()
assert (ev/'verifiedB.log').read_text().splitlines()[1:]==(orig/'run.log').read_text().splitlines()[1:]
assert (ev/'verifiedB.log').read_bytes()==(ev/'lean419/original.log').read_bytes()
d={}
for name,ver in [('lean419/theorems.json','419'),('lean437/theorems437.json','437')]:
 arr=json.loads((ev/name).read_text())
 for n,r in arr.items():
    path=a/'lean'/r['file']
    if ver=='419' and n.startswith('Wire.'):path=orig/'Selector.lean'
    if ver=='437' and (a/'lean/port437'/r['file']).exists():path=a/'lean/port437'/r['file']
    assert hashfile(path)==r['sha256'],(n,path)
    assert re.search(r'\b'+re.escape(n.split('.')[-1])+r'\b',path.read_text().splitlines()[r['line']-1]),n
    assert set(r['axioms'])<={'propext','Classical.choice','Quot.sound'}
    r['file']=str(path.relative_to(a))
    d.setdefault(n,{})[ver]=r
assert len(d)==200
for p in ('Wire','Cross'):
 print(p,sum(1 for n in d if n.startswith(p+'.')), 'theorems',sum(n.startswith(p+'.') and next(iter(v.values()))['kind']=='theorem' for n,v in d.items()))
print('shared',sum(len(v)==2 for v in d.values()),'axiom sets differ',sum(len(v)==2 and v['419']['axioms']!=v['437']['axioms'] for v in d.values()))
assert len([x for x in d if x.startswith('Wire.')])==90
for n in 'nextBudget System.step System.finiteUse System.wireBounds System.onTime System.decoded System.observable System.covers System.selector System.splitPrefix System.reserveIff binaryTernary'.split():
 assert len(d['Wire.'+n])==2
for n in ['Cross.Final.preview','Cross.Final.selector','Cross.Run.uniform','Cross.Compare.strict','Cross.Compare.seedFailure']:assert n in d
for n in ('Index437','EndToEnd','Weighted','Reserve','VerifiedRate','Transitive18'):
 s=(ev/'lean437'/(n+'.log')).read_text()
 assert s and 'error:' not in s and 'sorryAx' not in s
assert 'PASS 4.37.1 grouped' in (ev/'lean437/build.txt').read_text()
assert 'PASS: new negative controls 3' in (ev/'lean419/build.txt').read_text()
if len(sys.argv)>1:
 out=Path(sys.argv[1])
 with out.open('x') as f:json.dump(d,f,sort_keys=True,indent=1)
else:assert d==json.loads((ev/'INDEX.json').read_text())
print('PASS hashes, embedded files, line references, supplied controls and named axiom reports.')
