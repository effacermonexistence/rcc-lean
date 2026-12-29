"""Make the two proof-tactic changes and module boundaries only, in a separate directory."""
from pathlib import Path
import sys,hashlib
import re
assert __debug__
src,out=map(Path,sys.argv[1:3])
a=Path(__file__).resolve().parents[1]
out.mkdir(exist_ok=True,parents=True)
assert hashlib.sha256(src.read_bytes()).hexdigest()=='76934555397d252a9ee52028bca1be83cf6395f7a328e55d021a19adc1aad3ab'
s=src.read_text()
assert s.startswith('import Std\n') and s.count("simpa [P,F,D,Span.one]")==1 and s.count("by intros;dsimp;omega")==1
s=s.replace('simpa [P,F,D,Span.one]','simpa [H,P,F,D,Span.one]').replace("by intros;dsimp;omega","by intros;omega")
def put(n,imports,body):
 p=out/(n+'.lean')
 v='module\n'+''.join('public import '+i+'\n' for i in imports)+'@[expose] public section\n'+body
 if p.exists():assert p.read_text()==v
 else:p.write_text(v)
 print(p.name,hashlib.sha256(p.read_bytes()).hexdigest())
put('Independent',['Std'],s.removeprefix('import Std\n'))
for m,imp in [('Bridge',['Independent','Transfer18']),('RunBound',['Transfer18']),('Stretch',['Bridge','RunBound']),('FiniteTables',['Bridge'])]:
 s=(a/'lean'/(m+'.lean')).read_text()
 put(m,imp,re.sub(r'^import \w+\n','',s,flags=re.M))
