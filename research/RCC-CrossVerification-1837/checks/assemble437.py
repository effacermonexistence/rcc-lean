"""Use the native pinned Matveev/mathlib Lean path OR the public release's verified grouped import."""
from pathlib import Path
import os,sys,json,hashlib
from index import base,rows,generate,report,hashfile
assert __debug__
src,build=map(lambda x:Path(x).resolve(),sys.argv[1:3])
native='--grouped' not in sys.argv
assert hashfile(src/'SHA256SUMS.txt')=='4aee26aa37b78e3b469bb555c08a84718ce2e60f28be4855154607d7ebdffe7c'
for line in (src/'SHA256SUMS.txt').read_text().splitlines():
 h,p=line.split(maxsplit=1);assert hashfile(src/p)==h
sys.path.insert(0,str(src/'sustainable'))
from transport import inputs
pins=json.loads((src/'sustainable/evidence/analytic.json').read_text())
build.mkdir(exist_ok=True)
for n,s in inputs(native).items():
 p=build/(n+'.lean')
 assert pins['assemblies']['native' if native else 'grouped'][n]==hashlib.sha256(s.encode()).hexdigest()
 if not p.exists():p.write_text(s)
 assert p.read_text()==s
for n in ['Weighted','Reserve','EndToEnd']:
 p=build/(n+'.lean');v=(base/'lean'/p.name).read_text()
 if not p.exists():p.write_text(v)
 assert p.read_text()==v
files=[build/(n+'.lean') for n in 'Independent Bridge RunBound Stretch FiniteTables Weighted Reserve EndToEnd'.split()]
name='Index437'
data=generate(files,build,['EndToEnd'],name)
if '--report' in sys.argv:
 report(data,(build/(name+'.log')).read_text(),build/'theorems437.json')
