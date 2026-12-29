"""Compile the transitive stock imports of this challenge into an empty build directory."""
import sys,os,subprocess as sp,re,hashlib,json
from pathlib import Path
root,out=map(lambda s:Path(s).resolve(),sys.argv[1:3])
out.mkdir()
idx=json.loads((root/'sustainable/index.json').read_text())
paths={Path(file).stem:root/file for file,_ in idx.values()}
built={}
def visit(m):
 if m in built:return
 source=paths[m];s=source.read_text()
 for t in re.findall(r'^import (\w+)',s,re.M):visit(t)
 (out/source.name).write_bytes(source.read_bytes())
 r=sp.run(['lean','-DwarningAsError=true','-DmaxHeartbeats=240000','-o',m+'.olean',source.name],env=dict(os.environ,LEAN_PATH=str(out)),cwd=out,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
 if r.returncode:raise SystemExit(r.stdout)
 assert 'sorryAx' not in r.stdout
 built[m]=dict(source=str(source.relative_to(root)),sha256=hashlib.sha256(source.read_bytes()).hexdigest())
for m in ['VCausal','EProbe','ESource','VFeedback','ETiming','VQueue']:visit(m)
print(json.dumps(built,sort_keys=True,indent=1))
