"""Stages original and new modules in an unused temporary directory. stdlib only."""
import json, os, re, sys, subprocess as sp, zipfile, shutil, hashlib
from pathlib import Path
root=Path(__file__).resolve().parent
def sha(b):return hashlib.sha256(b).hexdigest()
def run(b,name,src,fail=False):
    (b/(name+'.lean')).write_text(src)
    p=sp.run(['lean','-DwarningAsError=true','-DmaxHeartbeats=3200000','-o',name+'.olean',name+'.lean'],
        cwd=b,env=dict(os.environ,LEAN_PATH=str(b)),capture_output=True,text=True)
    s=p.stdout+p.stderr
    if fail:assert p.returncode and 'error:' in s
    else:assert not p.returncode and 'error:' not in s and 'sorryAx' not in s,(name,s[:1400])
    return s
def modules(groups):
    files={};order={}
    for folder in groups:
        for p in sorted((root/folder).glob('*.lean')):
            if p.stem=='Reject':continue
            name={'trust/Boundary.lean':'TrustBoundary','reality/Coverage.lean':'RealityCoverage'}.get(str(p.relative_to(root)),p.stem)
            assert name not in files
            files[name]=p
    def add(m):
        if m in order or m not in files:return
        for k in re.findall(r'^import (\w+)',files[m].read_text(),re.M):add(k)
        order[m]=files[m]
    for m in files:add(m)
    return order
def stage(b,groups):
    for name,path in modules(groups).items():
        s=path.read_text()
        clean=re.sub(r'/-.*?-/|--[^\n]*','',s,flags=re.S)
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|run_cmd|implemented_by|extern|opaque|partial)\b',clean),name
        res=run(b,name,s)
        print('PASS',name,sha(path.read_bytes()),flush=True)
        if res:print(res,end='')
