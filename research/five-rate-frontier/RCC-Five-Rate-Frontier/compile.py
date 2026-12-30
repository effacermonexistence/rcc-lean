"""Compile byte-pinned Lean files in a fresh output directory."""
import json,re,os,subprocess as sp,sys,shutil,hashlib
from pathlib import Path
root=Path(__file__).resolve().parent
def sha(x):return hashlib.sha256(x.read_bytes()).hexdigest()
def run(b,name,text=None,negative=False):
    if text is not None:(b/(name+'.lean')).write_text(text)
    r=sp.run(['lean','-DwarningAsError=true','-DmaxHeartbeats=3200000','-o',name+'.olean',name+'.lean'],env=dict(os.environ,LEAN_PATH=str(b)),cwd=b,text=True,capture_output=True)
    log=r.stdout+r.stderr
    if not negative:assert not r.returncode and 'sorryAx' not in log and 'error:' not in log,(name,log[-1000:])
    else:assert r.returncode and 'error:' in log
    return log
def order(folder):
    files={f.stem:f for f in (root/folder).glob('*.lean')}
    done={}
    def visit(m):
        if m in done or m not in files:return
        for k in re.findall(r'^import (\w+)',files[m].read_text(),re.M):visit(k)
        done[m]=files[m]
    for m in sorted(files):visit(m)
    return done
def build(b,folder):
    paths=order(folder)
    if folder=='base':
        v=sp.check_output(['lean','--version'],text=True);print(v.strip(),flush=True)
        assert 'version 4.19.0,' in v
        base=json.loads((root/'BASE.json').read_text())['modules']
        assert set(paths)==set(base)
    for name,path in paths.items():
        if folder=='base':assert sha(path)==base[name]['sha256']
        clean=re.sub(r'/-.*?-/|--[^\n]*','',path.read_text(),flags=re.S)
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|run_cmd|implemented_by|extern|opaque|partial)\b',clean),name
        shutil.copyfile(path,b/path.name)
        s=run(b,name)
        print('PASS',name,sha(path),flush=True)
        if s:print(s,end='')
if __name__=='__main__':
    assert __debug__
    b=Path(sys.argv[1]).resolve();b.mkdir()
    build(b,'base')

