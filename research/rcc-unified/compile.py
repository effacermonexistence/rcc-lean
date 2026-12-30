from pathlib import Path
import shutil,os,subprocess,sys,re
out=Path('out').resolve()
out.mkdir(exist_ok=True)
seen=set()
def build(name):
 if name in seen:return
 seen.add(name)
 p=Path('src',name+'.lean')
 for i in re.findall(r'^import (\w+)',p.read_text(),re.M):
    if i not in ('Init','Std','Lean'):build(i)
 subprocess.run(['lean','-DwarningAsError=true','-DmaxHeartbeats=3200000','-o',str(out/(name+'.olean')),str(p)],env=dict(os.environ,LEAN_PATH=str(out)),check=True)
 print('OK',name,flush=True)
build('All')
