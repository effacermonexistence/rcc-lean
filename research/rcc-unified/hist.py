import pathlib,subprocess,os,re,shutil
P=pathlib.Path
s=P('historical');s.mkdir(exist_ok=True)
o=P('out/hist').resolve();o.mkdir(exist_ok=True)
seen=set()
def build(n):
 if n in seen:return
 seen.add(n)
 f=s/(n+'.lean')
 for i in re.findall('^import (\\w+)',f.read_text(),re.M):
  if i not in ('Std','Init','Lean'):build(i)
 subprocess.run(['lean','-DmaxHeartbeats=3200000','-o',str(o/(n+'.olean')),str(f)],env=dict(os.environ,LEAN_PATH=str(o)),check=True)
 print('OK',n,flush=True)
build('Trade')
build('Decode')
