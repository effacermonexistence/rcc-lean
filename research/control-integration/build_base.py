"""Compile byte-identified original and inherited modules, without regenerating Audit.lean."""
from pathlib import Path
import sys,hashlib,os,json,re,subprocess as sp,shutil,zipfile
HERE=Path(__file__).resolve().parent
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def checkroot(root):
 t=root/'RCC-0.7.zip'
 assert digest(t)=='fafdf9672809f4e499a2cff2d3ba472c213624f2c6e8b9b7a08ae0bded13e19e' and t.stat().st_size==43553
 with zipfile.ZipFile(t) as z:
  assert z.testzip()==None and len(z.namelist())==42
  for k in z.namelist():assert z.read(k)==(root/'original'/k).read_bytes()
 names=set()
 for l in (root/'original/SHA256SUMS').read_text().splitlines():
  h,f=l.split(None,1);names.add(f);assert digest(root/'original'/f)==h
 assert len(names)==41
def stage(build,log,path):
 s=path.read_text();clean=re.sub(r'/-.*?-/|--[^\n]*','',s,flags=re.S)
 assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|run_cmd|implemented_by|extern|opaque|partial)\b',clean),path
 shutil.copyfile(path,build/path.name)
 r=sp.run(['lean','-DwarningAsError=true','-DmaxHeartbeats=2600000','-o',path.stem+'.olean',path.name],cwd=build,capture_output=True,text=True,env=dict(os.environ,LEAN_PATH=str(build)))
 (log/(path.stem+'.log')).write_text(r.stdout+r.stderr)
 if r.returncode or 'sorryAx' in r.stdout:raise ValueError((path.name,r.stdout[-1100:],r.stderr[-300:]))
 print('PASS',path.name,digest(path),flush=True)
def main(build,log):
 assert __debug__
 checkroot(HERE);build.mkdir();log.mkdir()
 v=sp.check_output(['lean','--version'],text=True).strip();assert 'version 4.19.0,' in v
 print(v,flush=True)
 modules='Renewal Coalitions MetaAudit Foundations Dynamics Unified Limits Example Audit'.split()
 assert set(modules)=={p.stem for p in (HERE/'original').glob('*.lean')}
 for m in modules:stage(build,log,HERE/'original'/(m+'.lean'))
 assert (log/'Audit.log').read_bytes()==(HERE/'original/ax.log').read_bytes()
 files=json.loads((HERE/'inherited/inputs.json').read_text())
 assert len(files)==62 and set(files)=={p.stem for p in (HERE/'inherited').glob('*.lean')}
 for m,data in files.items():
  f=HERE/'inherited'/(m+'.lean')
  assert digest(f)==data['sha256']
  stage(build,log,f)
if __name__=='__main__':main(*(Path(x).resolve() for x in sys.argv[1:]))
