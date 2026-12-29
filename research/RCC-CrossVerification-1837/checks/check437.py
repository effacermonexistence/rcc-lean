"""Cross-check on Lean 4.37.1. See REPRODUCE.md for the native and local-grouped environments."""
from index import base as a,hashfile
import sys,os,subprocess as sp,json,shutil,zipfile
from pathlib import Path
assert __debug__
out=Path(sys.argv[1]).resolve();out.mkdir()
local='--grouped' in sys.argv
lean=shutil.which('lean')
ver=sp.check_output([lean,'--version'],text=True).strip()
assert 'version 4.37.1,' in ver and '6be762c4573d' in ver
print(ver,flush=True)
with zipfile.ZipFile(a/'reference/rcc-lean-1.8.0.zip') as z:
 assert hashfile(a/'reference/rcc-lean-1.8.0.zip')=='6d58de37ed7113e2468d3ff82089217006072f63d2019f52e6d397b31143c1ff'
 z.extractall(out)
src=out/'rcc-lean-1.8.0'
sp.run([sys.executable,'-B',str(a/'checks/port.py'),str(a/'original/Selector.lean'),str(out)],check=True)
cmd=[sys.executable,'-B',str(a/'checks/assemble437.py'),str(src),str(out)]
if local:cmd+=['--grouped']
sp.run(cmd,check=True)
env=dict(os.environ,LEAN_PATH=str(out)+os.pathsep+os.environ['LEAN_PATH'])
setup=None
if local:
 dep=Path(os.environ['GROUP_DIR'])
 arts=Path(os.environ['MATH_ARTS']).read_text()
 pins=json.loads((src/'endogenous/evidence/joint.json').read_text())['local_grouped_olean_inputs']
 for n,h in pins.items():assert hashfile(dep/(n+'.olean'))==h
 assert len(json.loads(arts))==3905
 print('Public hashes of grouped dependency roots matched:',len(pins),flush=True)
 print('Grouped assembly; pinned Mathlib cache and 2 extra modules. Not a new build of Matveev.')
modules='RateCore Transfer17 Transfer18 Independent Bridge RunBound Stretch FiniteTables Numeric Series VerifiedRate Joint Phase Physical Risk Transitive18 Weighted Reserve EndToEnd Index437'.split()
if local:modules[12:12]=['Mathlib.Analysis.SumOverResidueClass','Mathlib.Analysis.PSeries']
for i,n in enumerate(modules):
 rel=Path(n.replace('.','/')+'.lean')
 f=out/rel
 if n.startswith('Mathlib.'):
    p=Path(os.environ['MATH_DIR'])/rel
    assert hashfile(p)==json.loads((src/'sustainable/evidence/analytic.json').read_text())['local_extra_modules'][n]
    f.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,f)
 flags=['-DmaxHeartbeats=1600000']
 if i>=8:
    flags+=['-j3','-DmaxSynthPendingDepth=3','-DrelaxedAutoImplicit=false']
    if local:
        setup=out/(n+'.setup.json')
        setup.write_text('{"name":"'+n+'","plugins":[],"options":{},"dynlibs":[],"isModule":true,"importArts":'+arts+'}')
        flags+=['--setup',str(setup)]
 t=sp.run([lean,*flags,'-o',str(rel.with_suffix('.olean')),str(rel)],cwd=out,env=env,text=True,stdout=sp.PIPE,stderr=sp.STDOUT)
 log=t.stdout;(out/(n+'.log')).write_text(log)
 print(n,'exit',t.returncode,'warnings',log.count('warning:'),'sha256',hashfile(f),flush=True)
 if t.returncode or 'error:' in log or 'sorryAx' in log or 'declaration uses' in log:raise SystemExit(log[-1600:])
sp.run(cmd+['--report'],check=True)
print('PASS 4.37.1', 'grouped' if local else 'native')
