"""Offline clean reproduction of RCC control integration. Use Python 3.12 and Lean 4.19.0."""
from pathlib import Path
import sys,os,subprocess as sp,shutil,tempfile,json,hashlib
import build_base as b, audit_lean
base=Path(__file__).resolve().parent
def same(a,b):
    assert a.read_bytes()==b.read_bytes(),str(a)
def tree(a,b):
    names=lambda d:{x.relative_to(d) for x in d.rglob('*') if x.is_file()}
    assert names(a)==names(b)
    for p in names(a):same(a/p,b/p)
def command(args,cwd,env,path):
    with path.open('w') as fp:sp.run(args,cwd=cwd,env=env,stdout=fp,stderr=sp.STDOUT,check=True)
def main(out):
    assert __debug__ and sys.version_info[:2]==(3,12),'use CPython 3.12 without -O'
    out.mkdir()
    for row in (base/'FROZEN.sha256').read_text().splitlines():
        h,f=row.split('  ',1)
        assert b.digest(base/f)==h,f
    b.checkroot(base)
    old=out/'reproduction';shutil.copytree(base/'original',old)
    bin=out/'bin';bin.mkdir();(bin/'python').symlink_to(Path(sys.executable).resolve())
    env=dict(os.environ,PATH=str(bin)+':'+os.environ['PATH'],PYTHONDONTWRITEBYTECODE='1',PYTHONHASHSEED='0')
    for k in ('PYTHONPATH','PYTHONOPTIMIZE','LEAN_PATH'):env.pop(k,None)
    command(['bash','reproduce.sh'],old,env,out/'reproduce.log')
    ref=base/'original'
    for z in ('inputs','outputs'):tree(old/z,ref/z)
    for z in ('ax.log','Audit.lean'):same(old/z,ref/z)
    txt=(out/'reproduce.log').read_text()
    assert 'catalogue checks 1694' in txt and 'random checks 640' in txt and txt.count('wrong witness rejected')==5
    command(['python','-B','rcc.py','inputs/cycle.json'],old,env,out/'cli.json')
    assert (out/'cli.json').read_bytes()==(ref/'outputs/cycle.json').read_bytes()+b'\n'
    print('Upstream: reproduce.sh, nine input/output pairs and 24-entry ax.log match; CLI adds LF.',flush=True)
    for name in ('independent','adversary'):
        command(['python','-B',name+'.py'],base,env,out/(name+'.json'))
        same(out/(name+'.json'),base/'evidence'/(name+'.json'))
    command(['python','-B','cases.py',str(out/'fixtures')],base,env,out/'make.log')
    tree(out/'fixtures',base/'fixtures')
    command(['python','-B','test_integration.py',str(out/'scenarios')],base,env,out/'scenarios.log')
    tree(out/'scenarios',base/'evidence/scenarios')
    for f,args in [('two-tests','compare fixtures/adapt.json fixtures/merged.json'),('curve','curve fixtures/cycle-bound.json 2')]:
        command(['python','-B','design.py',*args.split()],base,env,out/(f+'.json'))
        same(out/(f+'.json'),base/'evidence'/(f+'.json'))
    print('Independent engine, adversarial cases, synthesized tables and all finite receipts matched.',flush=True)
    b.main(out/'build',out/'base-logs')
    audit_lean.audit(out/'build',out/'lean')
    for n in ('INDEX.json','AuditAll.log','Statements.log'):same(out/'lean'/n,base/'evidence/lean'/n)
    print('PASS: fresh Lean build, expanded dependency audit, original and new negative controls, finite checks.')
if __name__=='__main__':main(Path(sys.argv[1]).resolve())
