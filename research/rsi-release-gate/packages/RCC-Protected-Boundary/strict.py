"""Second route: flatten all proof modules in order; no project .olean is imported.
lean --trust=0 audits a single temporary unit, with its own directory and import path."""
from pathlib import Path
import json,os,re,shutil,subprocess as sp,sys,tempfile
from recheck import inventory,MODULES,HERE,h,check,now
def strict():
    binary=shutil.which(os.environ.get('LEAN','lean'))
    check(binary,'set LEAN to lean 4.19.0')
    db,_=inventory()
    unit='import Std\n'
    for m in MODULES:
        s=(HERE/'proof'/(m+'.lean')).read_text()
        unit+='\n-- '+m+'.lean\n'+re.sub(r'^import .*$','',s,flags=re.M)+'\n'
    unit+=''.join('#print axioms '+n+'\n' for n in db)
    with tempfile.TemporaryDirectory(prefix='guard-strict-') as tmp:
        d=Path(tmp)
        shutil.copyfile(HERE/'lean-toolchain',d/'lean-toolchain')
        (d/'Combined.lean').write_text(unit)
        env=dict(os.environ,LEAN_PATH=tmp)
        env.pop('LEAN_SYSROOT',None)
        start=now()
        cmd=['--trust=0','-j2','-DwarningAsError=true','Combined.lean']
        proc=sp.run([binary,*cmd],cwd=d,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,timeout=300)
        check(proc.returncode==0,proc.stdout[:1200])
        check(proc.stdout==(HERE/'logs/Dependencies.log').read_bytes(),'different dependencies')
        return dict(start=start,end=now(),command=['lean']+cmd,exit=proc.returncode,
                    source_sha256=h(unit.encode()),audit_sha256=h(proc.stdout),declarations=len(db))
if __name__=='__main__':print(json.dumps(strict(),indent=2))
