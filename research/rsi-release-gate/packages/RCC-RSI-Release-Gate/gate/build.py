"""Build once for a trusted runner. No binary artifacts distributed."""
from pathlib import Path
import json,sys,os,shutil,tempfile
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import rcc, recheck, strict, verify_all
from recheck import HERE,check,h
def seal(build):
    files={f.name:h(f.read_bytes()) for f in sorted(build.glob('*.olean'))}
    check(set(files)=={m+'.olean' for m in recheck.MODULES},'module set')
    meta=dict(version='4.19.0',modules=files,
              sources={p.name:h(p.read_bytes()) for p in sorted((HERE/'proof').glob('*.lean'))},
              compiler=h(Path(rcc.leanexe()).resolve().read_bytes()),
              entry=h((HERE/'gate/Decide.lean').read_bytes()),adapter=h((HERE/'gate/rcc.py').read_bytes()))
    with (build/'build.json').open('x') as f:json.dump(meta,f,indent=2)
    return rcc.fingerprint(build)
def main(root):
    os.umask(0o077)
    check(not root.is_relative_to(HERE),'choose a new external build path')
    verify_all.compare()
    root.mkdir(mode=0o700);log=root/'audit';log.mkdir()
    with tempfile.TemporaryDirectory(prefix='rcc-build-') as tmp:
        d=Path(tmp)
        stats,db=recheck.run(d,log)
        for name,data in [('SUMMARY',stats),('INDEX',db)]:
            check(data==json.loads((HERE/'logs'/(name+'.json')).read_text()),name)
        s=strict.strict()
        ref=json.loads((HERE/'logs/STRICT.json').read_text())
        check(all(s[k]==ref[k] for k in ('source_sha256','audit_sha256','exit','declarations')),'strict')
        for m in recheck.MODULES:shutil.copyfile(d/(m+'.olean'),root/(m+'.olean'))
    verify_all.compare()
    print('Trusted-build fingerprint (pin outside candidate authority):',seal(root))
if __name__=='__main__':main(Path(sys.argv[1]).resolve())
