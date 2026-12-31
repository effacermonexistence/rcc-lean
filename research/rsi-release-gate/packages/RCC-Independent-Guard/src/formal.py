"""Run in scratch with pinned tools, read sources only. Usage: python3 -B src/formal.py NEW_DIRECTORY"""
import shutil, subprocess as sp,sys,os,hashlib,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
def check(x,why):
    if not x:raise RuntimeError(why)
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def main(folder):
    folder.mkdir(0o700)
    (folder/'rtl').mkdir()
    sources={}
    for f in ['guard.v','challenge.v']:
        a=ROOT/'rtl'/f;shutil.copyfile(a,folder/'rtl'/f);sources[f]=digest(a)
    tool=os.getenv('YOSYS','yowasp-yosys')
    def run(name,cmd,tag):
        p=sp.run([tool,'-Q','-T','-p',cmd],cwd=folder,stdout=sp.PIPE,stderr=sp.STDOUT,timeout=100)
        (folder/(name+'.log')).write_bytes(p.stdout)
        check(p.returncode==0 and tag.encode() in p.stdout,(name,p.stdout[-460:]))
        print(name,tag,flush=True)
    def synth(top,stem):
        run(stem,f'read_verilog rtl/guard.v; synth -top {top} -noabc; check -assert; write_json {stem}.json','Executing JSON backend')
    synth('guard_step','step');synth('independent_guard','sequential')
    cases=[
      ('safety',0,0,4,'bad','proof'),
      ('lag_compensated',0,1,5,'bad','proof'),
      ('productive',0,0,4,'witness','reach'),
      ('short_wait',0,0,3,'tail_bad','break'),
      ('stale_reading',0,1,4,'tail_bad','break'),
      ('second_path',1,0,4,'late_bad','break'),
      ('two_blind',2,0,4,'tail_bad','break'),
      ('self_renewal',3,0,4,'ttl_bad','break')]
    results=[]
    for name,mut,lag,wait,signal,kind in cases:
        cfg=f'chparam -set MUT {mut} -set LAG {lag} -set WAIT_TICKS {wait} challenge; '
        base='read_verilog rtl/guard.v rtl/challenge.v; '+cfg+'prep -top challenge -flatten; check -assert; '
        if kind=='proof':
            cmd='sat -seq 1 -tempinduct -maxsteps 22 -prove bad 0 -verify'
            tag='Induction step proven: SUCCESS!'
        else:
            # Search, not proof: demand actual predicate = 1 at step 13.
            cmd=f'sat -seq 13 -set-at 13 {signal} 1 -show-inputs -show-outputs -dump_json {name}.json'
            tag='SAT solving finished - model found'
        run(name,base+cmd,tag)
        results.append(dict(name=name,mutation=mut,lag=lag,wait=wait,signal=signal,kind=kind,matched=tag))
    (folder/'results.json').write_text(json.dumps(dict(sources=sources,cases=results),indent=2)+'\n')
if __name__=='__main__':
    os.umask(0o077)
    main(Path(sys.argv[1]).resolve())
