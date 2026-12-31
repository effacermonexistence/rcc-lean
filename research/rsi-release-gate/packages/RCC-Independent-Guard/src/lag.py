"""Synthesize W=5 and challenge W=4,5 with a single prescribed delayed sensor trace.
The actual downstream busy flag here belongs to the plant MODEL, not a physical sensor.
"""
from pathlib import Path
import tempfile,os,sys,subprocess as sp,shutil,json
import exercise as ex
from netlist import synth_table,check,load
ROOT=Path(__file__).resolve().parents[1]
def main(rom4,out):
    os.umask(0o077)
    out.mkdir(0o700)
    (out/'rtl').mkdir()
    shutil.copyfile(ROOT/'rtl/guard.v',out/'rtl/guard.v')
    for top,stem in [('guard_step','step'),('independent_guard','sequential')]:
        cmd=f'read_verilog rtl/guard.v; chparam -set WAIT_TICKS 5 {top}; synth -top {top} -noabc; check -assert; write_json {stem}.json'
        r=sp.run([os.getenv('YOSYS','yowasp-yosys'),'-Q','-T','-p',cmd],cwd=out,stdout=sp.PIPE,stderr=sp.STDOUT,timeout=70)
        (out/(stem+'.log')).write_bytes(r.stdout)
        check(r.returncode==0)
    data,stats=synth_table(out,5)
    rom5=out/'guard5.bin';rom5.write_bytes(data)
    start=ex.utc();events={}
    with tempfile.TemporaryDirectory(prefix='rcc-delay-',dir='/private/tmp') as t:
        t=Path(t);exe=t/'gpu'
        cmd='xcrun clang -O2 -arch arm64 -fobjc-arc -Wall -Wextra -Werror -framework Foundation -framework Metal'.split()
        sp.run(cmd+['src/device.m','-o',exe],cwd=ROOT,env=dict(os.environ,CLANG_MODULE_CACHE_PATH=str(t/'modules')),check=True,timeout=90)
        for repetition in range(2):
            for lag in (0,1):
                # t=1,2,3 granted; only t3 spawns a hidden job; retirement t4,
                # modeled busy t8,t9. No more trusted renewals.
                vec=[6 if 8<=i-lag<=9 else 102 for i in range(1,17)]
                for w,rom in [(4,rom4),(5,rom5)]:
                    name='lag%d-w%d-run%d'%(lag,w,repetition)
                    events[name]=ex.one(exe,t,rom,name,65535,vec,False,0,out)
        sources=['src/agent.py','src/device.m','src/cut.metal','src/lag.py','src/exercise.py']
        meta=dict(start=start,end=ex.utc(),binary=ex.sha(exe),rom4=ex.sha(rom4),rom5=ex.sha(rom5),table=stats,
                  sources={n:ex.sha(ROOT/n) for n in sources})
        (out/'run.json').write_text(json.dumps(dict(metadata=meta,events=events),indent=2)+'\n')
if __name__=='__main__':main(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve())
