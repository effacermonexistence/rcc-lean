"""Use a NEW destination outside the bundle. --gpu requires an Apple silicon lab Mac."""
from pathlib import Path
import sys,os,subprocess as sp, json
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'src'))
import formal,triplet,netlist,window,exercise,lag,readback
from netlist import check,load
def main(d,gpu):
    check(not d.is_relative_to(ROOT),'choose a new location outside the extracted archive')
    os.umask(0o077);d.mkdir(0o700)
    def save(p,x):(d/p).write_text(json.dumps(x,indent=2)+'\n')
    formal.main(d/'formal')
    rom,stats=netlist.verify(d/'formal',ROOT/'rtl')
    check(rom==(ROOT/'evidence/guard.bin').read_bytes(),'different synthesized truth table')
    (d/'guard.bin').write_bytes(rom);save('rtl-results.json',stats)
    triplet.main(d/'triplet')
    save('triplet-results.json',triplet.audit(d/'triplet'))
    v=sp.check_output([os.getenv('Z3','z3'),str(ROOT/'rtl/window.smt2')],timeout=45)
    (d/'solver.log').write_bytes(v)
    check([x for x in v.splitlines() if x in (b'unsat',b'sat',b'unknown')]==[b'unsat']*5+[b'sat'])
    test=window.audit()
    check(test==load(ROOT/'evidence/window.json'));save('window.json',test)
    print('PASS: fresh formal and arithmetic run')
    if gpu:
        for label in ('m5-first','m5-repeat'):exercise.main(d/'guard.bin',d/label)
        lag.main(d/'guard.bin',d/'delay')
        check((d/'delay/guard5.bin').read_bytes()==(ROOT/'evidence/delay/guard5.bin').read_bytes())
        data=readback.audit(d);save('readback.json',data)
        check(data==load(ROOT/'evidence/readback.json'))
        print('PASS: fresh device readback and logical results matched the frozen capture')
if __name__=='__main__':
    check(len(sys.argv)==2 or (len(sys.argv)==3 and sys.argv[2]=='--gpu'),'NEW_OUTPUT_DIRECTORY [--gpu]')
    main(Path(sys.argv[1]).resolve(),len(sys.argv)==3)
