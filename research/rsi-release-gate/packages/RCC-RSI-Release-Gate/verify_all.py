"""Portable evidence replay by default. --mac-lab additionally runs the local
synthetic Seatbelt, native-pipe and Metal fixtures in private scratch space."""
from pathlib import Path
import sys,tempfile,hashlib,os,json,argparse
sys.dont_write_bytecode=True
import recheck,strict,layout_check
from recheck import HERE,check,h
from lab import run as lab_run

def compare():
    manifest=HERE/'SHA256SUMS.txt'
    pairs=[s.split('  ',1) for s in manifest.read_text().splitlines()]
    all_files={str(p.relative_to(HERE)) for p in HERE.rglob('*') if p.is_file() and '__pycache__' not in p.parts}
    check(len(pairs)==len(all_files)-1 and {s for _,s in pairs}==all_files-{'SHA256SUMS.txt'},'inventory')
    for sha,p in pairs:
        f=HERE/p
        check(not f.is_symlink() and f.resolve().is_relative_to(HERE) and h(f.read_bytes())==sha,p)
    print('File inventory and '+str(len(pairs))+' hashes match.',flush=True)

def main(fresh):
    compare()
    with tempfile.TemporaryDirectory(prefix='rcc-boundary-replay-') as tmp:
        d=Path(tmp);buf=d/'work';buf.mkdir();log=d/'log';log.mkdir()
        stats,db=recheck.run(buf,log)
        check(db==json.loads((HERE/'logs/INDEX.json').read_text()),'index')
        check(stats==json.loads((HERE/'logs/SUMMARY.json').read_text()),'summary')
        for k in ('isolated','unavoidable'):
            layout_check.run(HERE/'configurations'/(k+'.json'),d/k,buf)
            for f in ('SuppliedMap.lean','result.json'):
                check((d/k/f).read_bytes()==(HERE/'evidence'/k/f).read_bytes(),'map '+k)
        sys.path.insert(0,str(HERE/'gate'))
        import build as gate_build, replay as gate_replay
        engine=gate_build.seal(buf)
        print('Local, independently built staging engine:',engine,flush=True)
        gate_replay.rerun(buf,d/'new-lab')
        import sequence
        old=json.loads((HERE/'evidence/gate/series.json').read_text())
        current=sequence.run(buf,d/'series.json')
        check(all(current[k]==old[k] for k in ('steps','lab_reports','lab_cap','halt_seen')),'series')

        import intake_test
        ref=json.loads((HERE/'review/intake.json').read_text())
        new=intake_test.exercise(buf,d/'intake.json')
        check(all(ref[k]==new[k] for k in ('origin','real_device','denials','matching_case')),'intake')
        if fresh:
            lab_run.capture(d/'mac',buf)
            def tr(p):return json.loads((p/'capture.json').read_text())['trials']
            check(tr(d/'mac')==tr(HERE/'evidence/mac'),'mac trial differences')
            print('Fresh local lab data match both controls and mediated readbacks.',flush=True)
            import verify_capture
            check(verify_capture.repeat(d/'new-native',(log/'observed.bin').read_bytes())==stats['cross'],'fresh host observations')
        else:print('Recorded lab and broker replay only. No new OS isolation test.',flush=True)
    a=strict.strict()
    prior=json.loads((HERE/'logs/STRICT.json').read_text())
    check(all(a[k]==prior[k] for k in ('source_sha256','audit_sha256','exit','declarations')),'strict')
    print(json.dumps(a,indent=2))
    compare()
    print('PASS: captured observables, formal models and conditional bridges only.')
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--mac-lab',action='store_true')
    main(ap.parse_args().mac_lab)
