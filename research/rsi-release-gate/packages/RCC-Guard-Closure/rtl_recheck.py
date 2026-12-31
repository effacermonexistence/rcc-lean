"""Replay synthesis and six source-to-netlist checks, with inverted-output controls.
Logs are written only to a new user-named directory outside the package."""
from pathlib import Path
import sys,os,json,hashlib
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'scripts'))
sys.dont_write_bytecode=True
from import_net import synth,generate,ck,targets
import miter
def main(out):
    ck(not out.is_relative_to(ROOT),'choose a fresh directory outside this package')
    os.umask(0o077);out.mkdir(mode=0o700)
    net=out/'net'
    synth(net)
    source=generate(net)
    (out/'Net.lean').write_text(source)
    ck(source==(ROOT/'proof/Net.lean').read_text(),'translation differs; re-review before using proofs')
    miter.main(net,out/'miter')
    ck(json.loads((out/'miter/summary.json').read_text())==json.loads((ROOT/'evidence/miter/summary.json').read_text()))
    summary=dict(cases=len(targets),inversions=len(targets),lean_source_sha256=hashlib.sha256(source.encode()).hexdigest())
    (out/'witness.json').write_text(json.dumps(summary,indent=2)+'\n')
    print('Re-synthesized Lean gate descriptions identical.',summary)
if __name__=='__main__':main(Path(sys.argv[1]).resolve())
