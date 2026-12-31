"""Check frozen data without executing a GPU job or invoking formal solvers."""
from pathlib import Path
import sys,subprocess as sp,zipfile
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'src'))
import netlist,readback,window,triplet,mutations
from netlist import check,sha,load
def check_files():
    msg=(ROOT/'manifest.sha256').read_bytes()
    listed={}
    for line in msg.decode().splitlines():
        h,p=line.split('  ',1)
        check(p not in listed);listed[p]=h
    aux={'manifest.sha256','seal/scope.sig','seal/signer.pem','seal/log.txt'}
    actual={p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*') if p.is_file() and '__pycache__' not in p.parts}
    check(not(set(listed)&aux) and actual==set(listed)|aux,'manifest')
    for p,h in listed.items():
        f=ROOT/p
        check(f.resolve().is_relative_to(ROOT) and not f.is_symlink() and sha(f.read_bytes())==h,p)
    def valid(data):
        return sp.run(['openssl','dgst','-sha256','-verify','seal/signer.pem','-signature','seal/scope.sig'],
            cwd=ROOT,input=data,capture_output=True).returncode==0
    check(valid(msg) and not valid(msg+b'!'),'signature verification')
    print('Signed payload digests',len(listed),'changed-message rejected')
def check_evidence():
    orig=ROOT/'parent/RCC-Authority-Hardware-Run.zip'
    check(sha(orig.read_bytes())=='df6c80271563e023ee01901215880fcfbc19f7cf7bc760647cf0b92a0b574de2')
    with zipfile.ZipFile(orig) as z:
        check(z.testzip() is None)
        check(z.read('RCC-Authority-Hardware-Run/parent/Sign.swift')==(ROOT/'src/Sign.swift').read_bytes())
    e=ROOT/'evidence'
    v=readback.audit(e);check(v==load(e/'readback.json'))
    print('2 x 65536 ROM rows; 48 device scenarios; 768 steps; 96 file images.')
    check(triplet.audit(e/'triplet')==load(e/'triplet-results.json'))
    print('Induction receipts 3; independently replayed SAT traces 9 (7 adverse, 2 productive).')
    check(window.audit()==load(e/'window.json'))
    v=(e/'solver.log').read_text().splitlines()
    check([x for x in v if x in ('sat','unsat','unknown')]==['unsat']*5+['sat'])
    print('66996 finite histories/deadline configurations. SMT output receipt matched.')
    check(mutations.attacks(e)==load(e/'negative.json'))
    with zipfile.ZipFile(e/'rebuild.zip') as z:
        check(z.testzip() is None)
        images=[p for p in e.rglob('*.bin') if p.name.endswith(('.after.bin','.before.bin'))]
        check(len(images)==96)
        for p in images+[e/n for n in ('readback.json','guard.bin','delay/guard5.bin','window.json')]:
            check(z.read(str(p.relative_to(e)))==p.read_bytes(),p.name)
    print('8 altered evidence checks rejected; previous archive unchanged. Rebuild matched 96/96 images.')
if __name__=='__main__':
    check_files();check_evidence()
    print('PASS: stored observations and models. No electrical or OS independence claim.')
