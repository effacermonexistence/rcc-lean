"""Optional combined proof check. No access to the parent required after packaging."""
import hashlib, json, subprocess as sub, re, os, sys, tempfile
from pathlib import Path
def require(ok):
    if not ok:raise ValueError('combined source or dependency mismatch')
here=Path(__file__).resolve().parent
def recover(parent):
    cur=json.loads((here/'evidence/index.json').read_text())
    added={q:v for q,v in cur.items() if v['new']}
    assert len(added)==183
    dig=json.loads((here/'ORIGINS.json').read_text())['files']
    for f in ('FullChain.lean','chain-axioms.log'):
        require(hashlib.sha256((parent/f).read_bytes()).hexdigest()==dig[f])
    s=(parent/'FullChain.lean').read_text()
    names=re.findall(r'^#print axioms (.*)$',s,re.M)
    require(len(names)==1414 and not(set(names)&set(added)))
    pre=s[:s.index('#print axioms ')]
    pieces=[pre]
    order=re.search("^order='([^']+)'",(here/'verify.py').read_text(),re.M)[1].split()
    for m in order[13:]:
        f=m+'.lean'
        z=(here/'proof'/f).read_text()
        pieces.append('\n-- source: '+f+'\n'+re.sub(r'^import .*$','',z,flags=re.M)+'\n')
    pieces.append('\n'+''.join('#print axioms '+q+'\n' for q in names+list(added)))
    return ''.join(pieces).encode()
def run():
    src=(here/'FullChain.lean').read_bytes()
    if sys.argv[1:]:require(src==recover(Path(sys.argv[1]).resolve()))
    expected=(here/'chain-axioms.log').read_text()
    with tempfile.TemporaryDirectory() as loc:
        p=Path(loc)
        (p/'FullChain.lean').write_bytes(src)
        env=dict(os.environ,LEAN_PATH=loc)
        for k in ['LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(k,None)
        cmd=['lean','--trust=0','-DwarningAsError=true','FullChain.lean']
        version=sub.check_output(['lean','--version'],env=env,cwd=p).decode().strip()
        require('version 4.19.0,' in version)
        r=sub.run(cmd,env=env,cwd=p,capture_output=True,timeout=1300)
        if r.returncode or r.stderr:
            print((r.stdout+r.stderr).decode()[:1200])
            raise ValueError('compilation')
        require(r.stdout.decode()==expected)
    names=re.findall(r"^'([^']+)' ",expected,re.M)
    require(len(names)==len(set(names))==1597)
    require(len(re.findall(rb'^(?:theorem|lemma) ',src,re.M))==917)
    print(version)
    print('Full chain PASS | 128 modules flattened | 799 + 118 = 917 statements | 1597 matching axiom reports')
    print('FullChain.lean SHA-256:',hashlib.sha256(src).hexdigest())
if __name__=='__main__':run()
