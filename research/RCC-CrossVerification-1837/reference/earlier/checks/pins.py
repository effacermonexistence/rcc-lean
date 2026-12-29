"""Reconstruct both analytic assemblies; match to historical logged build hashes, not a new 4.37 compiler."""
from pathlib import Path
import sys,json,re,hashlib,subprocess as sp
assert __debug__
ev=Path(__file__).resolve().parents[1]/'evidence'
repo=Path(sys.argv[1]).resolve()
target='573500af82302f4cf9cb842994eca4438d4d2f4d'
if (repo/".git").exists(): assert sp.check_output(['git','rev-parse','HEAD'],cwd=repo).decode().strip()==target
def read(p):return json.loads(p.read_text())
def sha(x):return hashlib.sha256(x).hexdigest()
assert sha((repo/'SHA256SUMS.txt').read_bytes())=='4aee26aa37b78e3b469bb555c08a84718ce2e60f28be4855154607d7ebdffe7c'
for line in (repo/'SHA256SUMS.txt').read_text().splitlines():
    h,p=line.split(maxsplit=1)
    assert sha((repo/p).read_bytes())==h
for id in ('52494031201','52494032323'):
    j=read(ev/('ci-'+id+'.json'))
    assert j['conclusion']=='success' and j['head']==target
print('Release target',target,'source manifest verified; CI metadata for both jobs matches')
sys.path.insert(0,str(repo/'sustainable'))
from transport import inputs
analytic=read(repo/'sustainable/evidence/analytic.json')
allowed={'propext','Classical.choice','Quot.sound'}
for k,log in [('native',(ev/'ci437.txt').read_text()),('grouped',(repo/'sustainable/evidence/analytic.txt').read_text())]:
    assemblies=inputs(k=='native')
    d={n:sha(src.encode()) for n,src in assemblies.items()}
    assert d==analytic['assemblies'][k] and len(d)==11
    assert d==dict(re.findall('CHECK (\w+) ([0-9a-f]{64})',log))
    assert 'PASS: RCC18 calendar equivalence' in log
    for n,src in assemblies.items():
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_cmd|run_tac|implemented_by|extern)\b',re.sub(r'/-.*?-/|--[^\n]*','',src,flags=re.S))
    print(k,'11 source assemblies reconstructed; all hashes match stored transcript. Not a new compilation.')
a=analytic['joint_import_axioms']
assert len(a)==47 and all(set(v)<=allowed for v in a.values())
print('v1.8 historic analytic/transferred joint axiom records:',len(a),'allowed subset; new analytic-only:',len(analytic['analytic_declarations']))
if len(sys.argv)>2:
    exp=Path(sys.argv[2])
    for name,file in [('axioms','axioms'),('graph','graph'),('controls','rejections')]:
        assert read(exp/('sustain-'+name+'.json'))==read(repo/'sustainable/evidence'/(file+'.json'))
    ab=read(exp/'sustain-axioms.json')
    assert len(ab)==797 and all(set(v)<=allowed for v in ab.values())
    print('Fresh 4.19 stock: graph, axiom map, v1.8 rejection diagnostics match; declarations',len(ab),'empty deps',sum(not v for v in ab.values()))
    checks=0
    for f in sorted(exp.glob('*controls*.json')):
        x=read(f);checks+=len(x)
        assert all('type mismatch' in str(y) for y in (x if type(x)==list else x.values()))
    assert checks==125
    print('stock archived pairs',checks,'+ one separate Works arithmetic rejection (verify.py)')
