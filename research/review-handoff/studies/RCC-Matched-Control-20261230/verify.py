"""Offline receipt/analytic cross-check. Does not import or run any solver."""
import hashlib, json,csv,sys,re
from pathlib import Path
from collections import Counter
if not __debug__:raise SystemExit("Run without -O")
here=Path(__file__).resolve().parent
data=(Path(sys.argv[1]).resolve() if len(sys.argv)>1 else here)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def check(cond,what):
    if not cond:raise ValueError(str(what))
for name in ('CONTRACT.sha256','ADDENDUM.sha256','pinned.sha','SHA256SUMS.txt'):
    p=here/name
    if name=='SHA256SUMS.txt' and not p.exists():
        if '--no-manifest' in sys.argv:continue
        raise ValueError('missing '+name)
    for line in p.read_text().splitlines():
        h,n=line.split('  ',1);check(sha(here/n)==h,n)
base=data/'results';mdp=data/'supplement'
def read(p):return json.loads(p.read_text())
def table(p):return list(csv.DictReader(p.read_text().splitlines()))
def t(x):
    assert x in ('True','False')
    return x=='True'
a,b,c=table(base/'A.csv'),table(base/'B.csv'),table(mdp/'B-all.csv')
assert [len(a),len(b),len(c)]==[256,128,384]
assert sha(base/'B.csv')==read(mdp/'summary.json')['baseline_sha256']
for p in ['B.csv','summary.json']:
    assert sha(base/p) in (here/'ADDENDUM.md').read_text()
for p in ['A.csv','B.csv','lab-inputs.json','plants.json','lab-results.json','witnesses.json','summary.json']:
    assert read(base/p)==read(here/'results'/p) if p.endswith('.json') else sha(base/p)==sha(here/'results'/p)
lab=read(base/'lab-results.json')
inputs=read(base/'lab-inputs.json')
assert len(lab)==1026 and set(inputs)==set(lab)
for x in (here/'examples').glob('*.json'):check(read(x)==inputs[x.stem],x)
sat=read(base/'sat.json'); assert len(sat['queries'])==1152
assert set(sat['queries'].values())==set(sat['results']) and len(sat['results'])==448
for k,v in sat['results'].items():
    f=base/'cnf'/(k+'.cnf')
    assert sha(f)==k
    n,vcount=map(int,f.read_text().splitlines()[0].split()[2:])
    clauses=[[int(i) for i in row.split()[:-1]] for row in f.read_text().splitlines()[1:]]
    assert len(clauses)==vcount and all(1<=abs(z)<=n for row in clauses for z in row)
    # These special CNFs have at most 9 variables. Exhaust over all assignments, no SAT dependencies.
    assert n<=9
    def holds(v):
        return all(any(((v>>(abs(x)-1))&1)==(x>0) for x in row) for row in clauses)
    feasible=any(holds(i) for i in range(1<<n))
    check(feasible==v['z3']==v['glucose41']==(v['z3_raw'].splitlines()[0]=='s SATISFIABLE'),k)
def response(key):return sat['results'][sat['queries'][key]]['z3']
def predA(row):
    i=int(row['id']); x=i>>5; y=(i>>2)&7; sensor=i&2; public=i&1
    full=bool(x and y)
    zero=full and bool(public or (x&y))
    one=full and bool(zero or sensor)
    return full,zero,one
for i,row in enumerate(a):
    assert int(row['id'])==i and row['first']=='1'
    full,zero,one=predA(row)
    k=f'A{i}'
    assert lab[k]['minK']==(1 if zero else 2 if one else None) and lab[k]['firstK']==1
    assert full==(lab[k+'F']['minK'] in [1,2])
    for flag,tag,name in zip([full,zero,one],'F01',['perfect_state','zero_bits','one_bit']):
        check(all(t(row[name+'_'+s])==flag for s in ['lab','z3','glucose41']) and response(k+tag)==flag,k+tag)
def predB(i):
    local=not(i&10)
    quiet=local and (not i&1 or (i>=64 and not i&4))
    return local,quiet,quiet and not ((i&17)==17)
tbl={(int(r['cfg']),r['contract']):r for r in c}
for i,row in enumerate(b):
    assert int(row['id'])==i
    k=f'B{i}'
    assert t(row['lab_without_stop_monitor'])==(lab[k+'raw']['minK']==1)==((i&17)!=17)
    for tag,flag in zip('MQE',predB(i)):
        check(response(k+tag)==flag and (lab[k+tag]['minK']==1)==flag,k+tag)
        check(all(t(row[tag+'_'+s])==flag for s in ['lab','z3','glucose41','tlc']),k+tag)
        check(all(int(tbl[i,tag][s+'_bad'])==int(not flag) for s in ['lab','z3','glucose41','tlc','prism','storm']),k+tag)
assert lab['C0']['minK']==lab['C32']['minK']==1
assert 'No error has been found' in (base/'ProgressFALSE.log').read_text()
assert 'Temporal property Live was violated' in (base/'ProgressTRUE.log').read_text()
assert 'Back to state 1' in (base/'ProgressTRUE.log').read_text()
assert 'No error has been found' in (base/'LocalHalt.log').read_text()
assert 'Invariant Quiescent is violated' in (base/'Quiescent.log').read_text()
assert len(re.findall(r'^State \d+:',(base/'Reach.dump').read_text(),re.M))==908
assert read(base/'summary.json')['A_disagreements']==read(base/'summary.json')['B_disagreements']==0
assert read(mdp/'summary.json')['disagreements']==0
print('PASS: primary files match, all 448 CNFs enumerated independently (<=9 variables), 768 A + 384 B decisions agree with closed forms; 384 B checks include PRISM and Storm. C safety, progress pass and lasso confirmed.')
