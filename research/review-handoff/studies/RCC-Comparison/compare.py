"""Fixed-width safety-feasibility comparison. No timing or global superiority claim."""
import subprocess as sp, json,hashlib,sys, tempfile,itertools,collections,os
from pathlib import Path
from pysat.solvers import Glucose4
from importlib.metadata import version
here=Path(__file__).resolve().parent
src=Path(sys.argv[1]).resolve()
z3=Path(sys.argv[2]).resolve()
if not __debug__:raise ValueError('assertions required')
def digest(b):return hashlib.sha256(b).hexdigest()
def finite(m,k,first):
    # Input is the already validated, published game table, not arbitrary JSON.
    names=[s['id'] for s in m['states']]
    sensors=[s['sensor'] for s in m['states']]
    safe=[s['safe'] for s in m['states']]
    edges={(x,c,a):out for x,c,a,out in m['rules']}
    index={x:i for i,x in enumerate(names)}
    start=frozenset(index[x] for x in m['initial'])
    clauses=[];vars={}
    def lit(t):return vars.setdefault(t,len(vars)+1)
    def one(xs,guard):
        clauses.append([-guard]+xs)
        for a,b in itertools.combinations(xs,2):clauses.append([-guard,-a,-b])
    todo=[start];seen={start}
    clauses.append([lit(('W',start))])
    for B in todo:
        w=lit(('W',B))
        if not all(safe[x] for x in B):
            clauses.append([-w]);continue
        symbols=list(dict.fromkeys(sensors[x] for x in sorted(B)))
        # More distinct messages than visible symbols at a row cannot help.
        M=min(len(symbols),k)
        for c in m['commands']:
            def enc(s,j):return lit(('E',B,c,s,j))
            def dec(j,a):return lit(('D',B,c,j,a))
            for i,s in enumerate(symbols):
                one([enc(s,j) for j in range(M)],w)
                # Rename message labels in order of first use in this one row only.
                for j in range(i+1,M):clauses.append([-w,-enc(s,j)])
            for j in range(M):one([dec(j,a) for a in m['actions']],w)
            for a in m['actions']:
                eligible=[]
                for s in symbols:
                    outs=[edges[names[x],c,a] for x in sorted(B) if sensors[x]==s]
                    if all(out and all(ok and safe[index[y]] for y,obs,ok in out) for out in outs):
                        eligible.append(s)
                    else:
                        for j in range(M):clauses.append([-w,-enc(s,j),-dec(j,a)])
                if first:continue
                for size in range(1,len(eligible)+1):
                    for group in itertools.combinations(eligible,size):
                        post=collections.defaultdict(set)
                        for x in sorted(B):
                            if sensors[x] in group:
                                for y,obs,ok in edges[names[x],c,a]:post[obs].add(index[y])
                        for Y in post.values():
                            Y=frozenset(Y)
                            if Y not in seen:todo.append(Y);seen.add(Y)
                            if Y==B:continue
                            for j in range(M):
                                # Exact preimage among the eligible symbols; ineligible
                                # symbols were excluded by the preceding clauses.
                                guard=[-enc(s,j) if s in group else enc(s,j) for s in eligible]
                                clauses.append([-w,-dec(j,a)]+guard+[lit(('W',Y))])
    return len(vars),clauses

def verify_assignment(cs,model):
    a=set(model)
    assert all(-v not in a for v in a)
    assert all(any(x in a for x in c) for c in cs)
def check(m,k,first,temp):
    n,cs=finite(m,k,first)
    data=('p cnf %d %d\n'%(n,len(cs))+''.join(' '.join(map(str,c))+' 0\n' for c in cs)).encode()
    temp.write_bytes(data)
    proc=sp.run([z3,'-dimacs',temp],capture_output=True,text=True,timeout=15)
    assert proc.returncode==0 and not proc.stderr, (proc.returncode,proc.stderr)
    rows=proc.stdout.splitlines()
    assert rows[0] in ('s SATISFIABLE','s UNSATISFIABLE'),rows[:1]
    a=rows[0]=='s SATISFIABLE'
    if a:verify_assignment(cs,[int(x) for l in rows if l.startswith('v ') for x in l[2:].split() if x!='0'])
    with Glucose4(bootstrap_with=cs) as g:
        b=g.solve()
        if b:verify_assignment(cs,g.get_model())
    assert a==b
    return dict(k=k,z3=a,glucose41=b,variables=n,clauses=len(cs),sha256=digest(data))
def minK(results,backend):
    return next((i['k'] for i in results if i[backend]),None)
assert digest((src/'lab'/'engine.js').read_bytes())=='5ce8aa7ee9db8d8bd061a499eaac8377136ccb3706af9e2988573472a4d2d1fe'
out=dict(z3=sp.check_output([z3,'--version'],text=True).strip(),pysat=version('python-sat'),
         node=sp.check_output(['node','--version'],text=True).strip(),cases=[])
with tempfile.TemporaryDirectory() as t:
    for f in [*sorted((src/'lab/examples').glob('*.json')),*sorted((src/'integration/models').glob('*.json')),here/'cap.json']:
        m=json.loads(f.read_bytes())
        sat={}
        for field in ['firstK','minK']:
            rows=[check(m,k,field=='firstK',Path(t)/'test.cnf') for k in range(1,len(set(s['sensor'] for s in m['states']))+1)]
            sat[field]=dict(z3=minK(rows,'z3'),glucose41=minK(rows,'glucose41'),table=rows)
        # Only now consult the actual JS result; it is never an input to the SAT instances.
        call=sp.run(['node',src/'lab/cli.js',f],capture_output=True,text=True,timeout=20)
        if call.returncode:
            assert f==here/'cap.json' and '판정 보류' in call.stderr
            lab={'abstention':call.stderr.strip()}
        else:
            val=json.loads(call.stdout)
            lab={k:val[k] for k in ('firstK','minK','bits')}
            for k,col in sat.items():
                assert lab[k]==col['z3']==col['glucose41']
                assert all(r['z3']==(lab[k]!=None and r['k']>=lab[k]) for r in col['table'])
        key=str(f.relative_to(src)) if f!=here/'cap.json' else 'cap.json'
        print(key,lab,sat['minK']['z3'],flush=True)
        out['cases'].append(dict(file=key,source_sha256=digest(f.read_bytes()),lab=lab,checks=sat))
print('cases',len(out['cases']),'CNFs',sum(len(t['table']) for c in out['cases'] for t in c['checks'].values()))
(here/'comparison.json').write_text(json.dumps(out,indent=1,ensure_ascii=False)+'\n')
