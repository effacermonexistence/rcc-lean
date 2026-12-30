"""Non-RCC comparator. Standalone, reads just plants.json.
Existential path constraints, not the profiler or its answers. Z3 SMT-LIB2.
"""
import subprocess,json,sys,hashlib
from pathlib import Path
def query(m,u,g):
    n=len(m['values']);t=m['edges'][u]
    act=tuple(i for i,v in enumerate(m['values']) if any(b and g&(1<<j) for j,b in enumerate(v)))
    # Direct existential search. Normalize state indices by BFS over all actions for caching.
    order=[m['start']]
    for x in order:
        for e in m['edges']:
            for y in e[x]:
                if y not in order:order.append(y)
    assert len(order)==n
    edges=tuple(tuple(sorted(order.index(y) for y in t[x])) for x in order)
    return edges,tuple(sorted(order.index(y) for y in act))
def formula(edges,act):
    n=len(edges);b=max(1,(n-1).bit_length())
    val=lambda x:f'(_ bv{x} {b})'
    ty=f'(_ BitVec {b})'
    s=['(reset)','(set-logic QF_BV)']
    # step x y; stutters allowed only in prefix of recurrence query.
    rel=' '.join(f'(and (= x {val(i)}) (= y {val(j)}))' for i,ys in enumerate(edges) for j in ys)
    on=' '.join(f'(= x {val(i)})' for i in act)
    s.append(f'(define-fun edge ((x {ty})(y {ty})) Bool (or {rel}))')
    s.append(f'(define-fun on ((x {ty})) Bool (or false {on}))')
    for i in range(2*n+1):
        s.append(f'(declare-const s{i} {ty})')
    for i in range(n,2*n):
        s.append(f'(assert (edge s{i} s{i+1}))')
    def check(term):
        s.extend(['(push 1)',f'(assert {term})','(check-sat)','(pop 1)'])
    for i in range(n+1):check(f'(on s{n+i})')
    check(f'(and (not (on s{n})) (on s{n+1}))')
    s.append(f'(assert (= s0 {val(0)}))')
    for i in range(n):
        s.append(f'(assert (or (= s{i} s{i+1}) (edge s{i} s{i+1})))')
    for i in range(n,2*n+1):s.append(f'(assert (not (on s{i})))')
    s.append('(check-sat)')
    return '\n'.join(s)+'\n'
def main():
    p,z,out=map(lambda x:Path(x).resolve(),sys.argv[1:])
    out.mkdir()
    seen={};spec={};query_ids={};blocks=[]
    for key,r,m in json.loads(p.read_text()):
        for tag,g in [('old',r),('new',m)]:
            idx={}
            for u in range(len(g['edges'])):
                for mask in range(1,2**len(g['values'][0])):
                    f=query(g,u,mask)
                    if f not in seen:
                        seen[f]=len(blocks);blocks.append(formula(*f))
                    idx[f'{u}/{mask}']=seen[f]
            query_ids.setdefault(key,{})[tag]=idx
    file=out/'all.smt2'
    file.write_text(''.join(blocks))
    version=subprocess.check_output([z,'--version'],text=True).strip()
    res=subprocess.run([z,'-smt2',file],timeout=180,capture_output=True,text=True)
    (out/'z3.txt').write_text(res.stdout);(out/'stderr.txt').write_text(res.stderr)
    assert res.returncode==0 and not res.stderr,(res.stderr,res.stdout[:500])
    raw=res.stdout.splitlines()
    assert set(raw)<={'sat','unsat'}
    seq=iter(raw);answers=[];offset=0;lookup=[]
    for (edges,_),i in seen.items():
        n=len(edges);vals=[next(seq)=='sat' for _ in range(n+3)]
        assert i==len(answers)
        answers.append([next((k for k,v in enumerate(vals[:n+1]) if not v),None),not vals[-2],not vals[-1]])
        lookup.append(dict(startLine=offset+1,count=n+3));offset+=n+3
    assert next(seq,None)==None
    for key,labels in query_ids.items():
        a,c=({k:answers[i] for k,i in labels[tag].items()} for tag in ['old','new'])
        alarm=any((x[0]!=None and (c[k][0]==None or x[0]<c[k][0])) or
                 (x[1] and not c[k][1]) or (x[2] and not c[k][2]) for k,x in a.items())
        spec[key]=dict(old=a,new=c,alarm=alarm)
    (out/'SMT.json').write_text(json.dumps(dict(version=version,groups=len(blocks),checks=len(raw),
             sha256=hashlib.sha256(file.read_bytes()).hexdigest(),lookup=lookup,query_ids=query_ids,
             profiles=spec),separators=(',',':'))+'\n')
    print(version,len(blocks),'distinct single-command/mask graphs',len(raw),'queries')
if __name__=='__main__':main()
