"""Direct minimax, structural tests and independent verification of inverse policies."""
from pathlib import Path
from itertools import combinations,combinations_with_replacement,product
from functools import lru_cache
import hashlib,json
from check import require
import forge,audit_design,adversary
root=Path(__file__).resolve().parent
def partitions(n):
    def extend(row):
        if len(row)==n:
            yield row
            return
        for i in range(2+max(row,default=-1)):
            yield from extend(row+(i,))
    yield from extend(())

def classification(n,cut,cap,budgets,all_partitions=False):
    cols=[p for p in partitions(n) if all_partitions or
          all(p.count(x)<=2 or not(any(y==x for y in p[:cut]) and any(y==x for y in p[cut:])) for x in set(p))]
    # A symbol not in the image is dominated: its survivors are a subset
    # of those of any ordinary symbol. Include it explicitly nevertheless.
    alph=[tuple(range(max(c)+2)) for c in cols]
    @lru_cache(maxsize=160000)
    def depth(menu,left,h):
        if max(left[:cut])<0 or max(left[cut:])<0:return 0
        best=99
        for i,k in enumerate(menu):
            if i and menu[i-1]==k:continue
            rest=menu[:i]+menu[i+1:]
            worst=depth(rest,left,h-1) if h else 0
            for r in alph[k]:
                updated=tuple(max(-1,l-int(x!=r)) for x,l in zip(cols[k],left))
                worst=max(worst,depth(rest,updated,h))
                if worst+1>=best:break
            best=min(best,worst+1)
        return best
    opp=lambda i:range(cut,n) if i<cut else range(cut)
    cross=list(product(range(cut),range(cut,n)))
    tris=[(x,y,z) for x in range(n) for y,z in combinations(opp(x),2)]
    total=feas=thinTests=fast=heights=adverse=strict=0
    witness=None
    for m in range(1,cap+1):
        for menu in combinations_with_replacement(range(len(cols)),m):
            rows=[cols[i] for i in menu]
            dist=min(sum(p[x]!=p[y] for p in rows) for x,y in cross)
            thin=all(len(set(p[:cut]))==cut and len(set(p[cut:]))==n-cut for p in rows)
            a=max(sum(p[x]==p[y]==p[z] for p in rows) for x,y,z in tris)
            full=sum(all(p[x]!=p[y] for x,y in cross) for p in rows)
            point=min(sum(all(p[x]!=p[y] for y in opp(x)) for p in rows) for x in range(n))
            triples=[(sum(len({p[x],p[y],p[z]})==3 for p in rows),
                      sum(p[x]!=p[y] and p[x]!=p[z] for p in rows),
                      sum(p[x]!=p[y] for p in rows),sum(p[x]!=p[z] for p in rows),sum(p[y]!=p[z] for p in rows))
                      for x,y,z in tris]
            for b,h in budgets:
                total+=1
                q=depth(menu,(b,)*n,h)
                info=(menu,b,h,q)
                require((q<99)==(dist>2*b+h),('static',info))
                if q==99:continue
                feas+=1
                require(q<=3*b+h+a+2,('mixed upper',info))
                if b>0 and not a:
                    heights+=1
                    ok=all(A>h or B>b+h for A,B,_,_,_ in triples)
                    metric=all(i+j+k>2*m+h or i+j>m+b+h for _,_,i,j,k in triples)
                    require((q<=3*b+h+1)==ok==metric,('deadline',info))
                    fast+=int(ok)
                    if all(B>h for _,B,_,_,_ in triples) and not ok:
                        strict+=1
                        if witness is None:witness=dict(rows=rows,lies=b,holes=h,depth=q)
                if thin:
                    thinTests+=1
                    if b==0:require(q==h+(1 if full>h else 2),('clean',info))
                    if b==1:
                        expected=h+(3 if full>h and point>=h+2 else
                                    4 if all(B>h for _,B,_,_,_ in triples) else 5)
                        require(q==expected,('one fault',info))
                        adverse+=int(q==h+5)
    depth.cache_clear()
    return dict(worlds=n,split=cut,columns=len(cols),cap=cap,budgets=budgets,instances=total,
        feasible=feas,thin_feasible=thinTests,threshold_cases=heights,pass_shorter=fast,
        one_fault_worst=adverse,weak_escape_false_positives=strict,example=witness)

def ring9():
    solve,distance,_=adversary.engine(9)
    rows={}
    for mask in range(512):
        size=mask.bit_count()
        S=[i for i in range(9) if mask>>i&1]
        c=[sum(2*i%3==r for i in S) for r in range(3)]
        require(distance(mask)==size-max(c),('orbit',mask))
        d=next((m for m in range(min(7,size)+1) if solve(mask,1,2,m)),None)
        require(d==(None if size<8 else 7 if size==8 else 6),('ring exchange',mask,d))
        key=str(d) if d else 'infeasible'
        rows[key]=rows.get(key,0)+1
    return rows

def verify(out):
    cases={}
    for p in sorted((root/'examples').glob('*.json')):
        x=json.loads(p.read_text());ans=forge.design(x)
        v=audit_design.audit(x,ans)
        cases[p.stem]=dict(input_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),audit=v,output=ans)
    require(len(cases)==11,'examples')
    require((cases['equal-X']['audit']['max_reads'],cases['equal-Y']['audit']['policy'],
            cases['buy-one']['output']['selected']['cost'])==(3,False,5),'twins')
    # Verify that an independently checked leaf cannot be changed arbitrarily.
    bad=json.loads(json.dumps(cases['equal-X']['output']))
    for v in bad['nodes']:
        if 'action' in v:v['action']='inadmissible'
    try:audit_design.audit(json.loads((root/'examples/equal-X.json').read_text()),bad)
    except ValueError as e:require(str(e)=='unsafe leaf','wrong rejection')
    else:raise ValueError('accepted bad witness')
    (out/'policies.json').write_text(json.dumps(cases,indent=2,sort_keys=True)+'\n')
    print('Independent full-sheet audit:',len(cases),'specs,',
          sum(t['audit']['subsets'] for t in cases.values()),'subsets,',
          sum(t['audit']['sheets'] for t in cases.values()),'sheets; bad witness rejected')
    rings=ring9()
    print('Ring 9, all 512 subsets, optimal read counts:',rings,flush=True)
    studies=[classification(4,2,6,[(0,0),(0,1),(1,0),(1,1),(1,2),(2,0)],True),
             classification(3,1,8,[(2,0),(2,1),(2,2),(3,0)]),
             classification(4,2,7,[(2,1)],False)]
    print('Direct games:',sum(s['instances'] for s in studies),'feasible:',sum(s['feasible'] for s in studies),
          'sharp tests:',sum(s['threshold_cases'] for s in studies),'disagreements: 0')
    (out/'inverse.json').write_text(json.dumps(dict(ring9=rings,studies=studies),indent=2,sort_keys=True)+'\n')
if __name__=='__main__':
    import tempfile
    with tempfile.TemporaryDirectory() as d:verify(Path(d))
