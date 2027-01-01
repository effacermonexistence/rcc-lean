"""All-budgets checks independent of the original statement proofs."""
import json,csv,itertools as it
from functools import lru_cache
from pathlib import Path
from census import partitions
from cuts import test,sorted_depth,query
from check import require
root=Path(__file__).resolve().parent

def minimax(columns,n,left):
    """Bare game recursion. Neither the cut formulas nor their policy are inputs."""
    @lru_cache(maxsize=120000)
    def loss(i,a,L):
        return tuple(max(-1,v-int(c!=a)) for v,c in zip(L,columns[i]))
    alph=[list(sorted(set(c)))+[None] for c in columns] # None = unmatched symbol here
    @lru_cache(maxsize=200000)
    def depth(U,L,h):
        if max(L[:left])<0 or max(L[left:])<0:return 0
        best=99
        for j,i in enumerate(U):
            if j and U[j-1]==i:continue
            tail=U[:j]+U[j+1:]
            worst=depth(tail,L,h-1) if h else 0
            for a in alph[i]:
                if 1+worst>=best:break
                worst=max(worst,depth(tail,loss(i,a,L),h))
            best=min(best,1+worst)
        return best
    def F(U,b,h):
        q=depth(U,(b,)*n,h)
        return None if q==99 else q
    F.clear=lambda:(depth.cache_clear(),loss.cache_clear())
    return F

def census(n,left,cap,settings):
    types=[p for p in partitions(n) if all(
        p.count(c)==2 for c in set(p[:left])&set(p[left:]))]
    answer=minimax(types,n,left)
    numbers={}
    for b,h in settings:
        seen=good=thin=paid=0;hist={}
        for t in range(1,cap+1):
            for bag in it.combinations_with_replacement(range(len(types)),t):
                seen+=1
                cols=[types[j] for j in bag]
                exact=answer(bag,b,h)
                rule=test(cols,n,left,b,h)
                require(exact==rule['reads'],('bad depth',n,left,b,h,bag,exact,rule))
                if all(len(set(c[:left]))==left and len(set(c[left:]))==n-left for c in cols):
                    require(exact==sorted_depth(cols,n,left,b,h),('histogram',bag))
                    thin+=1
                if exact is None:continue
                good+=1
                if 'shores' in (rule.get('lower_witness') or {}):paid+=1
                hist[str(exact)]=hist.get(str(exact),0)+1
        numbers[f'{b},{h}']=dict(seen=seen,matching=thin,feasible=good,corner_only=paid,hist=hist)
        answer.clear()
    return dict(n=n,left=left,cap=cap,types=len(types),counts=numbers)

def explicit(cols,n,L,b,h):
    types=sorted(set(map(tuple,cols)))
    q=minimax(types,n,L)
    exact=q(tuple(sorted(types.index(tuple(c)) for c in cols)),b,h)
    q.clear()
    return exact

def examples():
    models={
      'corner':(2,[(0,0,1,1)]*2+[(0,1,0,2),(0,1,2,1)],[(1,0)]),
      'twinX':(2,[(0,1,2,3)]*2+[(0,1,0,1),(0,1,1,0)],[(1,0)]),
      'twinY':(2,[(0,1,0,3),(0,1,2,0),(0,1,1,3),(0,1,2,1)],[(1,0)]),
      'ternary':(3,[tuple(list(range(3))+[(j+d)%3 for j in range(3)]) for d in range(3)]*4,
                 [(0,1),(1,1),(2,1),(3,1),(4,1)]),
      'five_challengers':(1,[tuple([j]+list(range(5))) for j in range(5)]*2,[(2,0),(3,0)]),
      'hidden_version':(2,[(0,1,1,0)]*8,[(0,0)])}
    out={}
    for tag,(left,cols,settings) in models.items():
        n=len(cols[0]);results={}
        for b,h in settings:
            exact=explicit(cols,n,left,b,h)
            rule=test(cols,n,left,b,h)
            require(exact==rule['reads'],(tag,b,h,exact,rule))
            if tag=='ternary':require(exact==[3,5,8,10,None][b],(tag,b,exact))
            if tag=='corner':require('shores' in rule['lower_witness'],'rectangle')
            results[f'{b},{h}']=rule
        out[tag]=dict(cols=cols,left=left,results=results)
    wide=[(0,0,0,1),(0,0,1,0),(0,1,0,0)]
    try:test(wide,4,1,0,0)
    except ValueError:pass
    else:raise AssertionError('ignored triple')
    require(explicit(wide,4,1,0,0)==3,'outside example')
    return out

def paths(cols,left,b,h):
    """Challenge the first-permitted-site reader on every admissible path.
    Feasibility is recomputed per true world. Extra unmatched symbol = -1."""
    n=len(cols[0])
    @lru_cache(None)
    def advance(L,U,H):
        # A separate reference implementation for the worst depth is above.
        r=test(cols,n,left,b,h)['extra']
        t=len(cols)-len(U)-(h-H)
        ends={w<left for w,v in enumerate(L) if v<=b}
        if len(ends)==1:return -1
        tight=[(w,z) for w in range(left) for z in range(left,n)
               if max(L[w],L[z])<=b and t==r+L[w]+L[z]]
        return next(i for i in U if all(cols[i][w]!=cols[i][z] for w,z in tight))
    @lru_cache(None)
    def run(L,U,H):
        i=advance(L,U,H)
        if i==-1:return (1,0)
        rest=tuple(j for j in U if j!=i)
        kids=[]
        if H:kids.append(run(L,rest,H-1))
        for y in sorted(set(cols[i])|{-1}):
            v=tuple(min(b+1,a+(y!=c)) for a,c in zip(L,cols[i]))
            if min(v)<=b:kids.append(run(v,rest,H))
        return sum(j for j,k in kids),max(k for j,k in kids)+1
    count,depth=run((0,)*n,tuple(range(len(cols))),h)
    require(depth==test(cols,n,left,b,h)['reads'],('policy',b,h,depth))
    # For each world also exercise the packaged reader with erasures and lies.
    for w in range(n):
        history=[]
        for step in range(len(cols)+1):
            ans=query(cols,n,left,b,h,history)
            if ans['state']!='ask':
                require(ans['state']==('left' if w<left else 'right'),'CLI verdict')
                break
            j=ans['index'];val=cols[j][w]
            history.append((j,None if step<h else ((val+1)%3 if step<h+b else val)))
        else:raise AssertionError('no leaf')
    return dict(transcripts=count,depth=depth)

def verify(folder,out):
    with open(folder/'fees.csv') as f:fees=[list(map(int,c)) for c in csv.reader(f)]
    require(len(fees)==8232,'fee rows')
    for k,A,M,b,h,r in fees:
        # Direct search over slack inequalities instead of using ceiling division.
        price=next(j for j in range(b+2) if k*j>b or A+k*j>h+b or M+k*j>h+2*b)
        require(price==r,(price,r))
    with open(folder/'ring27.csv') as f:ring=[list(map(int,c)) for c in csv.reader(f)]
    require(len(ring)==90,'ring rows')
    positions=tuple(range(12))
    # Compare against every single and multiple residue cut at modulus 3.
    for b,h,d in ring:
        ok=2*b+h<8;answer=0
        if ok:
            for r in range(1,b+2):
                if all(sum(2*i%3 not in T for i in positions)+(k-1)*r>b+h
                       for k in range(1,4) if (k-1)*r<=b for T in it.combinations(range(3),k)):
                    answer=2*b+h+1+r
                    break
        require(answer==d,(answer,b,h,d))
    print('Cost checks: 8232 fee rows; 90 ring thresholds. Mismatches 0.',flush=True)
    demo=examples()

    trials=[paths(demo['ternary']['cols'],3,b,1) for b in (1,2,3)]
    print('Six-world game, h=1, b=1..3:',trials,flush=True)
    studies=[census(3,1,10,[(0,0),(1,0),(2,0),(2,1),(3,0),(3,1),(4,0)]),
             census(4,2,7,[(0,1),(1,0),(2,0),(2,1)]),
             census(4,2,8,[(3,0),(3,1)]),
             census(4,1,7,[(1,1),(2,0),(3,0)])]
    rows=[q for z in studies for q in z['counts'].values()]
    totals={k:sum(q[k] for q in rows) for k in ('seen','feasible','corner_only','matching')}
    print('New all-budget comparisons:',totals,'disagreements: 0',flush=True)
    (out/'cost.json').write_text(json.dumps(dict(cases=demo,paths=trials,studies=studies,totals=totals),sort_keys=True,indent=2)+'\n')
