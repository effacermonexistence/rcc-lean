"""Small finite checks independent of the proof kernel and of the original tests."""
from pathlib import Path
import sys,random,json,itertools,copy,collections,subprocess,hashlib
from functools import lru_cache
import control as C
import design
from pricing import price,why_not
from cases import make
from tail7 import Emergency
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'original'))
import meta,rcc
P=itertools.product
def write(f,v):f.write_text(json.dumps(v,sort_keys=True,indent=1)+'\n')
def brute(maskgame):
    # Independent observable-output enumeration + full reporter/relay mask search.
    s=maskgame;n=s['n'];allbits=range(1<<n);M=(1<<n)-1
    assert s['past']==[] and s['diagnose']==False
    H=s['hypotheses'];N=max(s['paths']+[0]).bit_length()
    @lru_cache(None)
    def solve(W,remain):
        if not W:return 0
        optimum=10**5
        for r in allbits:
            a={m&r for i in W for m in allbits if not m&~H[i]['fault']}
            b={m&r for i in W for m in allbits if not (m^M)&~H[i]['fault']}
            if a&b:continue
            for v in range(1<<N):
                if all(path&v&~mask for path in s['paths'] for i in W for mask in H[i]['omit']):
                    optimum=min(optimum,r.bit_count()+v.bit_count())
        for q in remain:
            kids=[tuple(i for i in W if H[i]['answers'][q] in ('*',ans)) for ans in '01']
            optimum=min(optimum,s['tests'][q]+max(solve(k,tuple(t for t in remain if t!=q)) for k in kids))
        return optimum
    v=solve(tuple(range(len(H))),tuple(range(len(s['tests']))))
    return None if v>=10**5 else v
def amount(x):return x and x['cost']
def charges(out,F):
    prune=F['prune'];bad=meta.solve(prune)[1];fixed=price(prune)
    assert bad['cost']==3 and fixed['cost']==brute(prune)==2
    # Two cases with identical primary roles, only demanded protected routes differ.
    vals=collections.Counter()
    for paths,answers in P([[],[1],[3]],P('01*',repeat=3)):
        u=copy.deepcopy(prune);u['paths']=paths
        for h,z in zip(u['hypotheses'],answers):h['answers']=z
        ref=brute(u);assert amount(price(u))==ref
        vals['checks']+=1
        if amount(meta.solve(u)[1])!=ref:vals['original_differences']+=1;assert not paths
    write(out/'pruning.json',dict(input=prune,legacy=bad,corrected=fixed,brute=brute(prune),grid=vals))
    return vals
def sender():
    count=0;diff=0
    # Receiver has oriented-edge identity, sender sees an endpoint, never the edge.
    for n in range(2,6):
        rows=[(3*j+x,str(v),str(j),{x}) for j,e in enumerate(itertools.combinations(range(n),2))
              for x,v in enumerate(e)]
        for k in range(1,n+1):
            assert bool(C.encode(rows,k))==(k>=n)
            assert bool(C.encode([(i,str(i),o,a)for i,v,o,a in rows],k))==(k>=2)
            diff+=int(2<=k<n)
    rand=random.Random(7301)
    for _ in range(600):
        rows=[(i,str(rand.randrange(3)),str(rand.randrange(2)),{a for a in 'abc' if rand.randrange(2)})
           for i in range(rand.randint(1,6))]
        for k in [1,2,3]:
            direct=any(all(len({a for i,(j,v,o,g) in enumerate(rows)
               if (int(o),paint[int(v)])==(u,c) for a in [acts[i]]})<=1
               for u,c in P([0,1],range(k)))
               for acts in P(*[sorted(g)for _,_,_,g in rows]) for paint in P(range(k),repeat=3))
            w=C.encode(rows,k)
            assert bool(w)==direct
            if w:assert all(w['decoder'][w['sender'][v]][o] in g for i,v,o,g in rows)
            count+=1
    return dict(random_assignments=count,strict_endpoint_gaps=diff)
def ranks():
    # For each state use the only visible row; enumerate all memoryless action vectors
    # and search reachable adversary cycles without gain.
    rng=random.Random(4242);count=0
    for _ in range(300):
        S=['a','b','c']
        m={'states':{},'level':0,'symbols':1,'sender':'blind'}
        for s in S:
            acts={a:dict(next=rng.sample(S,rng.randint(1,2)),needs=[],gain=bool(rng.randrange(2)))
                for a in 'xy' if rng.randrange(4)}
            m['states'][s]={'rows':[dict(obs='x',actions=acts)]}
        expected=set();safe=set()
        for pick in P('xy',repeat=3):
            D={s:m['states'][s]['rows'][0]['actions'].get(a) for s,a in zip(S,pick)}
            for root in S:
                R={root}
                for i in S:R.update(y for y in list({t for x in R if D[x] for t in D[x]['next']}))
                if not all(D[x] for x in R):continue
                safe.add(root)
                cycle=any(all(not D[x]['gain'] and y in D[x]['next'] for x,y in zip(c,c[1:]+c[:1]))
                     for k in range(1,4)for c in itertools.permutations(sorted(R),k))
                if not cycle:expected.add(root)
        actual,_=C.kernel(m,())
        y=C.buchi(m,(),actual)
        assert safe==actual.keys() and expected==y['policy'].keys()
        for s,d in y['policy'].items():
            op=next(iter(d['decoder'][0].values()));e=m['states'][s]['rows'][0]['actions'][op]
            assert all(t in expected and (e['gain'] or y['ranks'][t]<y['ranks'][s]) for t in e['next'])
        count+=len(S)
    return count

def plant_cost(F,world):
    # Exhaust actual actions on the micro fixtures. A controller may use the public
    # state, an emergency controller only its report. No computed invariant is used.
    locked,actions=world
    costs=[]
    roots=sorted(F['roots'])
    for bits in P([0,1],repeat=len(roots)):
        buy=[k for i,k in enumerate(roots) if bits[i]]
        cost=sum(F['roots'][x] for x in buy)
        if cost>F['budget']:continue
        valid={}
        for s,r in F['states'].items():
            [row]=r['rows']
            valid[s]=[e['next'] for e in row['actions'].values() if set(e['needs'])<=set(buy)]
        for pick in P(*(valid[s] or [None] for s in sorted(valid))):
            T=dict(zip(sorted(valid),pick));R=[F['start']]
            for u in R:
                for t in T[u] or []:
                    if t not in R:R.append(t)
            if not all(T[u] for u in R):continue
            L=collections.defaultdict(list)
            for u in R:
                for y,rows in F['shutdown'][u].items(): L[y].extend(rows)
            if all(any(all(s in locked or (s in a and a[s][0]<=t and a[s][1]<=h) for s,t,h in l)
                  for a in actions) for l in L.values()):costs.append(cost)
    return min(costs,default=None)
def library_checks(F):
    names=['before','merged','adapt','one']
    # Every deterministic one-step machine on E,W with 1 or 2 actions,
    # costs in {1,2} x {0,1}, including blocked actions and locked states.
    atoms=[None,(1,0),(1,1),(2,0),(2,1)]
    acts=[{s:a for s,a in zip('EW',pair) if a} for pair in P(atoms,repeat=2)]
    cost={n:[] for n in names}
    for S in [set(),{'E'},{'W'},{'E','W'}]:
        for k in (1,2):
            for A in itertools.combinations(acts,k):
                for n in names:cost[n].append(plant_cost(F[n],(S,A)))
    def gap(l,r):
        return None if any(a is not None and b is None for a,b in zip(l,r)) else max([0]+[b-a for a,b in zip(l,r) if a!=None])
    grid={}
    for x,y in P(names,repeat=2):
        got=C.compare(F[x],F[y])
        v=gap(cost[x],cost[y])
        assert got['minimum_uniform_surcharge']==v,(x,y,v)
        for z in got['tests']:
            m=z['test_machine'];w=m['locked'],m['actions'].values()
            assert plant_cost(F[x],w)<=z['old']['cost']
            n=plant_cost(F[y],w)
            assert z['needed']==(None if n==None else max(0,n-z['old']['cost']))
        grid[x+'/'+y]=v
    return dict(machines=len(cost[names[0]]),comparison_grid=grid)
def support():
    # Compare mix test with all deterministic one-action-per-old-label witnesses,
    # including latent states whose occurrence with no time forces global quiet.
    dom=[[['s',0,1]],[['s',1,2],['s',2,0]],[['s',2,1]],[['t',1,1]],[['t',2,2]],[]]
    count=0
    for a,b,c,d in P(dom,repeat=4):
        L={'a':a,'b':b};R={'a':c,'b':d}
        got,_=C.transfer(L,R)
        Z={s for s,t,h in a+b if t==0}
        def fits(B,s,t,h):
            if s in Z:return True
            for delta,loss in P(range(1,4),range(4)):
                if all(y!=s or (delta<=time and loss<=fee) for y,time,fee in B) and (delta>t or loss>h):return False
            return True
        assert got==all(any(all(fits(B,*v) for v in K) for B in (a,b)) for K in (c,d));count+=1
    return count
def main(out):
    assert __debug__;out.mkdir();F=dict(make())
    claims={'pruning':charges(out,F),'sender':sender(),'gain_states':ranks(),'library':library_checks(F),'transfer':support()}
    assert claims['library']['comparison_grid']['before/adapt']==3
    assert claims['library']['comparison_grid']['before/merged']==None
    for j in ['merged','adapt','one']:write(out/('before-'+j+'.json'),C.compare(F['before'],F[j]))
    answers={}
    for k,e in [('before','physical'),('merged','physical'),('adapt','physical'),('one','unlocked'),('two','probe'),('two','silent-or-honest'),
                ('repair','physical'),('transient','physical'),('nogain','physical'),('cycle-unbound',None),('cycle-bound',None),('cycle-blind',None)]:
        v=design.analyze(F[k],F.get(e));n=k+('-'+e if e else '')
        write(out/(n+'.json'),v);answers[n]={x:a['cost'] for x,a in v['best'].items()}
    bounded=copy.deepcopy(F['cycle-bound'])
    bounded['states']['new']['rows'][-2]['attest']['check']=[0]
    assert 'nonblocking' not in design.analyze(bounded)['best']
    assert answers['cycle-bound']['nonblocking']==8 and answers['cycle-blind']['nonblocking']==11
    assert 'nonblocking' not in answers['cycle-unbound']
    assert 'interruptible_nonblocking' not in answers['merged-physical']
    assert answers['adapt-physical']['interruptible_recurringGain']==4
    assert 'interruptible_nonblocking' not in answers['one-unlocked']
    assert 'interruptible_nonblocking' in answers['two-probe'] and 'interruptible_nonblocking' not in answers['two-silent-or-honest']
    assert 'recurringGain' not in answers['nogain-physical']
    assert answers['repair-physical']['interruptible_productiveRecovery']==4
    assert answers['transient-physical']['productiveRecovery']==4 and 'interruptible_productiveRecovery' not in answers['transient-physical']
    # Two routes to a derived fact: removal of one seed need not destroy the proof.
    g=dict(rules=[['x',['b']],['x',['a']],['c',['c']]])
    assert why_not(g,{},['a','b'],'x')['essential']=={}
    assert why_not(g,{},['b'],'x')['essential']=={'b':['a','b','c','x']}
    assert why_not(g,{},[],'c')['proved']==False
    # Reject state names outside the modeled universe.
    malformed=copy.deepcopy(F['repair']);malformed['repair']['ghost']=malformed['repair']['A']
    try:design.analyze(malformed)
    except ValueError:pass
    else:raise AssertionError('unknown repair accepted')
    # Correlated corruption and shared acquisition observations.
    assert amount(price(meta.example('triple')))==7 and price(meta.example('silent'))==None
    claims.update(minima=answers)
    write(out/'summary.json',claims);print(json.dumps({k:v for k,v in claims.items()if k!='minima'}))
if __name__=='__main__':main(Path(sys.argv[1]))
