"""Independent behavioral check of the supplied engine and witnesses (not its verify.py)."""
from pathlib import Path
from itertools import combinations,product
import copy,sys,json,random,hashlib
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here/'original'))
import rcc,meta,examples
from pricing import price
def subsets(seq):
    seq=sorted(seq)
    for k in range(len(seq)+1):yield from combinations(seq,k)
def facts(m,state,P):
    rules=m.get('rules',[])+state.get('rules',[])
    pos=set(P)-set(state.get('lost',[]))
    unknown={x for x,_ in rules}|{x for _,ys in rules for x in ys}
    models=[pos|set(a) for a in subsets(unknown-pos) if
             all(x in pos or x in a or not set(ys)<=pos|set(a) for x,ys in rules)]
    return set.intersection(*models)
def cells(m,s,P,l,k,X):
    f=facts(m,s,P)
    a={}
    for i,r in enumerate(s['rows']):
        if r.get('at',0)>l:continue
        signature=(r['obs'],tuple(sorted((n,z) for n,z in r.get('read',{}).items() if n in f)))
        choices={b for b,u in r['actions'].items() if u['next'] and set(u['needs'])<=f and set(u['next'])<=X}
        a.setdefault(signature,{})[i]=choices
    return a
def possible(C,k):
    return all(any(len(set(row))<=k for row in product(*g.values())) for g in C.values())
def witness(C,k,plan):
    seen=set()
    for z in plan['policy']:
        o=(z['observation'][0],z['observation'][1:])
        assert o in C and o not in seen and len(z['menu'])<=k
        seen.add(o)
        assert set(C[o])==set(z['encoder'])
        for i,j in z['encoder'].items():
            assert 0<=j<len(z['menu']) and z['menu'][j] in C[o][i]
    assert seen==set(C)
def test(m,P,l,k):
    S=m['states'];X=set()
    # Direct second-order enumeration and assignment, no solver output in the oracle.
    for sub in subsets(S):
        region=set(sub)
        if all(possible(cells(m,S[i],P,l,k,region),k) for i in region):X|=region
    p,loss=rcc.win(m,P,l,k)
    assert X==p.keys() and set(loss)==set(S)-X
    for i,cert in p.items():witness(cells(m,S[i],P,l,k,X),k,cert)
    stable={s for s in X if S[s].get('stable')}
    ranks={s:0 for s in stable}
    if 'repair' in m:
        # Enumerate all finite rank assignments and take smallest coordinate.
        rest=list(set(m['repair'])-stable)
        for assignment in product([None]+list(range(1,len(S)+1)),repeat=len(rest)):
            t={s:0 for s in stable};t.update({i:d for i,d in zip(rest,assignment) if d})
            if all(possible(cells(m,m['repair'][i],P,l,k,{j for j,b in t.items() if b<d}),k)
                   for i,d in t.items() if d):
                for i,d in t.items():ranks[i]=min(d,ranks.get(i,d))
    got,w=rcc.recover(m,P,l,k,p)
    assert ranks==got
    for i,cert in w.items():
        witness(cells(m,m['repair'][i],P,l,k,{j for j,d in ranks.items() if d<ranks[i]}),k,cert)
    return X,ranks
def main():
    assert __debug__
    seen={};docs={}
    for path in sorted((here/'original/inputs').glob('*.json')):
        m=json.loads(path.read_text());o=rcc.evaluate(m)
        assert json.loads(json.dumps(o))==json.loads((here/'original/outputs'/path.name).read_text())
        A=dict(m['roots'])
        for key,val in m.get('audit',{}).items():
            r=price(val)
            if r is not None:A[key]=r['cost']
        assert o['resources']==A
        seen[path.stem]=0
        for e in o['levels']:
            level=e['level'];basis={};resc=[]
            for P in subsets(A):
                for ks in e['minCost']:
                    k=int(ks);X,t=test(m,P,level,k);seen[path.stem]+=1
                    if m['start'] in X:
                        v=sum(A[x] for x in P);basis[ks]=min(v,basis.get(ks,v))
                    if m['start'] in t:resc.append((sum(A[x] for x in P),k,t[m['start']]))
            assert all(v==basis.get(k) for k,v in e['minCost'].items())
            expected={z for z in resc if not any(r!=z and all(i<=j for i,j in zip(r,z)) for r in resc)}
            assert expected=={(z['cost'],z['symbols'],z['delay']) for z in e['recovery']}
        docs[path.stem]=[z['minCost'] for z in o['levels']]
    rng=random.Random(520);count=0
    for i in range(160):
        S=['x','y','z'];m=dict(roots={'r':1},states={},rules=[['a',['b']],['b',['a']],['b',['r']] if i%2 else ['b',['b']]])
        for s in S:
            m['states'][s]=dict(rows=[examples.row('RUN',{a:([rng.choice(['r','a','b'])] if rng.random()<0.4 else [],rng.sample(S,rng.randint(1,2))) for a in 'ab' if rng.random()<0.8},read={'a':t}) for t in range(2)])
        for P,k in product([(),('r',)],[1,2]):test(m,P,0,k);count+=1
    assert sum(seen.values())==1694 and count==640
    print(json.dumps(dict(catalogue=seen,total=sum(seen.values()),seed=520,random=count,originalJSON=9,cycle=docs['cycle']),indent=1))
if __name__=='__main__':main()
