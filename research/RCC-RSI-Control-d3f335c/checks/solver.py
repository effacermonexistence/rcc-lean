"""Exact small finite reference solver for Coupled.law. No device access.
Input: a JSON object n, m, regimes. Each regime has four radii [f0,f1,e0,e1],
a nonempty list of string reports, and a string required action. Trusted mode
tags are assigned by the solver, never chosen separately by the two readers."""
from itertools import permutations,product
from pathlib import Path
import json,sys
assert __debug__
def solve(instance):
    n,m,R=map(instance.get,('n','m','regimes'))
    assert R and all(type(x)==int and x>=0 for x in (n,m))
    for row in R:
        assert len(row['radii'])==4 and all(type(i)==int and i>=0 for i in row['radii'])
        assert row['reports'] and all(type(x)==str for x in row['reports']) and type(row['action'])==str
    def fit(i,j):
        a,d,e,h=R[i]['radii']
        b,u,z,v=R[j]['radii']
        return a+u<n and e+v<m and (R[i]['action']==R[j]['action'] or
            not set(R[i]['reports'])&set(R[j]['reports']))
    V=list(range(len(R)))
    bad=[i for i in V if not fit(i,i)]
    if bad:return dict(feasible=False,impossible_regimes=bad)
    graph=[{j for j in V if not fit(i,j) or not fit(j,i)} for i in V]
    order=sorted(V,key=lambda i:-len(graph[i]))
    def color(i,K,classes):
        if i==len(order):return [sorted(u) for u in classes]
        v=order[i]
        for group in classes:
            if graph[v].isdisjoint(group):
                group.add(v)
                ans=color(i+1,K,classes)
                group.remove(v)
                if ans:return ans
        if len(classes)<K:return color(i+1,K,classes+[{v}])
    for K in range(1,len(R)+1):
        ans=color(0,K,[])
        if ans:break
    result=[];seen=0
    for group in ans:
        t=max(R[i]['radii'][0] for i in group);u=max(R[i]['radii'][2] for i in group)
        task={x:R[i]['action'] for i in group for x in R[i]['reports']}
        for i in group:
            a,d,e,h=R[i]['radii']
            for x in R[i]['reports']:
                assert task[x]==R[i]['action']
                for cmd in (0,1):
                    for y in (range(n-d,n+1) if cmd else range(a+1)):
                        arm=y>t
                        for z in (range(m-h,m+1) if arm else range(e+1)):
                            assert (z>u)==cmd
                            seen+=1
        result.append(dict(indices=group,signal_cut=t,actuator_cut=u,mode=task))
    return dict(feasible=True,K=K,tag_bits=(K-1).bit_length(),tables=result,
                tested_tuples=seen,requires_absorbing_lock=True)
def demos():
    four=dict(n=2,m=1,regimes=[dict(radii=([0,1,0,0] if i<2 else [1,0,0,0]),
                reports=[str(i//2)],action=str(i)) for i in range(4)])
    five=dict(n=3,m=3,regimes=[dict(radii=r,reports=['none'],action='same')
         for r in [[0,1,0,2],[1,0,0,2],[2,0,0,0],[0,0,2,0],[0,2,0,0]]])
    out={}
    for name,x,k in [('four',four,4),('five',five,3)]:
        a=solve(x)
        assert a['K']==k
        for p in permutations(x['regimes']):
            assert solve({**x,'regimes':p})['K']==k
        out[name]=dict(input=x,result=a)
    return out
if __name__=='__main__':
    print(json.dumps(solve(json.loads(Path(sys.argv[1]).read_text())) if len(sys.argv)>1 else demos(),indent=2))

