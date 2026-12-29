"""Construct finite regime tags and a blind (feedback-optional) controller.
This is a research witness; no connection to devices, accounts or AI systems."""
from itertools import combinations, product
import json
assert __debug__
def synthesize(modes,n,k,b,m,w):
    if not modes or min(n,k,b,m,w)<1 or any(min(z)<0 for z in modes):
        raise ValueError('nonempty domains and positive schedule dimensions required')
    C=min(n,k*b,m*b,w*b)
    arcs=[(a,C-1-d,i) for i,(a,d) in enumerate(modes)]
    if any(x>y for x,y,_ in arcs):return None
    # Greedy interval piercing. The chosen witnesses are pairwise disjoint.
    levels=[];labels=[None]*len(arcs);packing=[]
    for x,y,i in sorted(arcs,key=lambda z:z[1]):
        if not levels or levels[-1]<x:
            levels.append(y);packing.append(i)
        labels[i]=len(levels)-1
        assert x<=levels[labels[i]]<=y
    assert all(arcs[j][1]<arcs[l][0] for j,l in combinations(packing,2))
    return dict(routes=n,states=k,width=b,rounds=m,stability=w,capacity=C,
                thresholds=levels,regime_tags=labels,disjoint_witnesses=packing)
def routes(cert):
    state=0
    for _ in range(cert['rounds']):
        yield [(state*cert['width']+j)%cert['routes'] for j in range(cert['width'])]
        state=(state+1)%cert['states']
def decide(cert,tag,observations):
    # tag is supplied by a separately justified channel; no tag needed for K=1.
    C=cert['capacity']
    if len(observations)<C or not 0<=tag<len(cert['thresholds']):
        raise ValueError('missing data')
    return sum(observations[:C])>cert['thresholds'][tag]
def verify(modes,cert):
    if cert is None:return 0
    C=cert['capacity']
    first=[i for row in routes(cert) for i in row][:C]
    assert first==list(range(C))
    assert C<=cert['stability']*cert['width']
    count=0
    for j,(u,v) in enumerate(modes):
        for bits in product((0,1),repeat=C):
            if sum(bits)<=u or C-sum(bits)<=v:
                assert decide(cert,cert['regime_tags'][j],bits)==(C-sum(bits)<=v)
                count+=1
    return count
if __name__=='__main__':
    total=feas=outcomes=0
    for m in range(1,5):
        for L in range(1,5):
            for modes in combinations(product(range(m+1),repeat=2),L):
                total+=1
                c=synthesize(modes,m,m,1,m,m)
                if c is not None:
                    feas+=1
                    outcomes+=verify(modes,c)
    example=synthesize([(1,0),(0,1)],2,1,2,1,1)
    assert len(example['thresholds'])==2
    print(json.dumps(dict(tested=total,feasible=feas,individual_outputs=outcomes,
         errors=0,example=example,scheduled_rows=list(routes(example))),indent=2))

