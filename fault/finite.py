"""Standalone finite mathematical checks. No device interaction."""
from itertools import product
import json,collections
assert __debug__
r=collections.Counter()
def load(x,m):return sum(v for i,v in enumerate(x) if m>>i&1)
def profile(X):
    return [max(load(x,S) for x in X) for S in range(1<<len(X[0]))]
def push(n,R,d,e,M):
    ans=[0]*(1<<n)
    for J in range(1<<n):
        parts=(S for S in range(1<<n) if J&S==S)
        ans[J]=max(M[sum(1<<i for i,t in enumerate(R) if (S>>t)&1)]+load(d,S)-load(e,S)
                   for S in parts)
    return ans
def shift(n,R,d,e,x):
    return tuple(max(0,sum(x[i] for i in range(n) if R[i]==j)+d[j]-e[j]) for j in range(n))
# Two sites; every nonempty belief of loads in 0..2, all 9 partial
# maps (a target index of n retires a site), all unit arrivals/service.
n=2
states=list(product(range(3),repeat=n))
for mask in range(1,1<<len(states)):
    X=[x for i,x in enumerate(states) if mask>>i&1]
    M=profile(X)
    for R,d,e in product(product(range(n+1),repeat=n),product(range(2),repeat=n),product(range(2),repeat=n)):
        actual=profile([shift(n,R,d,e,x) for x in X])
        assert actual==push(n,R,d,e,M)
        r['profile_transitions']+=1
def point(n,A):return tuple((2*n+1-A.bit_count()) if A>>i&1 else 0 for i in range(n))
for n in range(1,5):
    # Enumerate every inclusion code. The test reads each independent
    # bit by completely repairing the complement, then summing.
    val=[point(n,A) for A in range(1<<n)]
    masks=range(1,1<<n)
    total=n*(n+1)
    assert max(map(sum,val))<=total
    def recovered(A):
        return sum(1<<(B-1) for B in masks
            if sum(max(0,v-(0 if B>>i&1 else total)) for i,v in enumerate(val[A])) >
            B.bit_count()*(2*n+1-B.bit_count())-1)
    single=[recovered(A) for A in masks]
    for code in range(1<<len(single)):
        read=0
        for i,bit in enumerate(single):
            if code>>i&1:read|=bit
        assert code==read
        r['memory_n'+str(n)]+=1
def run(a,p,service,w,t,slope):
    states={(0,0)}
    for g in range(2*w+6):
        after=set()
        for x in states:
            if 2*sum(x)+1>w or 2*(3*(g+1)+sum(x))+1>7+slope*g:return False
            for e in [0,1]:
                y=[x[0]+p,x[1]]
                if not g%2:y[e]+=a
                if 2*sum(y)+1>t:return False
                y[0]-=p
                after.add(tuple(max(0,z-(service if g%2 else 0)) for z in y))
        states=after
    return True
for a,p,u,w,t,s in product(range(4),range(3),range(4),range(1,9),range(1,13),(5,6,8,10,12,14)):
    target=a<=u and w>=2*a+1 and t>=2*(a+p)+1 and s>=6+2*a
    assert run(a,p,u,w,t,s)==target
    r['alternating_designs']+=1
r['mismatches']=0
print(json.dumps(dict(r),sort_keys=True,indent=2))
