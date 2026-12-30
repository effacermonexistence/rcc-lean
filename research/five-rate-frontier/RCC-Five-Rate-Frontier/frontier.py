"""Finite arithmetic checker; a derivative of the Lean theorems, not a verified extraction.
An emergency type is (hot lane 0 or 1, switch budget, workload).
A normal profile is (lane, switch budget, extra load, fault sequence, repair sequence).
"""
from itertools import product

def check(rows,clock,H):
    rows=list(rows)
    assert H>=0 and list(clock)==sorted(clock) and min(clock,default=0)>=0
    n=len(clock)
    for i,(z,s,b) in enumerate(rows):
        assert z in (0,1) and min(s,b)>=0
        if b>n:return dict(reason='single',row=i,need=b,budget=n)
    for i,(z,s,b) in enumerate(rows):
        for j,(y,t,d) in enumerate(rows):
            if not z<y:continue
            k=sum(c<=s+t+1 for c in clock)
            if b+d+max(k-H,0)>2*n:
                return dict(reason='pair',rows=[i,j],blind=k,need=b+d+max(k-H,0),budget=2*n)
    return None

def cap(a,b,v,mu,D,H):
    assert mu>0 and min(a,b,v,D,H)>=0
    w=mu*(D if not v else min(D,(a+b+1)//v))
    return D*mu-(max(w-H,0)+1)//2

def constant(a,b,v,mu,D,H,alpha,f,r):
    assert alpha>0 and min(f,r)>=0
    budget=min(cap(a,b,v,mu,D,H),r)-f
    return budget//alpha if budget>=0 else None

def windows(row,alpha):
    z,s,extra,F,R=row
    assert z in (0,1) and len(F)>0 and len(F)==len(R) and min(*F,*R,s,extra)>=0
    for i in range(len(F)):
        yield i,(len(F)-i)*alpha,extra+sum(F[i:])-sum(R[i:-1])

def maximum(profiles,alpha,clock,H):
    """Exact nonempty finite profile limit with an attaining cut; None = zero infeasible."""
    assert profiles and alpha>0 and H>=0 and list(clock)==sorted(clock) and min(clock,default=0)>=0
    n=len(clock)
    def cuts():
        for i,x in enumerate(profiles):
            for s,p,u in windows(x,alpha):
                yield ((n-u)//p, 'single', i,s)
            for j,y in enumerate(profiles):
                if not x[0]<y[0]:continue
                w=sum(c<=x[1]+y[1]+1 for c in clock)
                for (s,p,u),(t,r,v) in product(windows(x,alpha),windows(y,alpha)):
                    yield ((2*n-max(w-H,0)-u-v)//(p+r),'pair',i,s,j,t,w)
    k,*cut=min(cuts())
    return (k if k>=0 else None),cut

if __name__=='__main__':
    for m in (1,2,5):
        for case in ('opposed','aligned'):
            rows=[(z,m if hi==(case=='aligned') else 0,m*(1+hi)) for z,hi in product(range(2),repeat=2)]
            n=next(t for t in range(4*m+1) if not check(rows,range(2,2+t),0))
            print(case,m,n,check(rows,range(2,n+1),0))
    print('constant max:',constant(1,1,1,2,5,1,2,1,10))
