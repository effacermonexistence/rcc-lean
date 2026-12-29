"""Independent integer tests for the weighted lower bound and the alternative encoder."""
from itertools import combinations_with_replacement
from fractions import Fraction
from math import prod

def fans(h):
    p=[1]
    for i in range(1,h+1):
        p.append(p[-1]*(3 if 3*p[-1] <= 1<<i else 1))
    return p

def check_cost():
    h=12
    p=fans(h)
    count=0
    for seq in combinations_with_replacement(range(8),h):
        g=(0,)+seq
        k=1
        for i in range(h,0,-1):
            r=1<<(1+g[i]-g[i-1])
            k=(k*(p[i]//p[i-1])+r-1)//r
        for initial in [k,k-1]:
            x=initial
            for i in range(1,h+1):
                x=(x<<(1+g[i]-g[i-1]))//(p[i]//p[i-1])
            assert (x>0)==(initial==k)
        assert k<=1+sum(Fraction(1,1<<j) for j in seq)
        count+=1
    print('v1.6 finite schedules (h=12, values 0..7):',count)
    for h in [16,256,4096]:
        p=fans(h)
        for name,g in [('flat',[0]*(h+1)),('critical',[i.bit_length() for i in range(h+1)]),('double',[2*i.bit_length() for i in range(h+1)])]:
            k=1
            for i in range(h,0,-1):
                r=1<<(1+g[i]-g[i-1])
                k=(k*(p[i]//p[i-1])+r-1)//r
            print('h, schedule, K, bill:',h,name,k,1+sum(Fraction(1,1<<j) for j in g[1:]))

def blocks(d):
    p=fans(100)
    a,u,N,K=0,1,2,1
    sample=[]
    for q in range(1,4):
        D=1<<d(a)
        m=max(u,(q+1)*q*N*p[a]*u*u//D+1)
        b=next(i for i in range(a+1,len(p)) if p[i]//p[a]>=m)
        T=p[b]//p[a]
        R=1<<(d(b)-d(a))
        grid=[(p[b]//p[i],1<<(d(b)-d(i))) for i in range(a+1,b)]
        C=sum(T//f*r for f,r in grid)
        v=(u*R+u-C)//(T+u)
        w=R+1-v
        assert 0<v<=R and T*v+C<=u*w
        previous=[(-1,-1)]*len(grid)
        parent=-1
        end=-1
        for x in range(T):
            pos=x*v+sum(x//f*r for f,r in grid)
            parent,local=divmod(pos,w)
            low=parent*R+local
            high=low+v-1
            assert end<low and high//R==parent<u
            end=high
            for j,(f,r) in enumerate(grid):
                old,top=previous[j]
                assert old==x//f or top<low//r
                previous[j]=(x//f,high//r)
        sample.append((a,b,T,u,v))
        a,u=b,v
    return sample

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Assertions required")
    check_cost()
    regular=lambda n:n+2*n.bit_length()
    paired=lambda n:regular(n+n%2)
    for d in [regular,paired]:print('a,b,T,u,v',blocks(d))

if __name__=='__main__':
    x,p=1,1
    for n in range(1,12001):
        b=3 if 3*p <= 1<<n else 1
        p*=b
        x=(x*(4 if n&(n-1)==0 else 2))//b
        if x==0:break
    assert n==11125 and x==0
    print('critical K=1 first failure (exact integers):',n)
    # Single horizon: this schedule has dropped relative to the baseline.
    # It is not a counterexample to v1.6, which requires monotone g.
    # Witness of insufficiency of blindly tracking total bandwidth:
    p=fans(5)
    x=1
    states=[]
    for i in range(1,6):
        x=2*x//(p[i]//p[i-1])
        states.append(x)
    print('no extra bits K=1, first five slot counts',states)
