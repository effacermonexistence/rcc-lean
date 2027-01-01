"""Finite challenger. Uses explicit periodic words, not the length formula."""
from pathlib import Path
import csv,itertools as it,functools,json,math
from fractions import Fraction as F
def require(ok,why):
    if not ok:raise ValueError(why)
# All periodic streams with period <= 8 can be distinguished as infinite
# streams by their first 64 bits: the joint period is <= 8*8.
# The long buffer supplies at least 10 differences per distinct pair.
@functools.lru_cache(None)
def streams(P):
    def repeat(c,p):
        value=0
        for i in range(0,641,p):value |= c<<i
        return value & ((1<<640)-1)
    return frozenset(repeat(c,p) for p in range(1,P+1) for c in range(1<<p))

@functools.lru_cache(None)
def horizons(P,Q):
    worst=[0]*10
    for x in streams(P):
        for y in streams(Q):
            dif=x^y
            if not dif:continue
            for j in range(10):
                require(dif,'scan range')
                bit=dif & -dif
                worst[j]=max(worst[j],bit.bit_length())
                dif-=bit
    return worst

def between(a,b):
    p,e,s=a;q,f,t=b
    return horizons(min(p,q),max(p,q))[e+f+min(s,t)]

def transcripts(n):
    # Direct common-record enumeration, without the distance criterion.
    mask=(1<<n)-1
    def group(P,e,s):
        pairs=set()
        for x in streams(P):
            for k in range(s+1):
                for unseen in it.combinations(range(n),k):
                    erased=sum(1<<j for j in unseen)
                    present=[j for j in range(n) if j not in unseen]
                    for f in range(e+1):
                        for flips in it.combinations(present,f):
                            bits=(x^sum(1<<j for j in flips)) & mask & ~erased
                            pairs.add(((bits,erased),x))
        return pairs
    def ambiguous(pairs):
        got={}
        for record,x in pairs:got.setdefault(record,set()).add(x)
        return sum(len(z)>1 for z in got.values())
    a=group(5,0,0);b=group(1,1,0)
    return [ambiguous(a),ambiguous(b),ambiguous(a|b)]

def verify(root,out):
    totals={}
    def check(file,keys,method):
        n=0
        with (root/(file+'.csv')).open() as f:
            for raw,key in zip(csv.reader(f),keys,strict=True):
                actual=tuple(map(int,raw))
                want=key+method(*key)
                require(actual==want,(file,actual,want))
                n+=1
        totals[file]=n
    check('windows',it.product(range(1,9),range(4),range(4)),
          lambda p,e,s:(between((p,e,s),(p,e,s)),))
    regimes=list(it.product(range(1,7),range(3),range(3)))
    def pair(*vs):
        a,b=vs[:3],vs[3:]
        return (max(between(a,a),between(b,b),between(a,b)),)
    check('regimes',(a+b for a,b in it.product(regimes,repeat=2)),pair)
    def channel(a,p,q,n,f):
        bare=lambda t:F(t**a)*F(p,q)**t
        wave=lambda t:int(round(math.sin(math.pi*t/2)))
        sample=bare(n)*wave(n+f)
        other=bare(n)*wave(n+f+1)
        return (sample*q**n,(abs(sample)+abs(other))*q**n,bare(n)*bare(4*n)*q**(5*n),
                bare(2*n)**2*q**(5*n),bare(n)*q**n*(2+wave(f)))
    check('channels',it.product(range(4),range(1,5),range(1,5),range(1,6),range(4)),channel)
    def state(code,j):
        got=0
        for k in range(j+1):
            guess=(code>>k)&1
            if k:guess^=got
            got=1-guess
        x,y=code%4,code%2
        m,n=F(x),F(y)
        for _ in range(j):
            rate=F(1,2) if max(m,n)<=1 else 2
            m*=rate;n*=rate
        return (got,guess,x,y,m*(2**j),n*(2**j),(x+1-j%(x+1))%(x+1),
                int(code%8 in [0,3]),int(j%(x+1)==1))
    check('state',it.product(range(256),range(8)),state)
    def cells(code):
        x=[(code>>j)&3 for j in range(0,12,2)]
        pairs=list(zip(x[::2],x[1::2]))
        flux=[0,*x,0]
        return (sum(x),sum((i+j)**2 for i,j in pairs),sum(2*i*i for i in x),
            sum((i-j)**2 for i,j in pairs),sum((u-1)*2**i for i,u in enumerate(x)),
            sum(abs(b-a) for a,b in zip(flux,flux[1:])))
    check('density',it.product(range(4096)),cells)
    table=[dict(n=n,ambiguities=transcripts(n)) for n in range(1,16)]
    first=[next(k['n'] for k in table if not k['ambiguities'][j]) for j in range(3)]
    require(first==[8,3,10] and table[8]['ambiguities'][2]>0,'direct decoder')
    require(sum(totals.values())==10468,'sum')
    result=dict(total=sum(totals.values()),grids=totals,mismatches=0,first_clear=first,
        direct_check=table,streams_by_period_cap=[len(streams(i)) for i in range(1,9)])
    (out/'finite.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print('Finite comparison:',totals,'mismatches 0; direct tape thresholds',first)
if __name__=='__main__':
    import sys
    verify(Path(sys.argv[1]),Path(sys.argv[2]))
