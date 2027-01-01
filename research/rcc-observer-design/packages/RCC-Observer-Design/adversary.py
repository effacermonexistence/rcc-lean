"""Independent minimax query game; no closed-form cutoffs in the solver."""
import csv,itertools as it,json,math
from functools import lru_cache
from check import require, words, records

def engine(n):
    signals=words(n)
    full=[records(w,d) for d in (1,-1) for w in signals]
    k=len(signals)
    yes=(1<<k)-1
    no=yes<<k
    # For a sensor, map each possible reply to exactly matching worlds.
    # Any reply outside this alphabet has matching mask 0.
    channels=[]
    for i in range(n):
        groups={}
        for j,a in enumerate(full):
            groups[a[i]]=groups.get(a[i],0)|(1<<j)
        channels.append(tuple(groups.values())+(0,))
    @lru_cache(None)
    def win(unread,first,second,h,m):
        # First = worlds that can still take one wrong reply; second = no slack.
        live=first|second
        if not (live&yes and live&no):return True
        if not unread or not m:return False
        r=unread
        while r:
            pick=r&(-r);r-=pick
            left=unread^pick
            if h and not win(left,first,second,h-1,m-1):continue
            for same in channels[pick.bit_length()-1]:
                if not win(left,first&same,(second&same)|(first&~same),h,m-1):break
            else:return True
        return False
    def solution(s,b,h,m):
        require(b in (0,1),'solver bound')
        return win(s,(yes|no)*b,(yes|no)*(1-b),h,m)
    # Shape of truth-based columns is obtained by actual local evolution.
    diff={sum((x!=y)<<i for i,(x,y) in enumerate(zip(a,b)))
          for a in full[:k] for b in full[k:]}
    def low(s):return min((s&t).bit_count() for t in diff)
    return solution,low,win.cache_info

def mini(maxn):
    rows=[]
    for n in range(3,maxn+1):
        solve,dist,stats=engine(n)
        for b,h in it.product(range(2),repeat=2):
            counts={}
            for mask in range(1,1<<n):
                top=mask.bit_count()
                # Decide upper bound from full minimax, independent of the theorem.
                if solve(mask,b,h,top):
                    lo=0
                    while lo<top:
                        mid=(top+lo)//2
                        if solve(mask,b,h,mid):top=mid
                        else:lo=mid+1
                    optimum=lo
                else:optimum=-1
                ok=dist(mask)>2*b+h
                require(ok==(optimum>0),(n,b,h,mask,'existence'))
                if ok:
                    require(optimum<=3*b+h+2,(n,b,h,mask,'upper bound',optimum))
                    if n%4==0:require(optimum==3*b+h+2,(n,b,h,mask,'exact',optimum))
                counts[str(optimum)]=counts.get(str(optimum),0)+1
            rows.append(dict(N=n,b=b,h=h,exact=counts))
        if __name__=='__main__':print(n,stats(),flush=True)
    return rows

def design(folder):
    qrows=list(csv.reader((folder/'design.csv').open()))
    S=[r*60+i for r in reversed(range(4)) for i in [6,10,15]]
    exp=[[q,r,sum(2*i%q!=r for i in S),*S] for q in (3,4,5) for r in range(q)]
    require([list(map(int,row)) for row in qrows]==exp,'Lean coordinates')
    # All cyclic divisors vs the reduced basis; search every subset.
    n=240
    def classes(div):
        return {sum((2*i%q==r)<<j for j,i in enumerate(S))
            for q in div for r in {2*i%q for i in S}}
    A=classes([p for p in range(3,n+1) if not n%p])
    B=classes([3,4,5])
    counts={}
    for s in range(1<<len(S)):
        d=min((s&~m).bit_count() for m in A)
        require(d==min((s&~m).bit_count() for m in B),'reduced basis')
        counts[str(d)]=counts.get(str(d),0)+1
        require((d>=4)==(s==(1<<len(S))-1),'critical')
    return dict(sites=S,subsets=sum(counts.values()),distances=counts)

def verify(folder,out):
    table=mini(8)
    example=design(folder)
    total=sum(sum(row['exact'].values()) for row in table)
    require(total==1992,'instance count')
    print('Independent adaptive minimax:',total,'games. Mismatches 0.')
    print('12-site design: 12 Lean rows,',example['subsets'],'subsets, only full panel tolerates b=h=1.')
    (out/'adversary.json').write_text(json.dumps(dict(minimax=table,sample=example),indent=2)+'\n')

if __name__=='__main__':
    from pathlib import Path
    verify(Path('.'),Path('.'))
