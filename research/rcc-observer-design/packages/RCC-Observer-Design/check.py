"""Independent local-rule evolution, observation collisions and exact searches."""
import math, csv, itertools as it, json
from functools import lru_cache

def require(x,msg):
    if not x:raise ValueError(msg)

def step(x):
    n=len(x)
    return tuple((q+1)%3 if q else int(x[i-1]==1 or x[(i+1)%n]==1) for i,q in enumerate(x))

def rollout(seed,L):
    x=seed
    for _ in range(L):
        yield x
        x=step(x)

def words(n):
    # Independent enumeration of all admissible nonempty circular pulse masks.
    return [w for w in it.product(range(2),repeat=n) if any(w) and
            not any(x and (w[i-1] or w[i-2]) for i,x in enumerate(w))]

def seed(w,d):
    n=len(w)
    return tuple(1 if w[(-d*i)%n] else 2 if w[(-1-d*i)%n] else 0 for i in range(n))

def records(w,d):
    n=len(w)
    rows=list(rollout(seed(w,d),2*n))
    obs=tuple(tuple(int(x==1) for x in a) for a in zip(*rows))
    for i,a in enumerate(obs):
        require(all(x==w[(t-d*i)%n] for t,x in enumerate(a)),('movement',w,d,i))
    return tuple(a[:n] for a in obs)

def gcd_test(n,S):
    return bool(S) and math.gcd(n,*(2*(i-S[0]) for i in S))<=2

def primes(m):
    return [p for p in range(2,m+1) if m%p==0 and not any(p%j==0 for j in range(2,p))]

def block_dist(n,S):
    # Hand theorem: compressed circumference M, worst concentration in one residue.
    return len(S)-max(sum(i%p==r for i in S) for p in primes(n//math.gcd(n,2)) for r in range(p))

def masks():
    sets=anchors=trains=0
    byN=[]
    for n in range(3,13):
        W=words(n)
        trains+=len(W)
        left=[records(w,1) for w in W]
        right=[records(w,-1) for w in W]
        # Sets of sites that distinguish actual evolved opposite trains.
        ds={sum((a!=b)<<i for i,(a,b) in enumerate(zip(v,u))) for v in left for u in right}
        # The first tape determines the two possible full views.
        need=[]
        for i in range(n):
            A={v[i]:v for v in left}
            B={v[i]:v for v in right}
            require(len(A)==len(B)==len(W) and set(A)==set(B)==set(W),'first record')
            need.append({sum((a!=b)<<j for j,(a,b) in enumerate(zip(A[w],B[w]))) for w in W})
        wins=0
        for mask in range(1,1<<n):
            S=[i for i in range(n) if mask>>i&1]
            d=min((m&mask).bit_count() for m in ds)
            win=d>0
            require(win==gcd_test(n,S) and d==block_dist(n,S),('code',n,S,d))
            for i in S:
                require(win==all(m&mask for m in need[i]),('adaptive',n,S,i))
                anchors+=1
            wins+=win
            sets+=1
        byN.append(dict(n=n,words=len(W),sets=(1<<n)-1,winners=wins))
    return dict(trains=trains,panels=sets,first_reads=anchors,per_ring=byN)

def triplets():
    hits=[]; total=0
    for n in range(3,61):
        div=[p for p in range(3,n+1) if n%p==0]
        for a,b in it.combinations(range(1,n),2):
            total+=1
            # Compute phase collisions by comparing actual regular-pulse shifts.
            A,B,C=({p for p in div if (i%p)==(-i)%p} for i in (a,b,b-a))
            hit=bool(A and B and C and not A&B)
            T=(0,a,b)
            require(hit==(gcd_test(n,T) and not any(gcd_test(n,s) for s in it.combinations(T,2))),('triple',n,a,b))
            if hit:hits.append((n,a,b))
    require(len(hits)==96 and min(hits)[0]==60,('first',len(hits)))
    return dict(tested=total,minimum=60,normalized=hits)

def costs(n,a,b):
    # No formula: enumerate both unknown phases. Count mismatched sensor entries,
    # including simultaneous mismatches, until the damage budget is exceeded.
    L=[0]*7
    for x,y in it.product(range(n),repeat=2):
        times=sorted([1+t for u,v in ((x,(y+b)%n),((x+a)%n,y)) if u!=v for t in (u,v)])
        if not times:return [0]*7
        for m in range(7):
            q,r=divmod(m,len(times))
            L[m]=max(L[m],n*q+times[r])
    return L
costs=lru_cache(None)(costs)

def check_rows(folder,name,expected):
    actual=0
    with (folder/(name+'.csv')).open() as f:
        for i,(row,answer) in enumerate(it.zip_longest(csv.reader(f),expected)):
            require(row is not None and tuple(map(int,row))==answer,(name,i,row,answer))
            actual+=1
    return actual

def birth():
    for n in range(3,17):
        for on,ref,d in it.product(range(2),repeat=3):
            x=[0]*n;x[0]=on;x[-1 if d else 1]=2*ref
            for t,row in enumerate(rollout(tuple(x),2*n+1)):
                yield n,on,ref,d,t,int(''.join(map(str,row)),3)

def time():
    for n in range(3,25):
        for a,b in it.product(range(1,n//2+1),repeat=2):
            if a+b<n:
                for e,h in it.product(range(3),repeat=2):
                    yield n,a,b,e,h,costs(n,a,b)[2*e+h]

def robust(n,s,u,e):
    grid=[costs(n,a,b)[2*e] for a,b in it.product(range(max(0,s-u),s+u+1),repeat=2)]
    return max(grid) if min(grid) else 0

def clock(folder):
    seen=0
    with (folder/'clock.csv').open() as f:
        params=((n,s,u,e) for n in range(3,21) for s in range(n//2+1)
                for u in range(4) for e in range(3))
        for row,args in it.zip_longest(csv.reader(f),params):
            n,s,u,e,c,w=map(int,row)
            require((n,s,u,e)==args and c==robust(n,s,u,e),('band',row))
            feasible=[v for j in range(n//2+1) if (v:=robust(n,j,u,e))]
            require(bool(feasible)==(n>=4*u+3),('width',row))
            if feasible:require(w<=n//2 and min(feasible)==robust(n,w,u,e),('opt',row))
            seen+=1
    return seen

def triad():
    S=(6,10,15)
    for omitted,p in zip(S,[5,3,4]):
        w=tuple(int(t%p==0) for t in range(60))
        a,b=[list(rollout(seed(w,d),120)) for d in (1,-1)]
        for i in S:
            require(all(x[i]==y[i] for x,y in zip(a,b))==(i!=omitted),('alias',p,i))
            for t in range(120):yield p,i,t,a[t][i],b[t][i]

def choose_second(first,r,S):
    # No world parameters. Compare the two signed translations of the anchor tape.
    pred=lambda j,d:tuple(first[(t-d*(j-r))%len(first)] for t in range(len(first)))
    for j in S:
        if pred(j,1)!=pred(j,-1):return j,pred(j,1)
    raise ValueError('no separating site')

def online():
    n=60;S=(6,10,15);k=0
    for p in [3,4,5,6,10,12,15,20,30,60]:
        for a,d in it.product(range(p),(1,-1)):
            w=tuple(int(t%p==a) for t in range(n))
            rows=list(rollout(seed(w,d),2*n))
            for i in S:
                first=tuple(int(x[i]==1) for x in rows[:n])
                j,pred=choose_second(first,i,S)
                later=tuple(int(x[j]==1) for x in rows[n:])
                require((1 if pred==later else -1)==d,('on-line',p,a,d,i,j))
                k+=1
    return k

def drift():
    S=(0,505,636)
    # Unnormalized arrival times; compare sets of actual timestamp pairs.
    table=[]
    for p in (7,11,13):
        for i,j in it.product(S,repeat=2):
            for u in (0,1):
                a,b=[{((x+d*i)%p,(x+d*j+e)%p)
                      for x in range(p) for e in range(-u,u+1)} for d in (1,-1)]
                good=a.isdisjoint(b)
                expected=i!=j and (not u or S[(7,11,13).index(p)] not in (i,j))
                require(good==expected,('reset edge',p,i,j,u))
                require(good or len({r for r,_ in a&b})==p,('anchor leak',p,i,j,u))
                table.append([p,i,j,u,good])
    return table

def verify(folder,out):
    r={n:check_rows(folder,n,test()) for n,test in (('birth',birth),('time',time),('triad',triad))}
    r['clock']=clock(folder)
    require(list(r.values())==[2240,10296,1080,1404],r)
    print('Lean / independent dynamics and timing rows:',sum(r.values()),'disagreements: 0')
    a=masks()
    b=triplets()
    k=online()
    print('All train words:',a['trains'],'panels:',a['panels'],'panel-anchor tests:',a['first_reads'])
    print('Triplets:',b['tested'],'first:',b['minimum'],'at 60 with origin:',len(b['normalized']))
    print('Two sequential circuits, 60-site decision tests:',k)
    (out/'checks.json').write_text(json.dumps(dict(lean_rows=r,train=a,triads=b,adaptive=k,drift=drift()),indent=2)+'\n')
