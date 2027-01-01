"""Small independent language-intersection and finite-graph checks. Standard library only."""
import hashlib, json, csv, itertools, functools
def require(x,msg="unexpected result"):
    if not x:raise ValueError(msg)
def digest(x):return hashlib.sha256(x).hexdigest()
def save(p,x):
    with p.open("x") as f:json.dump(x,f,sort_keys=True,indent=2);f.write("\n")
def read(p):
    with p.open() as f:
        for line in csv.reader(f):yield tuple(map(int,line))

# (D,V,a,b,e,G,J,tick,delta)
def mode(k):
    g=k//32+1
    return tuple((k>>i)&1 for i in range(5))+(g,int(g>=3),1+(k//5)%2,(k//3)%3)
@functools.lru_cache(None)
def values(g,j,b,r=1):
    return frozenset(t+b*g for t in range(max(0,r-j),r+j+1))
@functools.lru_cache(None)
def possible(g,j,G,J,ideal):
    # Independent observation generation. Pair bits only when at least
    # one *numeric* reading can be issued by both transducers.
    return {(x!=ideal,y!=0,0) for x,y in itertools.product([0,1],repeat=2)
            if values(g,j,x)&values(G,J,y)} | {(0,0,1)}

@functools.lru_cache(None)
def firstClear(onsets,a,b,e,f,g,j,G,J):
    # DP state: specific onset, errors on the two sides and erasures.
    live={(k,0,0,0) for k in onsets}
    for t in range(7):
        live={(k,x+dx,y+dy,z+dz) for k,x,y,z in live
              for dx,dy,dz in possible(g,j,G,J,int(t>=k))
              if x+dx<=a and y+dy<=b and z+dz<=e and z+dz<=f}
        if not live:return t+1
    return None  # still collides after 7 slots; not an inference about infinity
@functools.lru_cache(None)
def cost(i,j):
    e=mode(i);f=mode(j)
    onsets=tuple(sorted({p+q for p in range(e[0]+1) for q in range(e[1]+1)}))
    n=firstClear(onsets,e[2],f[3],e[4],f[4],*e[5:7],*f[5:7])
    return n,None if n is None else max(e[7]*n,f[7]*n+f[8])
def pairs(path):
    count=blind=refuse=0
    for (i,j),row in zip(itertools.product(range(128),repeat=2),read(path),strict=True):
        n,t=cost(i,j)
        ok=[cost(u,v)[1] for u,v in [(i,i),(j,j),(i,j),(j,i)]]
        valid=all(x is not None and x<=6 for x in ok)
        require(row[:3]==(i,j,n is not None) and row[5]==valid,("decision",row,n,t))
        if n is not None:
            require(row[3:5]==(n,t),("bound",row,n,t))
        else:
            # A constant ambiguous reading works at every length in this case.
            require(bool(values(*mode(i)[5:7],1)&values(*mode(j)[5:7],0)))
            blind+=1
        if not valid and all(x is not None and x<=6 for x in ok[:2]):refuse+=1
        count+=1
    return dict(pair_rows=count,forever_collisions=blind,individual_pass_joint_fail=refuse)

# First 4 tuple positions are onset bound, false negatives, false positives,
# and gain. The fixtures have no missing slots or transport lag.
narrow=(0,0,0,1,0);broad=(0,0,0,3,1);late=(2,0,0,1,0)
noisy=(0,0,2,1,0);separate=(0,0,2,2,0);refresh=(0,1,0,1,0)
pools=[(narrow,broad),(late,noisy),(late,separate),(late,narrow),(refresh,)]
def legal(x,bit,w):
    d,a,b,g,j=x
    if 4 in w:return False
    for k in range(d+1):
        errors=0
        for t,r in enumerate(w):
            ideal=bit and t>=k
            if r in values(g,j,ideal,0):continue
            if r not in values(g,j,not ideal,0):break
            errors+=1
        else:
            if errors<=(a if bit else b):return True
    return False

def projection(pool,w):
    # Check the deterministic output also on illegal input (not a safety claim).
    if 4 in w:return 2
    # The upper test uses the untranslated closed interval even for r<J;
    # actual nonnegative nuisance is independently checked in legal().
    def count(i):
        return sum(abs(y-i[3])<=i[4] for y in w)
    canpaid=any(len(w)-count(i)<=i[0]+i[1] for i in pool)
    canlost=False
    for j in pool:
        if all(count(i)<=(j[2] if values(*i[3:],True,1)&values(*j[3:],True,1) else 0)
               for i in pool if not values(*i[3:],True,1)&values(*j[3:],False,1)):
            canlost=True
    return 2 if canpaid==canlost else int(canlost)

def check_decisions(path):
    cases=allocated=choices=waiting=invalid=0
    ordered=((p,n,k) for p in range(5) for n in range(6) for k in range(5**n))
    for (p,n,k),row in zip(ordered,read(path),strict=True):
        require(row[:3]==(p,n,k))
        w=[k//5**i%5 for i in range(n)]
        allowed={not bit for bit in (0,1) for x in pools[p] if legal(x,bit,w)}
        choice=row[3]
        require(choice==projection(pools[p],w),('projection',row))
        if allowed:
            allocated+=1
            if choice!=2:
                require(allowed=={choice},(row,allowed))
                choices+=1
            else:waiting+=1
            if n>=[100,5,3,3,2][p]:require(choice!=2,("late decision",row))
        else:invalid+=1
        cases+=1
    return dict(reader_rows=cases,reachable=allocated,decided=choices,waiting=waiting,outside=invalid)

def graph(h):
    # Build the periodic graph independently. Follow pairs until
    # *numeric* observation languages differ or a pair repeats.
    cycle1=list(range(h))
    cycle2=list(range(h,2*h+1))
    edges={}
    for cycle in (cycle1,cycle2):
        edges.update(zip(cycle,cycle[1:]+cycle[:1]))
    def obs(x,bit):
        if x<h:return values(2 if x==0 else 1,0,bit,2)
        return values(5,1 if x==h else 2,bit,2)
    starts=(edges[0],edges[h])
    longest=0
    for x,y in itertools.product(starts,repeat=2):
        seen=set()
        while obs(x,1)&obs(y,0):
            if (x,y) in seen:return None
            seen.add((x,y));x,y=edges[x],edges[y]
        longest=max(longest,len(seen)+1)
    return longest
def verify(b,out):
    result=pairs(b/"pairs.csv")
    result.update(check_decisions(b/"read.csv"))
    rows=list(read(b/"cycles.csv"))
    for h,row in zip(range(1,41),rows,strict=True):
        n=2*h+1
        require(row==(h,n,n*n+1,graph(h)) and row[3]==h*(h+1),("cycles",row))
    result.update(cycle_rows=len(rows),rows=len(rows)+result["pair_rows"]+result["reader_rows"],
                  disagreements=0)
    require(result["rows"]==35954)
    save(out/"summary.json",result)
    return result
