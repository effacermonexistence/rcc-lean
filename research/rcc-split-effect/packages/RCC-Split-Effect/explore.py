"""Independent finite language, physical-event and process-interruption checks."""
from pathlib import Path
import csv, hashlib, json, itertools as it, functools
import cuts

def require(x,msg="mismatch"):
    if not x:raise ValueError(msg)
def digest(x):return hashlib.sha256(x).hexdigest()
def save(p,x):
    with p.open("x") as f:json.dump(x,f,sort_keys=True,indent=2);f.write("\n")
def read(p):
    with p.open() as f:
        for row in csv.reader(f):yield tuple(map(int,row))

# Build observable languages by placing erasures and flipping individual
# non-erased slots. No threshold formula is used in their construction.
@functools.lru_cache(None)
def language(n,onsets,errors,erase):
    ans=set()
    for start in onsets:
        word=[int(t>=start) for t in range(n)]
        for l in range(erase+1):
            for missing in it.combinations(range(n),l):
                for k in range(errors+1):
                    for wrong in it.combinations([i for i in range(n) if i not in missing],k):
                        v=word.copy()
                        for i in wrong:v[i]=1-v[i]
                        for i in missing:v[i]=2
                        ans.add(tuple(v))
    return frozenset(ans)

@functools.lru_cache(None)
def price(d,v,a,b,e,n,lag):
    if lag>n:return False
    # Lost must send by n-lag. Any ambiguous prefix at that point is fatal.
    plus=language(n,tuple(sorted({p+q for p in range(d+1) for q in range(v+1)})),a,e)
    minus=language(n,(n,),b,e)
    return set(x[:n-lag] for x in plus).isdisjoint(x[:n-lag] for x in minus)

@functools.lru_cache(None)
def intervals(g,h):
    abs0=set(range(h+1))
    abs1={x+g for x in abs0}
    # r=h realizes the widest interval; larger r is a translation.
    tests=[]
    for r in range(2*h+4):
        background={x for x in range(r+h+1) if abs(r-x)<=h}
        tests.append(background.isdisjoint(x+g for x in background))
    return abs0.isdisjoint(abs1),all(tests)

def grids(b):
    checks=0
    table=read(b/"prices.csv")
    for row in it.product(range(3),range(2),range(2),range(2),range(2),range(9),range(3),range(5),range(3)):
        can=price(*row[:7]);absolute,relative=intervals(*row[7:])
        require(next(table)==(*row,can,can and absolute,can and relative),("joint",row))
        checks+=1
    require(checks==19440 and next(table,None) is None)
    plus,minus=language(7,tuple(range(4)),1,1),language(7,(7,),1,1)
    require(plus.isdisjoint(minus))
    count=0
    for i,act in read(b/"words.csv"):
        require(i==count)
        w=tuple((i//(3**t))%3 for t in range(7))
        if w in plus:require(not act,("paid",i))
        if w in minus:require(act,("lost",i))
        # Compare even unspecified behavior on impossible inputs.
        require(act==int(sum(x==1 for x in w[3:])<2))
        count+=1
    require(count==2187)
    # Counterexample: a collision before sample 7, both continuations available.
    shared=(0,0,0,1,0,2)
    require(shared+(0,) in minus and shared+(1,) in plus)
    short=language(6,tuple(range(4)),1,1)&language(6,(6,),1,1)
    require(shared in short)
    runs=0
    for row in read(b/"runs.csv"):
        i=row[0];require(i==runs)
        state="absent"
        for t in range(3):
            op=i//24**t%24
            if state=="inflight":
                state="paid" if op%2 else "absent"
            if state=="absent" and op%4>=2:
                state=["absent","paid","inflight"][op//4%3]
            journal=int(op>=12)
        require(row==(i,state=="paid",state=="inflight",journal,state!="absent"),("run",row))
        runs+=1
    require(runs==13824)
    return dict(price_rows=checks,word_rows=count,histories=runs,rows=checks+count+runs,
                six_slot_collisions=len(short),paid_words=len(plus),lost_words=len(minus),
                unmodeled_words=count-len(plus)-len(minus),disagreements=0)

def verify(b,out):
    grid=grids(b)
    raw=cuts.exercise()
    require(len(raw)==32)
    totals={m:[r["final"] for r in raw if r["mode"]==m] for m in cuts.modes}
    for r in raw:
        if r["mode"] in ("drain_meter","cancel_meter"):
            require(len(r["rounds"])==3)
            for step in r["rounds"]:
                report=tuple(2 if i=="-" else int(i) for i in step["bits"])
                v=step["after"]-step["writes"]
                require(v in (0,1))
                require(report in (language(7,tuple(range(4)),1,1) if v else language(7,(7,),1,1)))
                require(step["writes"]==1-v)
    save(out/"interruptions.json",raw)
    result=dict(grid=grid,cuts=totals,local_processes=len(raw),rounds=sum(len(r["rounds"]) for r in raw))
    save(out/"summary.json",result)
    return result
