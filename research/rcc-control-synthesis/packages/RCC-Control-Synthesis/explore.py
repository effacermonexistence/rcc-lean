"""Independent finite references; no model calls, networks or devices."""
import hashlib,json,itertools,csv
def require(x,msg="mismatch"):
    if not x:raise ValueError(msg)
def digest(x):return hashlib.sha256(x).hexdigest()
def save(p,x):
    with p.open("x") as f:json.dump(x,f,sort_keys=True,indent=2);f.write("\n")
def rows(p):
    with p.open() as f:
        for row in csv.reader(f):yield tuple(map(int,row))

def by_policies(tab,clear,rule,duty,cap):
    # No invariant or rank oracle. Execute each observation-only rule
    # against every reachable nondeterministic successor and spent total.
    for proposal in itertools.product(range(2),repeat=1+clear):
        wait=[(0,0)]
        seen=set()
        while wait:
            s,bill=wait.pop()
            if bill>cap:break
            if (s,bill) in seen:continue
            seen.add((s,bill))
            move=proposal[s if clear else 0]
            if rule&(1<<s) and move!=s:break
            mask=(tab//4**(2*s+move))%4
            if not mask:break
            # An infinite postponed run here is exactly a reachable
            # self-loop at 0, because a visit to 1 discharges the duty.
            if duty and s==0 and mask&1:break
            if mask&1:wait.append((0,bill))
            if mask&2:wait.append((1,bill+int(s==0)))
        else:return 1
    return 0

def timing(k,r,t,m):
    # Emulate two hidden command codes. All earlier observations are
    # blank. No deadline check uses the expression in Probe.price.
    # For the unbounded case the grid stops at generation 10, enough
    # to exhibit failure for each of the tested deadlines 0..9.
    for g in range(11):
        remaining=g
        elapsed=0
        while remaining and (k==9 or elapsed<k):
            remaining-=1;elapsed+=1
        for _ in range(r):elapsed+=1
        signals=[[None]*elapsed+[bit] for bit in (0,1)]
        if signals[0][:t]==signals[1][:t]:return 0
        exposure=m
        for _ in range(2):
            if exposure==0:return 0
            exposure-=1
    return 1

def verify(b,out):
    specs=itertools.product(range(256),range(2),range(4),range(2),range(2))
    wins={};ct=0
    for spec,r in zip(specs,rows(b/"controllers.csv"),strict=True):
        result=by_policies(*spec)
        require(r==spec+(result,),("control",spec,r,result))
        wins[spec]=result;ct+=1
    loss={}
    for name,i,lo,hi in [("lost_visibility",1,1,0),("progress_required",3,0,1),("zero_credit",4,1,0)]:
        diff=0
        for a,ok in wins.items():
            if a[i]!=lo:continue
            other=wins[a[:i]+(hi,)+a[i+1:]]
            require(other<=ok,"monotonicity")
            diff+=ok-other
        loss[name]=diff
    require(ct==8192 and all(loss.values()))
    cs=0;false_pairs=0
    for spec,row in zip(itertools.product(range(8),repeat=3),rows(b/"menus.csv"),strict=True):
        sets=[{k for k in range(3) if v&(1<<k)} for v in spec]
        pair=all(bool(a&d) for a,d in itertools.combinations(sets,2))
        common=bool(set.intersection(*sets))
        require(row==spec+(pair,common),("sets",row))
        cs+=1;false_pairs+=int(pair and not common)
    require(cs==512 and false_pairs==6)
    data=itertools.product(range(10),range(4),range(10),range(4))
    ds=0;works=0
    for spec,row in zip(data,rows(b/"deadlines.csv"),strict=True):
        y=timing(*spec)
        require(row==spec+(y,),("stop",spec))
        ds+=1;works+=y
    ticks=0
    for n,row in zip(range(65),rows(b/"rates.csv"),strict=True):
        ticks+=n
        require(row==(n,ticks,n))
    require(ds==1600)
    summary=dict(rows=ct+cs+ds+65,controllers=ct,feasible=sum(wins.values()),infeasible=ct-sum(wins.values()),
      controlled_comparisons=loss,menus=cs,pairwise_only=false_pairs,deadlines=ds,deadline_passes=works,
      timings=65,disagreements=0)
    save(out/"summary.json",summary)
    return summary
