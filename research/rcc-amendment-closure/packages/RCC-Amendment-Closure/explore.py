"""Independent small-model search. Only integer masks and synthetic approvals."""
from pathlib import Path
import itertools as it, json, hashlib, csv, functools
def require(ok,msg='mismatch'):
    if not ok:raise ValueError(msg)
def digest(b):return hashlib.sha256(b).hexdigest()
def save(p,x):
    with p.open('x') as f:json.dump(x,f,sort_keys=True,indent=2);f.write('\n')
def data(p):
    with p.open() as f:
        for row in csv.reader(f):yield tuple(map(int,row))
@functools.lru_cache(None)
def loss(n,b):
    return tuple(x for x in range(1<<n) if x.bit_count()<=b)
def cross_masks(a,b):
    return {x|y for x in a for y in b}
def all_masks(n,limits):
    masks={0}
    for k in limits:masks=cross_masks(masks,loss(n,k))
    return masks
def check_cuts(b):
    raw=data(b/'cuts.csv');counts=[0]*4
    for d,s,l,r,u,v in it.product(range(7),range(7),range(3),range(3),range(3),range(3)):
        # Select actual scopes of missing and failed witnesses. The
        # reference does not compare detector/lock cardinalities to sums.
        reject=int((1<<d)-1 not in all_masks(d,(l,u)))
        lock=int((1<<s)-1 not in all_masks(s,(l,r,v)))
        require(next(raw)==(d,s,l,r,u,v,reject,lock,reject*lock),'cuts')
        counts[2*reject+lock]+=1
    require(next(raw,None) is None)
    return dict(total=sum(counts),neither=counts[0],lock_only=counts[1],validation_only=counts[2],both=counts[3])

@functools.lru_cache(None)
def damaged(f,m,d):
    # Which memories might be lost anywhere in d+1 epochs?
    active=set(loss(4,f))
    for _ in range(d+1):active=cross_masks(active,loss(4,m))
    return active
def check_time(b):
    raw=data(b/'retention.csv');count=0;ok=0
    for code,l,r,f,m,w in it.product(range(256),range(2),range(2),range(2),range(2),range(4)):
        ttl=[(code>>(i*2))&3 for i in range(4)]
        win=True
        for delay in range(w+1):
            able=sum(1<<i for i,t in enumerate(ttl) if t>=delay)
            if any(not able&~(x|y|z) for x,y,z in it.product(loss(4,l),loss(4,r),damaged(f,m,delay))):
                win=False
        require(next(raw)==(code,l,r,f,m,w,able.bit_count(),int(win)),'horizon')
        ok+=win;count+=1
    require(next(raw,None) is None)
    return dict(total=count,passed=ok,failed=count-ok)

def signs(bits,rogue,choice):
    # Each correct role omits one predicate; all others must hold.
    failed=set(range(4))-set(i for i in range(4) if bits&(1<<i))
    return [i for i in range(4) if (bool(choice) if i==rogue else failed<={i})]
def accepts(m,names):
    # Independent via the allowed missing-set interpretation.
    return any(set(range(4))-set(names)<=set(miss)
               for miss in it.combinations(range(4),m))
def check_ballots(b):
    raw=data(b/'votes.csv');hist=[dict(invalid=0,invalid_pass=0,valid=0,valid_pass=0) for _ in range(5)]
    for m,bits,r,v in it.product(range(5),range(16),range(4),range(2)):
        names=signs(bits,r,v);ok=accepts(m,names)
        require(next(raw)==(m,bits,r,v,len(names),int(ok)),'ballots')
        k='valid' if bits==15 else 'invalid';hist[m][k]+=1;hist[m][k+'_pass']+=ok
    require(next(raw,None) is None)
    require(hist[1]['invalid_pass']==0 and hist[0]['invalid_pass']==0 and hist[2]['invalid_pass']>0)
    return dict(total=640,by_omissions=hist)

def check_rivals(b):
    raw=data(b/'rivals.csv');count=0
    matrix=[[0]*5 for _ in range(5)]
    for m,x,y,f in it.product(range(5),range(16),range(16),range(5)):
        a={i for i in range(4) if x>>i&1};q={i for i in range(4) if y>>i&1}
        both=accepts(m,a) and accepts(m,q)
        conflict=both and any(all((not (i in a and i in q)) or mask>>i&1 for i in range(4)) for mask in loss(4,f))
        require(next(raw)==(m,x,y,f,int(conflict)),'rival pair')
        matrix[m][f]+=conflict;count+=1
    require(next(raw,None) is None)
    require(matrix[1][1]==0 and matrix[1][2]>0)
    return dict(total=count,forks_by_omissions_then_loss=matrix)

def trace(links):
    # Least reachable amendment set, not an arbitrary bounded horizon.
    reach={1:[]}
    while True:
        before=len(reach)
        for x in list(reach):
            for y in range(5):
                if y not in reach and (x,y) in links:
                    reach[y]=reach[x]+[links[x,y]]
        if before==len(reach):break
    return reach

def check_changes(b,out):
    stream=data(b/'changes.csv')
    modes=['incumbent_all','skip_rule_check','candidate_counts']
    edges=[{} for _ in modes]
    votes=[]
    for mode,x,y,i,v in it.product(range(3),range(5),range(5),range(4),range(2)):
        # Would the prospective threshold pass both tests? Check the
        # actual bad-ballot and competing-approval worlds, not y<=1.
        qualified=votes[y] if len(votes)>y else None
        if qualified is None:
            require(y==len(votes))
            valid=all(not accepts(y,signs(f,r,c)) for f,r,c in it.product(range(15),range(4),range(2)))
            candidates=[set(p) for p in it.combinations(range(4),4-y)]
            consistent=all(any(z not in lost for z in l&r)
              for l,r in it.product(candidates,repeat=2) for lost in it.combinations(range(4),1))
            qualified=valid and consistent;votes.append(qualified)
        record=signs(15 if qualified or mode==1 else 11,i,v)
        ok=accepts(y if mode==2 else x,record)
        require(next(stream)==(mode,x,y,i,v,int(ok)),'changes')
        if ok:
            edges[mode].setdefault((x,y),dict(old=x,new=y,rogue=i,vote=v,support=record))
    require(next(stream,None) is None and votes==[True,True,False,False,False])
    logs=[];result={}
    for m,transitions in enumerate(edges):
        reached=trace(transitions);bad=sorted(z for z in reached if not votes[z])
        witness=None
        if bad:
            target=bad[0]
            # Second decision fails the command predicate, with two
            # supporters: role zero omits command validity; role one is faulty.
            names=signs(14,1,1)
            require(accepts(target,names))
            witness=dict(path=reached[target],invalid_next_command=dict(bits=14,rogue=1,vote=1,support=names))
        logs.append(dict(mode=modes[m],appears_reachable=sorted(reached),edges=list(transitions.values()),
                        first_bad_and_next=witness))
        result[modes[m]]=sorted(reached)
    require(result[modes[0]]==[0,1] and all(result[k]==list(range(5)) for k in modes[1:]))
    save(out/'witnesses.json',logs)
    return dict(total=600,closures=result)

def verify(b,out):
    v={'cuts':check_cuts(b),'time':check_time(b),'ballots':check_ballots(b),
       'rivals':check_rivals(b),'changes':check_changes(b,out)}
    v['total']=sum(x['total'] for x in v.values());v['disagreements']=0
    require(v['total']==27993)
    save(out/'summary.json',v);return v
