"""Independent forward generator. Never calls Lean or uses its output to select stimuli."""
import csv,json,hashlib,itertools as it,functools
from pathlib import Path
from collections import Counter
def require(ok,msg='mismatch'):
    if not ok: raise ValueError(msg)
def save(path,obj):
    with path.open('x') as f:json.dump(obj,f,sort_keys=True,indent=2);f.write('\n')
def digest(b):return hashlib.sha256(b).hexdigest()
def read(p):return [tuple(map(int,r)) for r in csv.reader(p.open())]
def choices(n,k):return [i for i in range(1<<n) if i.bit_count()<=k]
def parts(n,b,f,w):
    # Select an actual persistent group and an allowed per-epoch
    # transient group first. Deliver any subset of those endorsements.
    episodes={}
    for p in choices(n,b):
        messages=set()
        for bad in choices(n,f):
            names=p|bad
            for delivered in range(1<<n):
                if not delivered&~names:messages.add(delivered)
        for t in it.product(sorted(messages),repeat=w):
            episodes.setdefault(t,p)
    return episodes

def check_logs(folder,out):
    no=parts(4,1,1,3);first=parts(4,1,1,1);pair=parts(4,1,1,2)
    left={a+b for a in first for b in pair}
    right={a+b for a in pair for b in first}
    arbitrary=set(a+b+c for a in first for b in first for c in first)
    worlds=[set(no),left|right,arbitrary]
    require(worlds[0]<=worlds[1]<=worlds[2])
    expected=[];metrics=[];counts=Counter()
    for t in it.product(range(16),repeat=3):
        i,j,k=t
        naive=int((i|j|k).bit_count()>=3)
        labels=[int(t not in cases) for cases in worlds]
        expected.append((*t,*labels,naive,int(t not in left),int(t not in right)))
        counts[tuple(labels)]+=1
        require(labels[2]==int(any(v.bit_count()>=3 for v in t)))
    require(read(folder/'logs.csv')==expected,'all cuts oracle')
    for k,cases in enumerate(worlds,1):
        metrics.append(dict(max_segments=k,explainable=len(cases),clear=len(expected)-len(cases),
           naive_false_accepts=sum(t[6] and not t[2+k] for t in expected)))
    small=parts(3,0,1,2)
    rows=[(i,j,int((i,j) not in small),int((i|j).bit_count()>=2))
          for i,j in it.product(range(8),repeat=2)]
    require(rows==read(folder/'small.csv'),'simple oracle')
    require(sum(t[3] and not t[2] for t in rows)==6)
    flips=sum(x[7]!=x[8] for x in expected)
    require(all(t[4]==min(t[7],t[8]) for t in expected))
    require(expected[3*256+12*16+3][3:6]==(1,1,0))
    require(expected[3*256+3*16+12][3:6]==(1,0,0))
    return dict(windows=len(expected),groups=metrics,impact_of_cut_location=flips,
        decisions={''.join(map(str,k)):v for k,v in counts.items()},
        two_epoch_windows=len(rows),two_epoch_explainable=len(small),
        two_epoch_naive_false_accepts=6,disagreements=0)

@functools.lru_cache(None)
def population(n,limits):
    # Identity symmetry: all subsets of the same size yield the same
    # choices of overlap and new identities. No threshold formula here.
    if not limits:return frozenset([0])
    union=set()
    for old in population(n,limits[:-1]):
        for count in range(min(n,limits[-1])+1):
            for overlap in range(count+1):
                if overlap<=old and count-overlap<=n-old:
                    union.add(old+count-overlap)
    return frozenset(union)
def check_capacity(folder):
    rows=[]
    for n in range(1,10):
        for r,b,f in it.product(range(n+1),range(3),range(3)):
            for w in range(1,6):
                for k in range(1,w+1):
                    may=population(n,(b,)*k+(f,)*w)
                    burst=population(n,(b,f))
                    rows.append((n,r,b,f,w,k,int(all(j<n-r for j in may)),int(all(j<n-r for j in burst))))
    require(rows==read(folder/'capacity.csv'),'population')
    return dict(rows=len(rows),both=sum(t[-2] for t in rows),burst_only=sum(t[-1]-t[-2] for t in rows),disagreements=0)

def check_time(folder):
    rows=[]
    for R,B,W,J,L in it.product(range(1,4),range(4),range(1,5),range(3),range(4)):
        # Enumerate possible issue, admission, one-sided clock errors
        # and effect tails. All positive votes in a row share an issue tick.
        arrivals=set()
        for source in range(R+B):
            for t in range(source,20):
                for underestimate in range(J+1):
                    if max(0,t-source-underestimate)>=W:continue
                    for tail in range(L+1):arrivals.add(t+tail)
        require(19 not in arrivals)
        rows.append((R,B,W,J,L,max(arrivals)+1))
    require(rows==read(folder/'delay.csv'),'delay')
    return dict(rows=len(rows),disagreements=0)

def runs(out):
    # Test scripts for a 3-member receipt-only system.
    # Clock order: issue, deliver in arbitrary order, expiry, gate, arrival.
    R,B,W,J,L=10,2,3,1,2
    result=[]
    for mode in ('recheck','receipt_refresh','pooled','no_honest_cut','drop_all','held_commit','detached'):
        queue=[];pending=[];delivered=[];log=[]
        for t in range(32):
            # One fallible identity per tick even after honest retirement.
            names=range(3) if t<R+B or mode=='no_honest_cut' else [t%3]
            for i in names:
                queue.append((t,t,i))
                # A delayed duplicate from the last pre-retirement batch.
                if t==R+B-1:queue.append((24,t,i))
            for arrival,issue,i in reversed(queue):
                if arrival==t and mode!='drop_all':
                    delivered.append((arrival,issue,i))
            rows={}
            for arrival,issue,i in delivered:
                stamp=arrival if mode=='receipt_refresh' else issue
                if max(0,t-stamp-J)<W:rows.setdefault(stamp,set()).add(i)
            gated=(len(set().union(*rows.values()))>=2 if mode=='pooled' else
                   any(len(v)>=2 for v in rows.values()))
            if gated:
                arrival=30 if mode=='held_commit' and t==14 else t+L
                pending.append((t,arrival))
            effects=[issue for issue,arrival in pending if arrival==t]
            if mode=='detached' and t==28:effects.append(-1)
            log.append(dict(t=t,issuer_rows={str(i):sorted(v) for i,v in sorted(rows.items())},
                admitted=gated,origin_of_effect=effects))
        late=[e['t'] for e in log if e['t']>=17 and e['origin_of_effect']]
        normal=sum(e['admitted'] for e in log if e['t']<R)
        if mode=='recheck':require(not late and log[16]['origin_of_effect'] and normal==10)
        elif mode=='drop_all':require(not late and normal==0)
        else:require(late,mode)
        result.append(dict(mode=mode,normal=normal,late=late,trace=log))
    save(out/'schedules.json',result)
    return {x['mode']:dict(normal=x['normal'],late=x['late']) for x in result}

def verify(b,out):
    s=dict(logs=check_logs(b,out),service=check_capacity(b),time=check_time(b),simulation=runs(out))
    save(out/'summary.json',s)
    return s
if __name__=='__main__':
    import sys
    print(verify(Path(sys.argv[1]),Path(sys.argv[2])))
