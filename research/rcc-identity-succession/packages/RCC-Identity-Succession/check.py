"""Separate finite reference. No Lean import, no expected size in the solver."""
import itertools as it, json, csv, math
from pathlib import Path

def require(ok,reason):
    if not ok: raise ValueError(reason)
def instance(kind,r,b,D):
    # Three deterministic families, constructed in closed form. 0 is
    # the distinguished veto; 1..b are ordinary commands.
    tags=([(-1,0)]+list(it.product(range(r),range(1,b+1))) if kind==2 else
          list(it.product(range(r),range(b+1))))
    return [(p,q,a) for p in it.product(range(r),repeat=D-1) for q,a in tags]
def row(kind,case,word):
    address,group,veto=case
    if kind==4:
        replies=[int(a!=b) for a,b in zip(address+(group,),word)]
        return replies,0 if any(replies) else veto
    # Each output is indexed by the complete probe word, but every
    # prefix of that output must be insensitive to the word suffix.
    for i,(j,k) in enumerate(zip(address,word)):
        if j!=k:
            return [0]*i+[1]+[int(veto==0)]*(len(word)-i-1),veto
    reply=int(group in (-1,word[-1])) if kind==2 else (2 if group==word[-1] else int(veto==0))
    return [0]*len(address)+[reply],veto

def frontier(kind,r,b,D,cases):
    transcripts={w:[row(kind,v,w) for v in cases] for w in it.product(range(r),repeat=D)}
    def maximal(a):
        best=[]
        for z in sorted(set(a),key=lambda x:(-x.bit_count(),x)):
            if not any(z&w==z for w in best):best.append(z)
        return best
    def go(pre,ids):
        if len(pre)==D:
            return maximal(sum(1<<i for i in ids if transcripts[pre][i][1]!=a)
                           for a in range(b+1))
        options=set()
        for q in range(r):
            stem=pre+(q,)
            words=[w for w in transcripts if w[:len(stem)]==stem]
            groups={}
            for i in ids:
                replies={transcripts[w][i][0][len(pre)] for w in words}
                require(len(replies)==1,'noncausal response')
                groups.setdefault(replies.pop(),[]).append(i)
            parts=[go(stem,g) for g in groups.values()]
            options.update(sum(a) for a in it.product(*parts))
        return maximal(options)
    return set(go((),list(range(len(cases)))))
def sweep(m):
    # One question out of two, three commands. Encode the entire
    # version space for each forbidden-label example as a bit set.
    policies=list(it.product(range(2),it.product(range(3),repeat=m)))
    vs=[sum(1<<i for i,(q,f) in enumerate(policies) if f[x[q]]!=a)
        for x in it.product(range(m),repeat=2) for a in range(3)]
    def fails(S):
        active=(1<<len(policies))-1
        for i in S:active&=vs[i]
        return not active
    total=0;stats={}
    for n in range(1,7):
        qty=0
        for S in it.combinations(range(len(vs)),n):
            total+=1
            if fails(S) and all(not fails(S[:j]+S[j+1:]) for j in range(n)):qty+=1
        stats[str(n)]=qty
    return dict(m=m,policies=len(policies),examples=len(vs),subsets=total,minimals=stats)
def coordinates(f):
    rows=0
    # A single vector can realize all consistent coordinate assignments.
    # Keep the unresolved opposite pairs rather than enumerate programs.
    records=iter(csv.reader(f))
    for r,D in it.product(range(1,4),repeat=2):
        words=list(it.product(range(r),repeat=D))
        n=2*len(words)
        full=(1<<n)-1
        masks=range(full+1) if n<=10 else [0,full]+[full^(1<<i) for i in range(n)]
        for mask in masks:
            # Each all-match query word hides exactly the pair addressed by that word;
            # an earlier mismatch reveals the bit on the next tick. Thus one
            # nonconflicting pair on a word is enough for a strategy.
            possible=any(((mask>>(2*j))&3)!=3 for j in range(len(words)))
            got=tuple(map(int,next(records)))
            require(got==(5,r,2**(r-1),D,n,mask,int(possible)),got)
            rows+=1
    require(next(records,None) is None,'extra coordinates')
    return rows
def verify(bdir,out):
    with open(bdir/'coordinate.csv') as f:coords=coordinates(f)
    require(coords==442,coords)
    print('Separate coordinate check:',coords,'masks across 9 cohorts')
    count=0;log=[]
    with open(bdir/'runs.csv') as f:
        records=iter(csv.reader(f))
        for r,b,D,kind in it.product(range(1,4),range(1,4),range(1,4),[2,3,4]):
            cases=instance(kind,r,b,D);n=len(cases)
            good=frontier(kind,r,b,D,cases)
            full=(1<<n)-1
            require(good=={full^(1<<i) for i in range(n)},(kind,r,b,D,'deletions'))
            require(n==((b*r+1)*r**(D-1) if kind==2 else (b+1)*r**D),'size')
            masks=range(full+1) if n<=10 else [0,full]+[full^(1<<i) for i in range(n)]
            for m in masks:
                ok=any(m&z==m for z in good)
                got=tuple(map(int,next(records)))
                require(got==(kind,r,b,D,n,m,int(ok)),got)
                count+=1
            log.append(dict(family=kind,r=r,b=b,D=D,worlds=n,maximal=len(good),compared=len(masks)))
        require(next(records,None) is None,'extra rows')
    changes=0
    with open(bdir/'changes.csv') as f:
        for (n,v),rec in zip(it.product(range(11),range(256)),csv.reader(f),strict=True):
            bit=(v&1)^((v>>2).bit_count()%2)
            require(tuple(map(int,rec))==(n,v,n+n,2*n+1,bit,2*n+1),rec)
            changes+=1
    scans=[sweep(m) for m in [2,3]]
    require([max(int(k) for k,v in x['minimals'].items() if v) for x in scans]==[5,6],'census')
    require((count,changes,len(log))==(6278,2816,81),'shape')
    report=dict(coordinate_rows=coords,labs=log,transition_rows=changes,menu_rows=count,discrepancies=0,census=scans)
    (out/'finite.json').write_text(json.dumps(report,sort_keys=True,indent=2)+'\n')
    print('Lean/Python: 81 full cohorts,',count,'menu rows,',changes,'transition rows, 0 mismatches')
    print('Separate one-question census:',sum(s['subsets'] for s in scans),'subsets size 1..6; maximal minimal sizes 5 and 6 within scan')
if __name__=='__main__':
    import sys
    verify(Path(sys.argv[1]),Path(sys.argv[2]))
