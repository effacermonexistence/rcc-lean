"""Exhaustive finite comparisons, using actual trajectory enumeration.
Only a cross-check: finite periodic rings are NOT the Lean integer line.
"""
from itertools import product

def check(ok,what):
    if not ok:
        raise SystemExit('Mismatch: '+repr(what))

def advance(field):
    # Encode (a,z) as 2*a+z. Direction is fixed for all sites and times.
    n=len(field)
    return tuple(2*((field[(i+1)%n]>>1) ^ (field[(i+1)%n]&1)) + (field[i-1]>>1)
                 for i in range(n))

def trace(field,until):
    rows=[field]
    for _ in range(until):
        rows.append(advance(rows[-1]))
    return rows

def cone(rows,t):
    n=len(rows[0])
    return tuple(rows[k][i] for k in range(t+1)
                 for i in range(n) if min(i,n-i)<=t-k)

def rings():
    worlds=cuts=predictions=delayed=twins=0
    for n in range(1,8):
        seeds=list(product(range(4),repeat=n))
        check(len({advance(f) for f in seeds})==len(seeds),('injectivity',n))
        worlds+=len(seeds)
        d=n//2
        keys=[{} for _ in range(d+2)]
        for f in seeds:
            rows=trace(f,d+2)
            for t,key in enumerate(keys):
                view=cone(rows,t)
                key.setdefault(view,set()).add(rows[t])
                predictions+=1
                if t>=1:
                    actual=rows[t][1%n]>>1
                    answer=(rows[t+1][0]>>1) ^ (rows[t-1][0]>>1)
                    check(actual==answer,('delayed',n,t,f))
                    delayed+=1
                # Ensure no wraparound can reach the site through another path.
                if n>2*(t+1):
                    other=list(f)
                    other[t+1]^=2
                    ys=trace(tuple(other),t+1)
                    check(view==cone(ys,t) and
                          (rows[t][1]>>1)!=(ys[t][1]>>1) and
                          (rows[t+1][0]>>1)!=(ys[t+1][0]>>1),('twin',n,t,f))
                    twins+=1
        for t,key in enumerate(keys):
            cuts+=1
            bad=max(len(outputs) for outputs in key.values())
            check((bad==1)==(t>=d),('diameter',n,t,bad))
            check(len(key)==4**min(n,2*t+1),('cone count',n,t,len(key)))
            check(bad==4**max(0,n-2*t-1),('remaining states',n,t,bad))
        print('ring',n,'states',len(seeds),'cutoff',d,'max worlds per cone',
              [max(map(len,k.values())) for k in keys])
    print('Rings: distinct seeds',worlds,'size/deadline tests',cuts,
          'seed/deadline cases',predictions,'twin tests',twins,
          'one-tick retrospective decodings',delayed,'mismatches 0')

def side():
    count=0
    for n in range(1,7):
        t=2
        L=2*(t+n)+3
        outputs=[]
        for i in range(n):
            f=[0]*L
            f[t+1+i]=2
            rows=trace(tuple(f),t)
            outputs.append((cone(rows,t),rows[t]))
        check(len({o[0] for o in outputs})==1 and len({o[1] for o in outputs})==n,
              ('spots',n))
        for k in range(1,6):
            feasible=False
            for side in product(range(k),repeat=n):
                count+=1
                buckets={}
                for label,(obs,now) in zip(side,outputs):
                    buckets.setdefault((obs,label),set()).add(now)
                if all(len(b)==1 for b in buckets.values()):
                    feasible=True
            check(feasible==(n<=k),('side threshold',n,k))
    print('Extra-label functions:',count,'mismatches 0')

def controls():
    n=7
    for t in range(3):
        restricted=[trace(tuple(2*b + (b if i==0 else 1-b) for i in range(n)),t)
                    for b in range(2)]
        check(len({tuple(r[0] for r in x) for x in restricted})==2,'correlated')
    raw=list(product(range(2),repeat=n))
    def erase(f):return tuple(f[i] if i==0 else 0 for i in range(n))
    by_local={}
    for f in raw:by_local.setdefault(f[0],set()).add(erase(f))
    check(len({erase(f) for f in raw})==2 and all(len(v)==1 for v in by_local.values()),'reset')
    print('Controls: correlated support decodes; erased difference no longer in present.')

if __name__=='__main__':
    rings()
    side()
    controls()
