"""Independent finite reference, Python 3.10+. No imports from the Lean build."""
import itertools as it, json
from functools import lru_cache
if not __debug__:raise SystemExit("Use assertions")
def run(word,w):
    loads,h=w
    x=list(loads)
    for a in word:
        if not any(x):return True
        if a==len(x):
            if not h:return False
            h-=1
            x=[max(0,v-1) for v in x]
        elif x[a]:
            x[a]-=1
    return not any(x)
def check(n,trunc):
    # Includes all-zero load, all reserves 0..2. Possible demands 0..2.
    states=list(it.product(it.product(range(3),repeat=n),range(3)))
    live=[0]*len(states)
    limit=2*n
    # For each length, one bit per common policy word, never a separate
    # word per hidden world. Stopped states absorb later pulses for free.
    bits=[]
    for t in range(limit+1):
        choices=list(it.product(range(n+1),repeat=t))
        bits.append([sum(1<<i for i,p in enumerate(choices) if run(p,w)) for w in states])
    out={'families':0,'new_max':0,'correlation_matters':0}
    for count in range(1,trunc+1):
        for idx in it.combinations(range(len(states)),count):
            def possible(table):
                enabled=table[idx[0]]
                for j in idx[1:]:enabled&=table[j]
                return bool(enabled)
            obs=next(t for t,v in enumerate(bits) if possible(v))
            rows=[states[k] for k in idx]
            a=[max(v[i] for v,h in rows) for i in range(n)]
            f=[max(max(0,v[i]-h) for v,h in rows) for i in range(n)]
            estimate=sum(f)+max(a[i]-f[i] for i in range(n))
            assert obs==estimate,(rows,obs,estimate)
            naive=min(h for _,h in rows)
            solo=[max(0,x-naive) for x in a]
            conservative=sum(solo)+max(x-y for x,y in zip(a,solo))
            assert conservative>=obs
            out['correlation_matters']+=int(conservative>obs)
            out['families']+=1
            out['new_max']=max(out['new_max'],obs)
    return out

def progress(g,r):
    # Test the maximum backlog at a specified score for the cyclic tracker,
    # and whether any other deterministic trial policy can force the next
    # hit with a smaller bound. The cutoff equals the required deadline.
    def play(limit,cycle):
        @lru_cache(None)
        def f(w,m,last):
            if w>g:return True
            if m-r*w>limit or w+m>=4*(g+1):return False
            cap=(w+m)//4
            low=min(t for t in last if t>=0)
            cost=[min(t,low+1) if t>=0 else low+1 for t in last]
            for action in ([m%4] if cycle else range(4)):
                good=True
                for hit in [False,True]:
                    after=tuple(k if (i==action)==hit and k<=cap else -1 for i,k in enumerate(cost))
                    if max(after)>=0 and not f(w+hit,m+(not hit),after):
                        good=False;break
                if good:return True
            return False
        result=f(0,0,(0,0,0,0));f.cache_clear()
        return result
    target=3+max(0,3-r)*g
    assert not play(target-1,False)
    assert play(target,True)
    return target

out={'lanes':{n:check(n,k) for n,k in [(1,3),(2,4),(3,3)]},
     'pre_stop_load_by_r':{r:[progress(i,r) for i in range(10)] for r in range(5)},
     'finite_mismatches':0}
print(json.dumps(out,indent=1))
