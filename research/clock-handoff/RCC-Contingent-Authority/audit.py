"""Independent finite comparisons and a scalar clock audit tool (standard library)."""
from functools import lru_cache
from itertools import product
import json,sys
assert __debug__

def transfer(label):
    # Recursion using all positive time spends and all admissible damage.
    @lru_cache(None)
    def go(pool,t,h):
        if any(a==0 for a,b in pool):return True
        group=[(i,j) for i,j in pool if label(i,j)==label(t,h)]
        if not group:return False
        time=min(i for i,j in group)
        harm=min(j for i,j in group)
        if time>t or harm>h:return False
        for d in range(1,time+1):
            for c in range(harm+1):
                if not go(tuple((i-d,j-c) for i,j in group),t-d,h-c):return False
        return True
    return go

def border(f,u,v):
    return u<=v and f[1:u+1]==f[v-u+1:v+1]
def pair(f,p,t,h):
    return any(border(f,i,t) and any(b<=h and border(f,i,a) for a,b in p) for i,_ in p)
def deterministic(f,p,t,h):
    if any(i==0 for i,_ in p):return True
    while t>0:
        p=[(i,j) for i,j in p if f[i]==f[t]]
        if not p:return False
        if min(i for i,_ in p)==1:return min(j for _,j in p)<=h
        p=[(i-1,j) for i,j in p];t-=1
    return False

def check():
    rows=list(product(range(1,6),range(2)))
    fs=[(0,)+x for x in product([0,1],repeat=5)]
    masks=[tuple(row for i,row in enumerate(rows) if 1<<i&k) for k in range(1<<len(rows))]
    count=diff=0
    profiles=[]
    for f in fs:
        dec=transfer(lambda t,h:f[t])
        profiles.append(tuple(border(f,i,j) for i in range(1,6) for j in range(i,6)))
        for p in masks:
            for t,h in rows:
                ok=dec(p,t,h)
                assert ok==pair(f,p,t,h)==deterministic(f,p,t,h),(p,t,h,f)
                first=[(a,b) for a,b in p if f[a]==f[t]]
                static=any(a<=t for a,b in first) and any(b<=h for a,b in first)
                assert not ok or static
                diff+=int(static and not ok);count+=1
        dec.cache_clear()
    # Every ordered pair of binary sensors. A single-row timer test is
    # sufficient to disprove implication at a mismatched border.
    for idx,f in enumerate(fs):
        last=all(f[i]!=f[1] for i in range(2,6))
        assert last==all(not border(f,i,j) for i in range(1,6) for j in range(i+1,6))
        for jdx,g in enumerate(fs):
            left=all(not a or b for a,b in zip(profiles[idx],profiles[jdx]))
            right=all(not deterministic(f,[(i,0)],j,0) or deterministic(g,[(i,0)],j,0)
                      for i in range(1,6) for j in range(i,6))
            assert left==right
    return dict(clock_comparisons=count,static_false_positives=diff,
        ordered_sensor_pairs=len(fs)**2,distinct_finite_border_profiles=len(set(profiles)),
        mismatches=0)

def inspect(obj):
    f=[0]+obj['clock']
    p,q=obj['old'],obj['new']
    assert all(isinstance(w,list) and len(w)==3 and all(type(x)==int and x>=0 for x in w[1:])
        and w[1]<len(f) for cell in p+q for w in cell)
    off={s for cell in p for s,t,h in cell if not t}
    result=[]
    for cell in q:
        choices=[]
        for i,src in enumerate(p):
            if all(s in off or pair(f,[(a,b) for v,a,b in src if s==v],t,h) for s,t,h in cell):
                choices.append(i)
        result.append(choices)
    return dict(common_old_reports=result,transfer=all(result))
if __name__=='__main__':
    print(json.dumps(check() if len(sys.argv)==1 else inspect(json.load(open(sys.argv[1]))),indent=2))
