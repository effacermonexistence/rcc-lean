"""Independent finite checks. Standard library. No source inside a ZIP is executed."""
import itertools as it, json, math
from collections import Counter
from functools import lru_cache as cache
from pathlib import Path
stats=Counter(); results={}
def check(k,x,y):
    assert x==y,(k,x,y)
    stats[k]+=1

def original():
    counts=[0]*4
    # Extract relational edges directly by event/destination; compare a
    # two-state elimination criterion with a universal Boolean policy check.
    for raw in range(65536):
        out=[[[(b,t) for b,t in it.product(range(2),repeat=2)
                if (raw>>(8*s+4*a+2*b+t))&1] for a in (0,1)] for s in (0,1)]
        for active in (0,1):
            safe=[{a for a in (0,1) if (not active or out[s][a]) and
                   not any(e for e,t in out[s][a])} for s in (0,1)]
            jumps={a for a in (0,1) if any(t==1 for e,t in out[0][a])}
            for vis in (0,1):
                fast=bool(safe[0]-jumps or (safe[0] and safe[1] if vis else safe[0]&safe[1]))
                brute=False
                for x,y in it.product(range(2),repeat=2):
                    if not vis and x!=y:continue
                    a=raw>>(4*x)&15; b=raw>>(8+4*y)&15
                    good=lambda r: r<4 and (r>0 or not active)
                    if good(a) and (not a&2 or good(b)):brute=True;break
                check('original_two_state',brute,fast)
                counts[2*vis+active]+=fast
    assert counts==[18880,10780,21184,12808]
    results['original_wins']=counts

def seal():
    for tag in [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2)]:
        pools=[sum(1<<s for s in range(3) if (i>>tag[s])&1) for i in range(1<<(1+max(tag)))]
        alias=[sum(1<<s for s in range(3) if tag[s]==tag[t]) for t in range(3)]
        for steps in it.product(range(8),repeat=3):
            dead=sum(1<<i for i,v in enumerate(steps) if not v)
            allowed=[m for m in pools if m&1 and all(not(m>>i&1) or not v&~m for i,v in enumerate(steps))]
            h=1
            while True:
                old=h
                for i in range(3):
                    if h>>i&1:h|=alias[i]|steps[i]
                if old==h:break
            for alarms in range(8):
                for active in (False,True):
                    bad=alarms|(dead if active else 0)
                    check('fixed_tag',any(not (bad&m) for m in allowed),not(h&bad))

def solvers(n,menu):
    # states: one plus residual lie budgets; zero means eliminated.
    @cache(None)
    def optimal(state):
        if not state[0] or not any(state[1:]):return 0
        best=math.inf
        for q in menu:
            true=[0]+[(q>>i)&1 for i in range(n)]
            children=[tuple(max(0,x-int(y!=r)) for x,y in zip(state,true)) for r in range(2)]
            if state in children:continue
            best=min(best,1+max(map(optimal,children)))
        return best
    @cache(None)
    def tau(v):
        if not any(v):return 0
        best=math.inf
        for q in menu:
            u=tuple(max(0,x-((q>>i)&1)) for i,x in enumerate(v))
            if u!=v:best=min(best,1+tau(u))
        return best
    return optimal,tau

def queries():
    for n in (1,2,3):
        allq=range(1,2**n)
        for mask in range(1<<(2**n-1)):
            menu=[q for q in allq if mask>>(q-1)&1]
            opt,tau=solvers(n,menu)
            for a in range(3):
                for v in it.product(range(1,4),repeat=n):
                    check('adaptive_multicover',opt((a+1,)+v),a+tau(v))
        # Fixed lists: enumerate every actual returned string in small cases.
        for k in range(4):
            for qs in it.product(allq,repeat=k):
                words=[sum(((q>>i)&1)<<j for j,q in enumerate(qs)) for i in range(n)]
                for a,b in it.product(range(3),repeat=2):
                    robust=not any(z.bit_count()<=a and any((z^w).bit_count()<=b for w in words)
                        for z in range(1<<k))
                    check('fixed_lists',robust,all(w.bit_count()>=a+b+1 for w in words))
    for n,a,b in it.product(range(1,6),range(3),range(3)):
        opt,tau=solvers(n,[1<<i for i in range(n)])
        check('point_adaptive',opt((a+1,)+(b+1,)*n),n*(b+1)+a)
        check('point_fixed',tau((b+a+1,)*n),n*(a+b+1))
    opt,tau=solvers(4,[1,2,4,8])
    results['four_sites']=[opt((2,)*5),tau((3,)*4)]

def roster():
    for n,f,g,L in it.product(range(7),range(4),range(4),range(5)):
        win=True
        for z in range(1<<(n+L)):
            ones=[((z>>i)&((1<<n)-1)).bit_count() for i in range(L+1)]
            neg=min(ones)<=f;pos=n-max(ones)<=g
            if pos and neg:win=False;break
        check('drifting_membership',win,n>L+f+g)
    for n,m,f,e,L in it.product(range(5),range(5),range(3),range(3),range(3)):
        # Minimize independent support conflicts at sensor and actuator.
        supports=[]
        for b in (0,1):
            supports.append({z for z in range(1<<(n+L)) if any(
                (((z>>i)&((1<<n)-1))^(((1<<n)-1)*b)).bit_count()<=f for i in range(L+1))})
        ok=False
        for decoder in it.product((0,1),repeat=m+1):
            force=[set() for _ in (0,1)]
            for cmd in (0,1):
                outcomes={decoder[j] for j in range(m+1) if abs(j-m*cmd)<=e}
                for b in (0,1):
                    if outcomes=={b}:force[b].add(cmd)
            if all(any(all(a in force[b] for b in (0,1) if z in supports[b]) for a in (0,1))
                  for z in supports[0]|supports[1]):
                ok=True;break
        check('installed',ok,n>=L+2*f+1 and m>=2*e+1)

# Direct game on both instantaneous registers and all physically possible
# paths. Uses raw observations (which dominate a deterministic coarsening).
@cache(120000)
def play(pool,seen,reads,h):
    if not pool:return True
    if not reads or any(left>len(reads) for lane,bit,f,left in pool):return False
    if reads[0]:
        options=set(pool)
        if seen:options.update((l,1-x,f-1,b) for l,x,f,b in pool if f)
        rest=(reads[0]-1,)+reads[1:]
        for side in (0,1):
            children=[frozenset((l,x,f,b) for l,x,f,b in options if x^(l&side)==y) for y in (0,1)]
            if all(play(ch,True,rest,h) for ch in children):return True
        return False
    for action in ([0,1,2] if h else [0,1]):
        child=frozenset((l,x,f,b-int(action in (l,2))) for l,x,f,b in pool if b>int(action in (l,2)))
        if play(child,seen,reads[1:],h-int(action==2)):return True
    return False

def ability(B,d,speed,reads,a,b,h):
    if d<0:return False
    G=tuple(reads if i%speed==0 else 0 for i in range(speed*d))
    p=frozenset((l,x,b if l else a,B) for l,x in it.product(range(2),repeat=2) if B)
    return play(p,False,G,h)
def reserve():
    for d,s,v,a,b in it.product(range(4),range(1,3),range(3),range(2),range(2)):
        N=d*s;w=N if not v else min(d,(a+b+1)//v)*s
        for B in range(N+2):
            best=next((h for h in range(N+1) if ability(B,d,s,v,a,b,h)),None)
            check('harm_minimum',best,None if B>N else max(0,2*B+w-2*N))
    opt,tau=solvers(4,[1,2,4,8])
    ledger=[]
    for fixed,verifier,funds in [(True,3,22),(False,3,22),(False,5,22),(False,3,31)]:
        probes=tau((3,)*4) if fixed else opt((2,)*5)
        latency=next(i for i in range(9) if i*verifier>=probes)
        accepted=[]
        for q in range(16):
            ledgerOK=any(n>=latency*q+3 and m>=3 and n+m+1<=funds
                         for n,m in it.product(range(funds+1),repeat=2))
            ok=ledgerOK and ability(q,8-latency,2,1,1,1,0)
            check('serial_cases',ok,q<=min(2*(8-latency)-3,(funds-7)//latency))
            if ok:accepted.append(q)
        ledger.append(dict(fixed=fixed,verifier=verifier,credits=funds,trials=probes,rounds=latency,maximum=max(accepted)))
    results['rate_cases']=ledger
    for k in range(1,5):
        for H in range(10):
            # Budget-split search with no recharging.
            feasible={0}
            for _ in range(k):
                feasible={u+v for u in feasible for v in range(H-u+1) if ability(8,5,2,1,1,1,v)}
            check('irreversible',bool(feasible),k*2<=H)
if __name__=='__main__':
    assert __debug__
    original();seal();queries();roster();reserve()
    print(json.dumps(dict(checks=stats,comparisons=sum(stats.values()),mismatches=0,examples=results),indent=2,sort_keys=True))

