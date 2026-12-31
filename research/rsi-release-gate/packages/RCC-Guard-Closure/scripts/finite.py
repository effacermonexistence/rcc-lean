"""Small independent enumerations. No reads of solver or Lean results."""
import itertools as it,json
from functools import lru_cache
def check(a):
    if not a:raise ValueError('finite cross-check mismatch')
@lru_cache(None)
def reports(fs,bs,truth):
    return {v for v in range(8) if (v&~truth) in fs and (truth&~v) in bs}
def faults():
    fam=[]
    for bits in range(1,256):
        a=tuple(k for k in range(8) if (bits>>k)&1)
        if all((k&j) in a for k in a for j in range(8)):fam.append(a)
    check(len(fam)==19)
    total=distinct=0
    for f,b in it.product(fam,repeat=2):
        for l in it.product(range(3),repeat=3):
            same=True
            for t in range(5):
                fresh=sum(1<<i for i,v in enumerate(l) if t>=2+v)
                true=7^fresh
                same=same and bool(reports(f,b,7)&reports(f,b,true))
                gap=all(fresh&~(x|y) for x in f for y in b)
                check(same!=gap)
                if gap:
                    for z in reports(f,b,7):check(all(z&fresh&~x for x in f))
                    for z in reports(f,b,true):check(not all(z&fresh&~x for x in f))
                total+=1;distinct+=gap
    return dict(support_families=len(fam),cases=total,distinguished=distinct,overlap=total-distinct)
def upgrades():
    # All ordered pairs of individually responsive policies on a clean history,
    # scheduling either version independently on each of four samples.
    killed=total=0
    for a,b in it.product(range(1,16),repeat=2):
        wins=[]
        for choices in range(16):
            wins.append(any(((a if choices&(1<<t) else b)>>t)&1 for t in range(4)))
            total+=1
        check(all(wins)==bool(a&b))
        killed+=not all(wins)
    return dict(pairs=225,schedules=total,starvable_pairs=killed)
def results():
    return dict(faults=faults(),upgrades=upgrades(),mismatches=0)
if __name__=='__main__':print(json.dumps(results(),indent=2))
