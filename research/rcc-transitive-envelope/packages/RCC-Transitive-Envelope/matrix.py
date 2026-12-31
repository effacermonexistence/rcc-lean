"""Independent set closure, burst/restart grid, and exact-world pruning tests.
All numbers refer to synthetic rights; there is no credential input."""
from itertools import product
from functools import lru_cache
from collections import Counter
import hashlib,json
from pathlib import Path
rules=[({0},1),({1},2),({1},3),({2,3},5),({2,4},6),({3,4},7),({0,3},4),({4},1)]
def check(ok,msg='test mismatch'):
    if not ok:raise ValueError(msg)
def sha(b):return hashlib.sha256(b).hexdigest()
def dump(p,x):p.write_text(json.dumps(x,indent=2,sort_keys=True)+'\n')
def bits(m,n=8):return {i for i in range(n) if m>>i&1}
@lru_cache(None)
def expand(prev,start,rule,carry):
    pool=bits(start) | (bits(prev)&bits(carry,5))
    if prev&16 and carry&32:pool.add(1)
    while True:
        old=set(pool)
        for i,(needed,out) in enumerate(rules):
            if rule>>i&1 and needed<=pool:pool.add(out)
        if old==pool:return sum(1<<i for i in pool),not bool({5,6,7}&pool)
def layers(ref):
    counts=Counter();pairs=bytearray()
    for seed,r in product(range(32),range(256)):
        m,ok=expand(0,seed,r,0);pairs.extend((m,ok))
        counts['static']+=1;counts['static_pass']+=ok
    for prev,seed,c,r in product(range(32),range(32),[0,1,2,3,4,8,16,27,31,32,48,63],[0,8,16,32,15,127,255]):
        m,ok=expand(prev,seed,r,c);pairs.extend((m,ok))
        counts['changes']+=1;counts['change_pass']+=ok
        counts['miss_if_drop_prior']+=not ok and expand(0,seed,r,c)[1]
        counts['requires_joint_test']+=not ok and expand(0,seed,r,c)[1] and expand(prev,0,r,c)[1]
    check(bytes(pairs)==ref,'Lean vs Python layer byte disagreement')
    return dict(counts,sha256=sha(pairs),disagreements=0)
def frontier():
    # Enumerate ALL 2^16 families over four free facts, then challenge each
    # with all 16 one-epoch conjunctions on a fresh sink. Dropping any maximal
    # set loses its corresponding separating test.
    stats=Counter()
    for m in range(1<<16):
        worlds=[x for x in range(16) if m>>x&1]
        maxima=[x for x in worlds if not any(x!=y and x&y==x for y in worlds)]
        stats['families']+=1;stats['original_worlds']+=len(worlds);stats['maxima']+=len(maxima)
        union=0
        for w in worlds:union|=w
        for test in range(16):
            danger=any(x&test==test for x in worlds)
            kept=any(y&test==test for y in maxima)
            check(danger==kept,'maximal pruning')
            stats['tests']+=1
            if worlds and test&union==test and not danger:stats['false_alarms_if_union']+=1
        for x in maxima:
            check(not any(y!=x and y&x==x for y in maxima))
    return dict(stats,pruning_disagreements=0)
if __name__=='__main__':
    import sys
    print(layers(Path(sys.argv[1]).read_bytes()),frontier())
