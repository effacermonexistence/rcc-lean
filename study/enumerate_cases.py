"""Pure Python. Compute repair sets by enumerating gates, not using the Lean criterion."""
from functools import lru_cache
from itertools import combinations_with_replacement, product

@lru_cache(None)
def partitions(n):
    if n == 0:
        return ((),)
    return tuple(p + (j,) for p in partitions(n-1) for j in range(2 + max(p, default=-1)))

def order(t):
    return tuple(t.index(a) for a in t)

def mappings(v):
    return [tuple(p[i] for i in v) for p in partitions(len(set(v)))]

def together(v, signal):
    return order(tuple(zip(v, signal)))

@lru_cache(None)
def fixes(kinds, v):
    # G: only the proposed answer passes; H: only baseline; N: neither or both.
    classes = sorted(set(v))
    fixed = set()
    for values in product([False, True], repeat=len(classes)):
        act = dict(zip(classes, values))
        if any(k == 'H' and act[v[i]] for i,k in enumerate(kinds)):
            continue
        fixed.update(i for i,k in enumerate(kinds) if k == 'G' and act[v[i]])
    return frozenset(fixed)

def check(ok, info):
    if not ok:
        raise RuntimeError(info)

def five():
    kinds = 'GGHHH'
    v = (0,1,1,2,3)
    r = (0,0,1,1,2)
    left = (0,1,1,1,2)
    right = (0,1,1,2,1)
    check(sorted(zip(kinds,left))==sorted(zip(kinds,right)), 'static')
    print('Raw readout     Original  Left  Right   [world 0 = easy, 1 = hard]')
    for label, f in [('none',(0,0,0)), ('full',(0,1,2)), ('r == 1',(0,1,0))]:
        result = [sorted(fixes(kinds,together(w,tuple(f[a] for a in r)))) for w in (v,left,right)]
        print(label.ljust(15),*result)
    for f in partitions(3):
        signal = tuple(f[a] for a in r)
        ok = [fixes(kinds,together(w,signal)) == fixes(kinds,together(v,signal)) for w in (left,right)]
        check(ok==[True,f!=(0,1,0)],(f,ok))

def alphabet(kinds,v,r):
    rows = set(v)
    hazard = {x:frozenset(r[i] for i,k in enumerate(kinds) if k=='H' and v[i]==x) for x in rows}
    active = {hazard[x] for i,x in enumerate(v) if kinds[i]=='G' and r[i] not in hazard[x]}
    extra = any(not any(h <= group for group in active) for h in hazard.values())
    return len(active) + int(extra)

def minimum_codes():
    trials = total = 0
    for v in partitions(4):
        for r in partitions(4):
            signals = mappings(r)
            pairs = [(len(set(c)),[(together(v,s),together(c,s)) for s in signals]) for c in mappings(v)]
            for ks in product('GHN',repeat=4):
                k = ''.join(ks)
                expected = min(n for n,reads in pairs if all(fixes(k,x)==fixes(k,y) for x,y in reads))
                check(expected==alphabet(k,v,r),(v,r,k,expected))
                trials += 1
                total += len(pairs)
    print('Exact alphabet vs exhaustive gates and encoders:',trials,'trials;',total,'trial-encoder cases; 0 differences')

def rounds(m):
    return [tuple(min(i,(k-i)%m) for i in range(m)) for k in range(m)]

def isolators():
    cases = 0
    for m in range(1,7):
        for a,b in combinations_with_replacement(range(m),2):
            # The gain and all guards share the first view. The added hazard is separate.
            guards = tuple(i for i in range(m) if i not in {a,b})
            raw = (a,b)+guards
            kinds = 'GH'+'H'*len(guards)
            v = (0,1)+(0,)*len(guards)
            c = (0,)*len(raw)
            for f in partitions(m):
                signal = tuple(f[x] for x in raw)
                loss = fixes(kinds,together(v,signal))!=fixes(kinds,together(c,signal))
                cell = {x for x in range(m) if f[x]==f[a]}
                check(loss==(cell=={a,b}),(m,a,b,f))
                cases += 1
    print('Isolating trials vs every partition, m=1..6:',cases,'cases; 0 differences')

def suites():
    for m in range(1,7):
        blocks = list(combinations_with_replacement(range(m),2))
        def mask(test):
            return sum(1<<i for i,(a,b) in enumerate(blocks)
                if {x for x in range(m) if test[x]==test[a]}=={a,b})
        # Minimum exact set cover over every partition. Independent of the cyclic construction.
        def exact(all_masks):
            goal = (1<<len(blocks))-1
            candidates = {1<<i:[u for u in all_masks if u & (1<<i)] for i in range(len(blocks))}
            @lru_cache(None)
            def opt(rem):
                if not rem:
                    return 0
                return 1+min(opt(rem & ~u) for u in candidates[rem & -rem])
            return opt(goal)
        optimum = exact({mask(p) for p in partitions(m)})
        binary = exact({mask(p) for p in partitions(m) if max(p)<2})
        check(optimum == m and binary==[0,1,2,3,7,15,21][m],(m,optimum,binary))
        print('m =',m,'all partitions =',len(partitions(m)),'min unrestricted =',optimum,'min binary =',binary)
    for m in range(1,101):
        actual = []
        for p in rounds(m):
            groups = {}
            for i,label in enumerate(p):
                groups.setdefault(label,[]).append(i)
            actual.extend((group[0],group[-1]) for group in groups.values())
        check(sorted(actual)==list(combinations_with_replacement(range(m),2)),m)
    print('Explicit round construction checked for m=1..100; 0 missing or duplicate target blocks')

def active():
    passive = active_count = 0
    for n in range(1,8):
        # World (i, False) is a hazard; (i, True) is a gain. The answer to
        # probe j is True only in (j, True). Enumerate minimax decision trees
        # by splitting the remaining worlds on every useful probe.
        rows = tuple(product(range(n), (False, True)))
        source = tuple(i if b else n for i,b in rows)
        kinds = 'HG' * n

        @lru_cache(None)
        def cost(sub):
            if len({b for _,b in sub}) <= 1:
                return 0
            choices = []
            for j in range(n):
                yes = tuple((i,b) for i,b in sub if b and i == j)
                no = tuple((i,b) for i,b in sub if not (b and i == j))
                if yes and no:
                    choices.append(1+max(cost(yes),cost(no)))
            return min(choices)

        opt = {}
        for c in partitions(n):
            k = len(set(c))
            cells = [tuple((i,b) for i,b in rows if c[i]==tag) for tag in range(k)]
            worst = max(map(cost,cells))
            opt[k] = min(worst,opt.get(k,n+1))
            if n <= 5:
                for f in partitions(n+1):
                    signal = tuple(f[x] for x in source)
                    a = together(tuple(i for i,_ in rows),signal)
                    b = together(tuple(c[i] for i,_ in rows),signal)
                    check(fixes(kinds,a) == fixes(kinds,b),(c,f))
                    passive += 1
        for k,q in opt.items():
            check(k*q>=n and k*(q-1)<n,(n,k,q))
            active_count+=1
        print('n =',n, 'optimal worst-case probes by k = 1..n:',list(opt.values()))
    print('Passive partition/encoding comparisons (n<=5):',passive,'mismatches: 0')
    print('Active minimax optima (n<=7):',active_count,'mismatches: 0')

if __name__ == '__main__':
    five()
    minimum_codes()
    isolators()
    suites()
    active()
