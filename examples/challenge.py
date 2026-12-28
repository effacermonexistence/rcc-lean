"""Enumerate a finite challenge from scratch. No imports from the Lean wrappers."""
import itertools
import json
from pathlib import Path
import sys

def require(ok, message):
    if not ok:
        raise ValueError(message)

def partitions(n, prefix=()):
    if len(prefix) == n:
        yield prefix
    else:
        for label in range(2 + max(prefix, default=-1)):
            yield from partitions(n, prefix + (label,))

def achievable(roles, obs):
    # Every mask is one fixed gate on the observed classes.
    labels = list(dict.fromkeys(obs))
    out = set()
    for values in itertools.product([0,1], repeat=len(labels)):
        policy = dict(zip(labels, values))
        if any(r == 'H' and policy[x] for r,x in zip(roles,obs)):
            continue
        out.update(i for i,r in enumerate(roles) if r == 'G' and policy[obs[i]])
    return out

def main(path):
    j = json.loads(path.read_text(encoding='utf8'))
    worlds,role,v,r,codes = [j[key] for key in ('world','role','view','raw','encoders')]
    n = len(worlds)
    require(1 <= n <= 10 and len(set(worlds)) == n, 'Use 1..10 unique world names')
    require(isinstance(codes,dict) and codes, 'Supply at least one encoder')
    require(len(role) == n and set(role) <= set('GHN'), 'Use roles G, H, N')
    for col in [v,r,*codes.values()]:
        require(len(col)==n and all(type(t) is int for t in col), 'Use integer labels for every row')
    m = len(set(r))
    require(set(r)==set(range(m)) and m <= 6, 'Raw values must be 0 through m-1 with m <= 6')
    gains = [i for i,k in enumerate(role) if k=='G']
    risks = [i for i,k in enumerate(role) if k=='H']
    for name,c in codes.items():
        require(len(set(zip(v,c)))==len(set(v)), 'Encoder must be a function of the view')
        pred = all(any(v[z]==v[i] and r[z] in (r[i],r[h]) for z in risks)
                   for i in gains for h in risks if c[i]==c[h])
        total = 0
        failures = []
        for f in partitions(m):
            obs = [f[x] for x in r]
            before = achievable(role,list(zip(v,obs)))
            after = achievable(role,list(zip(c,obs)))
            require(after <= before, f'Unexpected new repair: {name}, {f}, {after-before}')
            if after != before:
                failures.append((list(f),[worlds[i] for i in sorted(before-after)]))
            total += 1
        result={'encoder':name,'checked':total,'criterion':pred,'losses':failures}
        print(json.dumps(result, ensure_ascii=False))
        require(pred == (not failures), 'Counterexample to criterion or checker defect: retain this input')
    return 0

if __name__ == '__main__':
    main(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('five.json'))
