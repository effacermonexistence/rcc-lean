"""Independent finite contrasts to RCC-Moving/check.py. Standard library only.
Use full candidate populations; no deletion-maximal pre-pruning for the reference.
"""
from itertools import product
from math import inf
from pathlib import Path
import hashlib, json, ast, zipfile

root = Path(__file__).resolve().parents[1]
def source():
    path = root/'RCC-Five-Rate-Frontier/originals/RCC-Moving.zip'
    assert hashlib.sha256(path.read_bytes()).hexdigest() == '3d904b096778204997bdede0fa319d5f3f45d045f2637617969f81ff89f46d1d'
    with zipfile.ZipFile(path) as z:
        return z.read('log/finite').decode().splitlines()

def same_response(h, q, kind):
    # Compare to the all-present object, not answers to an arbitrary target.
    return (h & q)==q if kind=='vector' else bool(h & q)

def min_queries(n, family, kind):
    # Any branch that deviates from the all-present trace already certifies no.
    # Thus static Boolean identification is a hitting problem along that trace.
    # A singleton query per tested index is at least as good for this target
    # as any OR query containing that index. Try ALL possible test-index sets.
    full=(1<<n)-1
    neg=[h for h in family if h!=full]
    if not neg:return 0
    if kind in ('break','unlock','vector'):
        one=any(all(not same_response(h,q,kind) for h in neg) for q in range(1,full+1))
        if one:return 1
        return 2 if kind=='unlock' else inf
    return min(q.bit_count() for q in range(full+1) if all((h&q)!=q for h in neg))

def tests(n):
    full=(1<<n)-1
    families={'all':list(range(full+1)),
              'drops':[full]+[full^(1<<i) for i in range(n)],
              'paired':[h for h in range(full+1) if all(((h>>i)&3) in (0,3) for i in range(0,n-1,2))]}
    result=[]
    for where,kind in [('all','bit'),('drops','bit'),('paired','bit'),('all','vector'),('all','break'),('all','unlock')]:
        orig=families[where]
        maximal=[full]+[h for h in orig if h!=full and not any(h!=s and s!=full and s&h==h for s in orig)]
        a=min_queries(n,orig,kind)
        assert a==min_queries(n,maximal,kind)
        result.append(a)
    return result

def bad_wire(budget,chaos):
    # Integer bitsets 1<<(2*command+route); compute a least losing attractor.
    nodes=[(n,B) for n in range(budget+1) for B in range(1,16)]
    moves={}
    for n,B in nodes:
        atoms=[divmod(u,2) for u in range(4) if B>>u&1]
        options=[]
        if len({c^r for c,r in atoms})==1:
            post=0
            for c,r in atoms:post |= 5<<r  # arbitrary next command, same route
            options.append({(budget,post)})
        if n:
            for address,code in product(range(2),range(4)):
                groups=[0,0]
                for cmd,wire in atoms:
                    bit=cmd if address==wire else 0
                    reply=code>>bit&1
                    groups[reply] |= (3<<(2*cmd)) if chaos else (1<<(2*cmd+1-wire))
                options.append({(n-1,mask) for mask in groups if mask})
        moves[n,B]=options
    bad=set()
    while True:
        extra={v for v in nodes if all(succ & bad for succ in moves[v])}-bad
        if not extra:break
        bad.update(extra)
    return (budget,5) in bad

def costs():
    # Independent enumeration of the two levels of the old pruning fixture.
    s=json.loads((root/'RCC-Five-Rate-Frontier/checks/moving/control/fixtures/prune.json').read_text())
    assert not s['diagnose'] and not s['paths'] and len(s['tests'])==1
    def bill(H):
        return min(v.bit_count() for v in range(1<<s['n']) if
                   all(v & ~(x['fault']|y['fault']) for x in H for y in H))
    H=s['hypotheses']
    now=bill(H)
    after=[bill([x for x in H if x['answers']==b]) for b in '01']
    t=s['tests'][0];best=min(now,t+max(after))
    assert now<=t+2 and best<now
    return [now,best,now]+after

def main():
    assert __debug__
    logs=source()
    assert list(map(int,logs[0].split()[-5:]))==costs()==[3,2,3,1,1]
    for n in range(2,9):
        line=next(s for s in logs if s.startswith('lanes '+str(n)+' '))
        got=ast.literal_eval(line[line.index('['):].replace('inf','None'))
        assert got==[None if x==inf else x for x in tests(n)]
    for b in range(13):
        line=next(s for s in logs if s.startswith('budget '+str(b)+' '))
        got=ast.literal_eval(line[line.index('['):])
        assert got==[not bad_wire(b,c) for c in (False,True)]
    print('PASS: 42 full vs maximal-negative vs original query results, n=2..8')
    print('PASS: 26 losing-attractor vs original initial wire verdicts, budgets 0..12')
    print('Counterexample retained: old c+2 shortcut returns 3, exact optimum 2.')
if __name__=='__main__':main()
