"""Small right-language audit, separate from the Lean development."""
from itertools import product
assert __debug__
total=0
for t in range(1,5):
    S=range(1<<t)
    for f in product((0,1),repeat=4):
        read=lambda u:f[u-1]
        for state in product((-1,0,1),repeat=4):
            for h in range(2):
                masks=set()
                for u,a in enumerate(state,1):
                    for v,b in enumerate(state,1):
                        if a<0 or b<0 or b>h or u>t or u>v:continue
                        if read(u)!=read(t) or read(v)!=read(t):continue
                        masks.add(sum(1<<(j-1) for j in range(1,u)
                            if not read(u-j)==read(v-j)==read(t-j)))
                # Reachable subsets are exactly the ORs of position bits.
                hit=[all(L&m for m in masks) for L in S]
                rights={};residues={}
                for L in S:
                    rhs=tuple(hit[L|R] for R in S)
                    pending={m for m in masks if not m&L}
                    # Only minimal unhit edges matter (finite antichain).
                    key=frozenset(m for m in pending if not any(p!=m and p&m==p for p in pending))
                    assert rights.setdefault(rhs,key)==key
                    assert residues.setdefault(key,rhs)==rhs
                total+=1
print(total,'pool/sensor/threshold configurations: suffix equivalence vs minimal remaining sets matched')
for n in range(1,11):
    U=n+1
    def read(x):
        q,r=divmod(x,U)
        return (r!=0) and ((q+r==U)!=(r==1))
    t=U*U
    obs=[sum(1<<(j-1) for j in range(1,u) if not read(u-j)==read(U-j)==read(t-j))
         for u in range(2,U+1)]
    assert obs==[1<<i for i in range(n)]
    seen=range(1<<n)
    hit=[all(L&m for m in obs) for L in seen]
    assert len({tuple(hit[L|((1<<n)-1-(1<<i))] for i in range(n)) for L in seen})==1<<n
print('Coupled blackout: 2^n distinct signatures for n=1,...,10')
