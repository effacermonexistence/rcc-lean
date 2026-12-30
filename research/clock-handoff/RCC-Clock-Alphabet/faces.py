"""Independent word-space search. Long targets; all old harms zero."""
from itertools import product
assert __debug__
def mask(a,b):
    return sum(1<<j for j,(p,q) in enumerate(zip(a,b)) if p!=q)
def cost(n,edges):
    assert edges and all(edges)
    return min(z.bit_count() for z in range(1<<n) if all(((z<<1)|1)&m for m in edges))
def check(w,targets):
    n=len(w)-1
    rows=[w[-i:] for i in range(2,n+2)]
    hits=[tuple(mask(a,b) for a in rows) for b in targets]
    bad=[u for u in hits if all(u)]
    if not bad:return (0,0,0)
    return (len(bad),cost(n,{x[-1] for x in bad}),max(cost(n,x) for x in bad))
count=0
for n in range(2,8):
    words=list(product((0,1),repeat=n+1))
    for w in words:
        k,s,p=check(w,words)
        assert s<n or p<n,(n,w,s,p)
        count+=1
    U=n+1
    def f(x):
        q,r=divmod(x,U)
        if not r:return 0
        if q+r==U:return 0 if r==1 else 2
        return int(r==1)
    def word(x):return tuple(f(x-j) for j in range(U))
    w=word(U)
    T=[word(U*(i+2)) for i in range(n)]
    assert check(w,T)==(n,n,n)
    binary=[tuple(1 if x==2 else x for x in a) for a in T]
    assert check(w,binary)[0]==1
    print(n,'ternary:',check(w,T),'binary after removing harm distinction:',check(w,binary))
print(count,'binary reference words against all same-length target words: no simultaneous extremum')
