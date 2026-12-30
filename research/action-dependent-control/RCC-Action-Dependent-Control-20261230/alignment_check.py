"""Independent exhaustive pulse optimization; no theorem code or solver imports."""
from functools import lru_cache
import itertools as it, json, math
assert __debug__
@lru_cache(None)
def serve(xs,h):
    # Zeros discarded, jobs are symmetric after last report; no hidden feedback.
    if not xs:return 0
    opt=[]
    for i in range(len(xs)):
        ys=list(xs);ys[i]-=1
        opt.append(work(ys,h))
    if h:opt.append(work((x-1 for x in xs),h-1))
    return 1+min(opt)
def work(ns,h):
    return serve(tuple(sorted(x for x in ns if x)),h)
def test(cells,b,h,a):
    actual=1+max(work([b-int(a is None or i==a) for i in C],h-int(a is None)) for C in cells)
    width=max(map(len,cells))
    aligned=int(a is not None and all(a in C for C in cells if len(C)==width))
    predicted=h+width*(b-h)+int(a is not None)-aligned
    assert actual==predicted,(cells,b,h,a,actual,predicted)
    return actual
families=center=0
for n in [2,3]:
    U=set(range(n))
    parts=[set(x) for i in range(1,n+1) for x in it.combinations(U,i)]
    for ii in range(1,2**len(parts)):
        cells=[C for j,C in enumerate(parts) if (ii>>j)&1]
        if set().union(*cells)!=U:continue
        for b in (2,3,4):
            for h,a in it.product(range(1,b),[None,*range(n)]):
                test(cells,b,h,a);families+=1
table=[]
for n in range(4,11):
    dom=set(range(n))
    for a,c in it.product(range(n),repeat=2):
        cells=[C for i in range(n) if i!=c for C in [dom-{i},{i}]]
        assert all(sum(j in C for C in cells)==n-1 for j in dom)
        assert all(any(i in C and j in C for C in cells) for i,j in it.product(dom,repeat=2))
        mi=sum(len(C)/(n*(n-1))*math.log2(n/len(C)) for C in cells)
        assert abs(mi-(math.log2(n)-(n-1)/n*math.log2(n-1)))<1e-10
        assert abs(sum(1/(n*(n-1)) for C in cells)-2/n)<1e-10
        v=test(cells,2,1,a);assert v==n+int(a!=c)
        if n==4 and a==0:table.append(dict(center=c,first=a,common=test([dom],2,1,None),time=v,mutual_bits=mi))
        center+=1
assert (families,center)==(2706,371)
print(json.dumps(dict(families=families,center=center,examples=table),indent=2))
